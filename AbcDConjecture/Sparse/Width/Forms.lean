/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Newton
public import AbcDConjecture.Sparse.Partial
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Sparse.Width.Coordinates
import AbcDConjecture.Sparse.Width.CornerRadical
import AbcDConjecture.Sparse.Width.Height
import AbcDConjecture.Sparse.Width.Recovery
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice

/-! # Finiteness of primitive zeros from the lattice width of a sparse form -/

namespace AbcDConjecture.Sparse

/-- Homogeneous finiteness step for Theorem 5 and Remark 3. Away from proper partial sums, the
primitive integral zeros of a full-dimensional form in its homogeneous hyperplane
are finite under the corner-count times binomial width threshold. -/
public theorem finite_sparse_width {n D : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf : f.IsHomogeneous D) (hm : 3 ≤ f.support.card)
    (hdim : newtonDim f = n - 1)
    (hw : cornerCount f * (f.support.card - 1).choose 2 < formWidth f) :
    {r : Fin n → ℤ | Finset.univ.gcd (fun i ↦ (r i).natAbs) = 1 ∧ MvPolynomial.eval r f = 0 ∧
      ∀ I, I.Nonempty → I ⊂ f.support → MvPolynomial.eval r (partialForm f I) ≠ 0}.Finite := by
  classical
  let S : Set (Fin n → ℤ) := {r | Finset.univ.gcd (fun i ↦ (r i).natAbs) = 1 ∧
    MvPolynomial.eval r f = 0 ∧
    ∀ I, I.Nonempty → I ⊂ f.support → MvPolynomial.eval r (partialForm f I) ≠ 0}
  let a (r : Fin n → ℤ) (e : Fin n →₀ ℕ) :=
    MvPolynomial.eval r (MvPolynomial.monomial e (f.coeff e))
  let g (r : Fin n → ℤ) := Finset.univ.gcd fun e : f.support ↦ a r e
  let b (r : Fin n → ℤ) (e : f.support) := a r e / g r
  let emb : f.support ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hE : f.support.Nonempty := Finset.card_pos.mp (by omega)
  have hfull : (Finset.univ : Finset f.support).map emb = f.support := by
    ext e
    simp [emb]
  have hdata (r : Fin n → ℤ) (hr : r ∈ S) :
      (∀ i, r i ≠ 0) ∧ g r ≠ 0 ∧ (∀ e : f.support, a r e = g r * b r e) ∧
      IsPrimitiveRelation Finset.univ (b r) ∧ NoVanishingSubsum Finset.univ (b r) := by
    obtain ⟨hprim, hzero, hpartial⟩ := hr
    have hanz : ∀ e ∈ f.support, a r e ≠ 0 := by
      intro e he
      have hsingle : ({e} : Finset _) ⊂ f.support := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr he, ?_⟩
        intro heq
        have hc := congrArg Finset.card heq
        rw [Finset.card_singleton] at hc
        omega
      simpa [a, partialForm] using hpartial {e} (Finset.singleton_nonempty e) hsingle
    have hg : g r ≠ 0 := by
      obtain ⟨e, he⟩ := hE
      exact Finset.gcd_ne_zero_iff.mpr ⟨⟨e, he⟩, Finset.mem_univ _, hanz e he⟩
    have hab (e : f.support) : a r e = g r * b r e :=
      (Int.mul_ediv_cancel_of_dvd
        (Finset.gcd_dvd (f := fun j : f.support ↦ a r j) (Finset.mem_univ e))).symm
    have hsum (I : Finset f.support) :
        MvPolynomial.eval r (partialForm f (I.map emb)) = g r * ∑ e ∈ I, b r e := by
      rw [partialForm, map_sum, Finset.sum_map, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ hab e
    refine ⟨coordinates_ne_zero f hf hdim r hprim hanz, hg, hab, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e _ he
      exact hanz e e.property (by rw [hab e, he, mul_zero])
    · have h := hsum Finset.univ
      rw [hfull, partialForm, MvPolynomial.support_sum_monomial_coeff, hzero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hg
    · have h : g r = g r * Finset.univ.gcd (b r) := by
        calc
          g r = Finset.univ.gcd (fun e : f.support ↦ g r * b r e) := by
            exact congrArg (fun x : f.support → ℤ ↦ Finset.univ.gcd x) (funext hab)
          _ = g r * Finset.univ.gcd (b r) := by
            rw [Finset.gcd_mul_left, show normalize (g r) = g r from Finset.normalize_gcd]
      exact mul_left_cancel₀ hg (by simpa only [mul_one] using h.symm)
    · intro I hI hproper hzeroI
      have hmap : I.map emb ⊂ Finset.univ.map emb := Finset.map_ssubset_map.mpr hproper
      rw [hfull] at hmap
      exact hpartial (I.map emb) (Finset.map_nonempty.mpr hI) hmap
        ((hsum I).trans (by rw [hzeroI, mul_zero]))
  obtain ⟨B, hB⟩ := normalized_height_bound f.support (by simpa only [Fintype.card_coe] using hm)
    (∏ e ∈ f.support, (f.coeff e).natAbs) (cornerCount f) (formWidth f)
    (by simpa only [Fintype.card_coe] using hw)
  change S.Finite
  refine Set.Finite.of_finite_fibers b ?_ ?_
  · have hbox : {v : f.support → ℤ | ∀ e, v e ∈ Set.Icc (-(B : ℤ)) (B : ℤ)}.Finite :=
      Set.Finite.pi' fun _ ↦ Set.finite_Icc _ _
    refine hbox.subset ?_
    rintro _ ⟨r, hr, rfl⟩ e
    obtain ⟨hnz, hg, hab, hp, hs⟩ := hdata r hr
    have hheight := hB (b r) hp hs
      (corner_radical_bound f hE r hnz hr.1 (g r) hg (b r) (fun e ↦ hp.1 e (Finset.mem_univ _)) hab)
    have hle : (b r e).natAbs ≤ B := (Finset.le_sup (Finset.mem_univ e)).trans hheight
    have habs : |b r e| ≤ (B : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hle
    exact abs_le.mp habs
  · rintro _ ⟨r, hr, rfl⟩
    refine (Set.Finite.pi' fun i : Fin n ↦ (Set.finite_singleton (-r i)).insert (r i)).subset ?_
    rintro s ⟨hs, hsb⟩ i
    obtain ⟨hnzr, hgr, har, hpr, _⟩ := hdata r hr
    obtain ⟨hnzs, hgs, has, _, _⟩ := hdata s hs
    have heq : b s = b r := hsb
    have hrec := same_normalized_terms_natAbs f hf hdim s r hnzs hnzr hs.1 hr.1
      (g s) (g r) hgs hgr (b r) (fun e ↦ hpr.1 e (Finset.mem_univ _)) (heq ▸ has) har i
    simpa using Int.natAbs_eq_natAbs_iff.mp hrec

end AbcDConjecture.Sparse
