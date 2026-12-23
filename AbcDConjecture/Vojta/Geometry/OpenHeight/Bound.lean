/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.Monotone

/-! # The rational slope margin in the open height bound

A real coefficient strictly below the geometric threshold is less than a single rational
coefficient strictly below a pseudoeffective slope on every tested geometric resolution. No sampled
supremum need be attained.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry.OpenHeight

variable {k : Type} [Field k] {X : Scheme.{0}}

private lemma sample_sup_nonneg {Y : Scheme.{0}} (π : Y ⟶ Spec (.of k))
    (D : Set Y) (H : Y.Modules) {S : Set ℝ} (hs : S ∈ samples π D H) : 0 ≤ sSup S := by
  obtain ⟨Z, i, _, V, f, _, rfl⟩ := hs
  by_cases hb : BddAbove (slopes (logK (i ≫ π) (i ⁻¹' D) f)
    ((Scheme.Modules.pullback (f ≫ i)).obj H))
  · rcases Set.eq_empty_or_nonempty (slopes (logK (i ≫ π) (i ⁻¹' D) f)
        ((Scheme.Modules.pullback (f ≫ i)).obj H)) with he | ⟨s, ht⟩
    · simp [he]
    · exact ht.1.trans (le_csSup hb ht)
  · rw [Real.sSup_of_not_bddAbove hb]

private lemma samples_bddBelow (π : X ⟶ Spec (.of k)) (D : Set X) (H : X.Modules) :
    BddBelow (sSup '' samples π D H) :=
  ⟨0, by rintro _ ⟨T, ht, rfl⟩; exact sample_sup_nonneg π D H ht⟩

/-- A positive threshold cannot be the convention for an empty infimum or a degenerate supremum:
its sample family has a genuine infimum and each sample has a genuine supremum. -/
public lemma genuine_extrema_of_pos (π : X ⟶ Spec (.of k)) (D : Set X) (H : X.Modules)
    (hp : 0 < sInf (sSup '' samples π D H)) :
    IsGLB (sSup '' samples π D H) (sInf (sSup '' samples π D H)) ∧
      ∀ S ∈ samples π D H, IsLUB S (sSup S) := by
  have hb := samples_bddBelow π D H
  constructor
  · apply isGLB_csInf _ hb
    by_contra! he
    simp [he] at hp
  · intro S hs
    have h := hp.trans_le (csInf_le hb (Set.mem_image_of_mem sSup hs))
    have hne : S.Nonempty := by
      by_contra! he
      simp [he] at h
    have hba : BddAbove S := by
      by_contra heu
      rw [Real.sSup_of_not_bddAbove heu] at h
      exact lt_irrefl _ h
    exact isLUB_csSup hne hba

/-- Slope membership is a closed condition: pseudoeffectivity is a closed cone and the
testing function varies continuously with the real coefficient. -/
public lemma isClosed_slopes (L H : X.Modules) : IsClosed (slopes L H) := by
  change IsClosed (Set.Ici 0 ∩ (fun t : ℝ => numClass L - t • numClass H) ⁻¹' pseudoeff X)
  exact isClosed_Ici.inter (isClosed_closure.preimage (continuous_const.sub
    (continuous_id.smul continuous_const)))

/-- If the geometric infimum is positive, the supremum of each sampled slope set is itself a
pseudoeffective slope. This is attainment on a fixed resolution, not attainment of the infimum
over all resolutions. -/
public lemma sample_sup_mem_of_pos (π : X ⟶ Spec (.of k)) (D : Set X) (H : X.Modules)
    (hp : 0 < sInf (sSup '' samples π D H)) {S : Set ℝ} (hS : S ∈ samples π D H) : sSup S ∈ S := by
  have hpos := hp.trans_le (csInf_le (samples_bddBelow π D H) (Set.mem_image_of_mem sSup hS))
  have hc : IsClosed S := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hS
    exact isClosed_slopes _ _
  apply hc.csSup_mem
  · by_contra! he
    simp [he] at hpos
  · exact ⟨sSup S, ((genuine_extrema_of_pos π D H hp).2 S hS).1⟩

/-- A common rational number strictly above `c` is exceeded by an actual pseudoeffective
slope on every tested geometric resolution. -/
public lemma exists_uniform_slope_margin (π : X ⟶ Spec (.of k)) (D : Set X) (H : X.Modules)
    {c : ℝ} (hc : 0 < c) (hct : c < slopeThreshold π D H) :
    let a := Spec.algebraMap k (AlgebraicClosure k)
    let p := pullback.fst π a
    let q := pullback.snd π a
    ∃ m n : ℕ, 0 < n ∧ c < (m : ℝ) / n ∧ (m : ℝ) / n < slopeThreshold π D H ∧
      ∀ {Y : Scheme.{0}} (i : Y ⟶ pullback π a), Tested q (p ⁻¹' D) i →
        ∀ {V : Scheme.{0}} (f : V ⟶ Y), Resolution (i ≫ q) (i ⁻¹' (p ⁻¹' D)) f →
          ∃ s : ℝ, (m : ℝ) / n < s ∧
            s ∈ slopes (logK (i ≫ q) (i ⁻¹' (p ⁻¹' D)) f)
              ((Scheme.Modules.pullback (f ≫ i)).obj ((Scheme.Modules.pullback p).obj H)) := by
  intro a p q
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hct
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr (show 0 ≤ r by
    exact_mod_cast (hc.trans hr).le))
  rw [Rat.cast_def, hm, Int.cast_natCast] at hr hr'
  refine ⟨m, r.den, r.den_pos, hr, hr', ?_⟩
  intro Y i hi V f hf
  let H' := (Scheme.Modules.pullback p).obj H
  let S := slopes (logK (i ≫ q) (i ⁻¹' (p ⁻¹' D)) f) ((Scheme.Modules.pullback (f ≫ i)).obj H')
  have hs : S ∈ samples q (p ⁻¹' D) H' := ⟨Y, i, hi, V, f, hf, rfl⟩
  have hb := samples_bddBelow q (p ⁻¹' D) H'
  have hsup : (m : ℝ) / r.den < sSup S := hr'.trans_le (csInf_le hb ⟨S, hs, rfl⟩)
  rcases Set.eq_empty_or_nonempty S with he | hne
  · rw [he, Real.sSup_empty] at hsup
    exact (not_lt_of_ge (hc.trans hr).le hsup).elim
  · by_contra! hall
    exact hsup.not_ge (csSup_le hne fun s hs => not_lt.mp fun h => hall s h hs)

end AbcDConjecture.Vojta.Geometry.OpenHeight
