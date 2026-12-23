/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Geometry.Counting.Arithmetic
import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.FiniteType

/-! # Finite contact outside a closed boundary

A point of a finite type affine chart over the integers has integral coordinates at all but
finitely many primes: it suffices to check a finite family of ring generators. Choosing the
chart in the complement of the closed boundary then produces extensions disjoint from that
boundary. Properness and separatedness identify them with the reductions in the model.
-/

open AlgebraicGeometry CategoryTheory IsDedekindDomain Filter NumberField
open AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.Comparison

variable {F : Type} [Field F] [NumberField F]

/-- A map from a finite type `ℤ`-algebra into a number field takes values in its valuation
ring at all but finitely many finite places, simultaneously on the entire source ring. -/
public lemma eventually_integral_hom {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]
    (f : R →+* F) : ∀ᶠ v : FinPlace F in cofinite, ∀ a, f a ∈ (v.valuation F).valuationSubring := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  have mem (r : R) : ∀ᶠ v : FinPlace F in cofinite, f r ∈ (v.valuation F).valuationSubring := by
    by_cases h : f r = 0
    · simp [h]
    · filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one h)] with v hv
      exact (Geometry.mem_finRing _ _).mpr hv.le
  filter_upwards [s.eventually_all.mpr fun r _ => mem r] with v hv
  let A : Subring R := (v.valuation F).valuationSubring.toSubring.comap f
  have h : (⊤ : Subalgebra ℤ R) ≤ subalgebraOfSubring A := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact hv
  exact fun _ => h trivial

variable {k : Type} [Field k] [NumberField k] [Algebra k F] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}

/-- At an algebraic point outside the boundary, the set of primes with contact on the given
model is finite. No archimedean height or bound on the degree is required. -/
public lemma finite_contact (M : CountingModel π) (x : Pt π F) (D : Set X) (hd : IsClosed D)
    (hx : x.val (IsLocalRing.closedPoint F) ∉ D) : {w | Hit M D x w}.Finite := by
  classical
  let C := closure (M.j '' D)
  have hm : M.j (x.val (IsLocalRing.closedPoint F)) ∉ C := by
    change x.val _ ∉ M.j ⁻¹' closure _
    rwa [M.preimage_boundary D hd]
  let U : M.Y.Opens := ⟨Cᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨V, aff, hv, hle⟩ := exists_isAffineOpen_mem_and_subset (show _ ∈ U from hm)
  let y := x.val ≫ M.j
  let g : Spec (.of F) ⟶ V.toScheme := IsOpenImmersion.lift V.ι y (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint F)])
  have hg : g ≫ V.ι = y := IsOpenImmersion.lift_fac ..
  let R : CommRingCat := Γ(M.Y, V)
  let i := aff.isoSpec.inv ≫ V.ι
  have : IsOpenImmersion i := IsOpenImmersion.comp aff.isoSpec.inv V.ι
  let A := (M.S₀ : Set (FinPlace k)).integer k
  let := (Spec.preimage (i ≫ M.model)).hom.toAlgebra
  have he : Spec.algebraMap A R = i ≫ M.model := Spec.map_preimage _
  have := M.proper
  have : Algebra.FiniteType A R := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp
      (show LocallyOfFiniteType (Spec.algebraMap A R) from he.symm ▸ inferInstance))
  have := Geometry.countingBase_finiteType M.S₀
  have : Algebra.FiniteType ℤ R := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let f := (Spec.preimage (g ≫ aff.isoSpec.hom)).hom
  suffices hh : ∀ᶠ w in cofinite, ¬ Hit M D x w by
    simpa only [not_not] using eventually_cofinite.mp hh
  filter_upwards [eventually_integral_hom f] with w hw
  rintro ⟨hw', hit⟩
  let b := f.codRestrict (w.valuation F).valuationSubring hw
  let z := Spec.map (CommRingCat.ofHom b) ≫ i
  have hz : Spec.map (CommRingCat.ofHom (w.valuation F).valuationSubring.subtype) ≫ z = y := by
    dsimp only [z, i]
    rw [← Category.assoc, ← Spec.map_comp]
    change Spec.map (Spec.preimage _) ≫ _ = _
    rw [Spec.map_preimage, Category.assoc, Iso.hom_inv_id_assoc, hg]
  have hhit := (M.contact_iff D x hw' z hz).mp ⟨hw', hit⟩
  apply hle (aff.isoSpec.inv (Spec.map (CommRingCat.ofHom b) (IsLocalRing.closedPoint _))).property
  exact hhit

end AbcDConjecture.Vojta.Comparison
