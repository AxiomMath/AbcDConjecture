/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Lang.AdmissibleSets
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Geometry.Counting.Arithmetic
import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
import AbcDConjecture.Vojta.Geometry.Lang.IntegralLifts
import AbcDConjecture.Vojta.Geometry.Marking.GenericInclusions
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Bases

/-!
# Uniform counting bounds for admissible sets over number fields

Over one generic open, all points of an admissible set lift to sections avoiding the boundary.
The valuation rings of all but finitely many primes map to that open, so the same finite set of
primes bounds the truncated count of every point in the family.
-/

open _root_.AlgebraicGeometry CategoryTheory Filter IsDedekindDomain NumberField
open AbcDConjecture.Transcendence.Arith (Place FinPlace)
open scoped nonZeroDivisors

namespace AbcDConjecture.Vojta

variable {K : Type} [Field K] [NumberField K]

/-- The fraction field of the `S`-integers gives the generic inclusion of the base. -/
private lemma generic_base (S : Finset (FinPlace K)) :
    Geometry.IsGenericInclusion
      (Spec.map (CommRingCat.ofHom ((S : Set (FinPlace K)).integer K).val.toRingHom)) := by
  let A := (S : Set (FinPlace K)).integer K
  let η := Spec.algebraMap A K
  change Geometry.IsGenericInclusion η
  have : IsPreimmersion η := .of_isLocalization (nonZeroDivisors A)
  have : IsDominant η := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap A K))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective A K)]
    exact bot_le
  exact Geometry.IsGenericInclusion.of_isDominant η

/-- A generic open of the spectrum of the `S`-integers contains the images of the
valuation rings at all but finitely many finite places. -/
private lemma lift_open {S : Finset (FinPlace K)}
    {U : (Spec (.of ((S : Set (FinPlace K)).integer K))).Opens}
    (i : Spec (.of K) ⟶ U.toScheme)
    (hi : i ≫ U.ι = Spec.map (CommRingCat.ofHom ((S : Set (FinPlace K)).integer K).val.toRingHom)) :
    ∀ᶠ w : FinPlace K in cofinite, ∃ g : Spec (.of (w.valuation K).valuationSubring) ⟶ U.toScheme,
      Spec.map (CommRingCat.ofHom (w.valuation K).valuationSubring.subtype) ≫ g = i := by
  classical
  let A := (S : Set (FinPlace K)).integer K
  let a := A.val.toRingHom
  let z := IsLocalRing.closedPoint K
  have hz : Spec.map (CommRingCat.ofHom a) z ∈ U := by
    rw [← hi]
    exact (i z).property
  obtain ⟨_, ⟨f, rfl⟩, hf, hf'⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).exists_subset_of_mem_open
      hz U.isOpen
  have hn : a f ≠ 0 := by
    change a f ∉ z.asIdeal at hf
    intro h
    exact hf (h.symm ▸ z.asIdeal.zero_mem)
  filter_upwards [S.eventually_cofinite_notMem,
    Place.eventually_iff_fin.mp (Place.eventually_one hn)] with w hw hv
  let b := a.codRestrict (w.valuation K).valuationSubring
    (fun x => Set.integer_valuation_le_one (S : Set (FinPlace K)) K x hw)
  have hu : IsUnit (b f) := (Geometry.val_unit w (b f)).mpr hv.ge
  have hrange : Set.range (Spec.map (CommRingCat.ofHom b)) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    refine hf' ?_
    change b f ∉ x.asIdeal
    intro h
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  refine ⟨IsOpenImmersion.lift _ _ hrange, ?_⟩
  rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Spec.map_comp, hi]
  rfl

namespace CountingModel

variable {X : Scheme.{0}} {π : X ⟶ Spec (.of K)}

/-- The truncated count is uniformly bounded on any admissible set of rational points. -/
public lemma admissible (M : CountingModel π) {D : Set X} (hD : IsClosed D)
    {P : Set (Spec (.of K) ⟶ X)} (hP : Geometry.Lang.Admissible π D P) :
    ∃ C : ℝ, ∀ x : Pt π K, x.val ∈ P → count M D x ≤ C := by
  classical
  by_cases hd : D = ∅
  · subst D
    exact ⟨0, fun x _ => (M.count_empty x).le⟩
  have := M.proper
  have := Geometry.countingBase_finiteType M.S₀
  have := Algebra.FiniteType.isNoetherianRing ℤ ((M.S₀ : Set (FinPlace K)).integer K)
  obtain ⟨U, i, hi, lift⟩ := hP.exists_lifts hd (generic_base M.S₀) M.model M.j
    M.genericFibre.w isClosed_closure (M.preimage_boundary D hD).subset
  let S := {w | ∃ x : Pt π K, x.val ∈ P ∧ Hit M D x w}
  have hs : S.Finite := by
    refine (eventually_cofinite.mp (lift_open i hi)).subset ?_
    rintro w ⟨x, hx, hc⟩ ⟨g, hg⟩
    obtain ⟨s, -, e, avoid⟩ := lift x.val hx
    have hy : Spec.map (CommRingCat.ofHom (w.valuation K).valuationSubring.subtype) ≫ g ≫ s =
        x.val ≫ M.j := by
      rw [← Category.assoc, hg, e]
    exact avoid _ ((M.contact_iff D x hc.1 (g ≫ s) hy).mp hc)
  refine ⟨(∑ w ∈ hs.toFinset, |logAbsoluteNorm w|) / Module.finrank ℚ K, fun x hx => ?_⟩
  unfold count
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset)]
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => ?_) (Nat.cast_nonneg _)
    split
    · exact le_abs_self _
    · exact abs_nonneg _
  · intro w hw
    apply hs.mem_toFinset.mpr
    refine ⟨x, hx, ?_⟩
    by_contra h
    exact hw (ite_eq_right h)

end CountingModel

end AbcDConjecture.Vojta
