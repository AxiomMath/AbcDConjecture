/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.Lang.CurveDegree
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.NoetherianSpace
import AbcDConjecture.Transcendence.Geo.Point.Section
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Proj.VeryAmple
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.RawSections
import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import AbcDConjecture.Vojta.Noetherian
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Detecting maps at a high-degree closed point

An ample bundle cuts out the complement of a closed set by sections of a common power. A uniform
pullback-degree bound gives a threshold for detecting avoidance; the same criterion on the diagonal
gives injectivity of evaluation. On a geometric curve the degree is computed by zeros of nonzero
sections and is additive under tensor product.
-/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw unitOpen)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap rawMap isUnit_rawMap comp_lineMap)
open AbcDConjecture.Transcendence

namespace AbcDConjecture.Vojta.Geometry.Lang

open Bridge

variable {k : Type} [Field k] {C Z : Scheme.{0}} (c : C ⟶ Spec (.of k))

local notation "a" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Cgeom" => (pullback c a : Scheme)
local notation "q" => pullback.fst c a
local notation:max "gdeg" L:arg => degree (Functor.obj (Scheme.Modules.pullback q) L)

private lemma geomDegree_mul
    (tensor_deg : ∀ (L M : (Cgeom).Modules), IsLine L → IsLine M →
      degree (tensor L M) = degree L + degree M)
    (L M : Line C) :
    gdeg (sheaf (L * M)) = gdeg (sheaf L) + gdeg (sheaf M) := by
  obtain ⟨e⟩ := Line.realize_pull (L * M) q
  obtain ⟨eL⟩ := Line.realize_pull L q
  obtain ⟨eM⟩ := Line.realize_pull M q
  obtain ⟨i⟩ := Line.realize_tensor (lineMap q L) (lineMap q M)
  rw [Comparison.degree_iso e, Comparison.degree_iso eL, Comparison.degree_iso eM, map_mul,
    Comparison.degree_iso i]
  exact tensor_deg _ _ ((Line.exists_iff _).mp ⟨_, ⟨Iso.refl _⟩⟩)
    ((Line.exists_iff _).mp ⟨_, ⟨Iso.refl _⟩⟩)

private lemma geomDegree_pow
    (tensor_deg : ∀ (L M : (Cgeom).Modules), IsLine L → IsLine M →
      degree (tensor L M) = degree L + degree M)
    (L : Line C) (n : ℕ) :
    gdeg (sheaf (L ^ n)) = n * gdeg (sheaf L) := by
  induction n with
  | zero =>
    have h := geomDegree_mul c tensor_deg (1 : Line C) 1
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ n ih => rw [pow_succ, geomDegree_mul c tensor_deg, ih, Nat.cast_succ, add_mul, one_mul]

open Filter in
private lemma cut [TopologicalSpace.NoetherianSpace Z] {H : Line Z}
    (h : H.IsAmple) (V : Z.Opens) :
    ∃ n : ℕ, ∀ x ∈ V, ∃ s : Raw Z, (H ^ n).Reg s ∧ x ∈ unitOpen Z s ∧ unitOpen Z s ≤ V := by
  have : CompactSpace {x : Z // x ∈ V} := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (V : Set Z))
  suffices ∀ᶠ n : ℕ in atTop, ∀ x : {x : Z // x ∈ V}, ∃ s : Raw Z,
      (H ^ n).Reg s ∧ x.val ∈ unitOpen Z s ∧ unitOpen Z s ≤ V by
    obtain ⟨n, hn⟩ := this.exists
    exact ⟨n, fun x hx => hn ⟨x, hx⟩⟩
  apply LineBundle.compact_eventually
  intro x
  obtain ⟨U, hx, -, le, hU⟩ := h.exists_eventually_unitOpen 1 x.property
  refine ⟨_, (U.isOpen.preimage continuous_subtype_val).mem_nhds hx, ?_⟩
  filter_upwards [hU] with n hn y hy
  obtain ⟨s, hs, e⟩ := hn
  exact ⟨s, by simpa only [mul_one] using hs, by rw [e]; exact hy, e.le.trans le⟩

variable [LocallyOfFiniteType c] [QuasiCompact c] [GeometricallyIntegral c]

private lemma detect_reg (dim : topologicalKrullDim ↥Cgeom = 1)
    (section_deg : ∀ (L : (Cgeom).Modules) (_ : IsLine L) (s : Γ(L, ⊤)),
      s ≠ 0 → degree L = zeros L s)
    {L : Line C} {s : Raw C} (hs : L.Reg s) (hne : ∃ z, IsUnit (s z))
    {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K]
    (t : Spec (.of K) ⟶ C) [Mono t] (ht : t ≫ c = Spec.algebraMap k K)
    (hd : gdeg (sheaf L) < Module.finrank k K) (x : Spec (.of K)) :
    IsUnit (s (t x)) := by
  have : IsIntegral Cgeom :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := c)) _ a
  have : Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨w, rfl⟩ := (q).surjective z
  let M := lineMap q L
  obtain ⟨u, hu⟩ := (sections_iff M ⊤ (rawMap q s)).mp ((hs.pull q).regOn _)
  have hM : IsLine (sheaf M) := (Line.exists_iff _).mp ⟨M, ⟨Iso.refl _⟩⟩
  have hgen (y : ↥Cgeom) : Generates (sheaf M) u y trivial ↔ IsUnit (s (q y)) := by
    have eq := Comparison.sectionToRaw_generates (pullback.snd c a) (trivialization M) u y
    change Generates (sheaf M) u y trivial ↔ IsUnit (eval M u y trivial) at eq
    exact eq.trans ((iff_of_eq (congrArg IsUnit (hu y trivial))).trans (isUnit_rawMap q s y))
  have hnonzero : u ≠ 0 := by
    intro e
    have hw := hu w trivial
    rw [e] at hw
    have hzero : eval M (0 : Γ(sheaf M, ⊤)) w trivial = 0 := by
      unfold eval
      rw [map_zero, map_zero]
    exact not_isUnit_zero (hzero ▸ (hw.symm ▸ (isUnit_rawMap q s w).mpr hz))
  obtain ⟨e⟩ := Line.realize_pull L q
  have hcount : zeros (sheaf M) u < Module.finrank k K := by
    rw [Comparison.degree_iso e, section_deg _ hM u hnonzero, Int.ofNat_lt] at hd
    exact hd
  obtain ⟨hlen, hfin, -⟩ := curve_finite_zeros (pullback.snd c a) dim hM u hnonzero
  obtain ⟨y, hy, hgy⟩ := detect_zeros c t ht x u hlen hfin hcount
  rw [← hy]
  exact (hgen y).mp hgy

/-- A sufficiently high-degree separable closed point detects whether a bounded-degree map
is contained in a closed subset of an ample target. -/
public lemma detect_maps
    (tensor_deg : ∀ (L M : (Cgeom).Modules), IsLine L → IsLine M →
      degree (tensor L M) = degree L + degree M)
    (dim : topologicalKrullDim ↥Cgeom = 1)
    (section_deg : ∀ (L : (Cgeom).Modules) (_ : IsLine L) (s : Γ(L, ⊤)),
      s ≠ 0 → degree L = zeros L s)
    [TopologicalSpace.NoetherianSpace Z] {E : Set Z} (hE : IsClosed E)
    {H : Line Z} (hH : H.IsAmple) (d : ℤ) :
    ∃ N : ℕ, ∀ {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K]
      (t : Spec (.of K) ⟶ C) [Mono t], t ≫ c = Spec.algebraMap k K → N < Module.finrank k K →
      ∀ f : C ⟶ Z, gdeg (sheaf (lineMap f H)) ≤ d → f ⁻¹' E ≠ Set.univ →
        ∀ x, (t ≫ f) x ∉ E := by
  obtain ⟨n, hn⟩ := cut hH ⟨Eᶜ, hE.isOpen_compl⟩
  refine ⟨((n : ℤ) * d).toNat, ?_⟩
  intro K _ _ _ _ t _ ht hN f bound ne x
  obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr ne
  obtain ⟨s, hs, hzs, le⟩ := hn (f z) hz
  have hunit (y : C) : IsUnit (rawMap f s y) ↔ f y ∈ unitOpen Z s := by
    rw [isUnit_rawMap, hs.mem_unitOpen]
  have hdeg : gdeg (sheaf (lineMap f (H ^ n))) < Module.finrank k K := by
    rw [map_pow, geomDegree_pow c tensor_deg]
    exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n)).trans_lt (by omega)
  exact le ((hunit _).mp (detect_reg c dim section_deg (hs.pull f) ⟨z, (hunit z).mpr hzs⟩
    t ht hdeg x))

private lemma diag_iff {R T : Scheme.{0}} (p : Z ⟶ R) [IsSeparated p]
    (f : T ⟶ pullback p p) [IsReduced T] :
    f ⁻¹' Set.range (pullback.diagonal p) = Set.univ ↔
      f ≫ pullback.fst p p = f ≫ pullback.snd p p := by
  rw [Set.preimage_eq_univ_iff]
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := AbcDConjecture.AlgebraicGeometry.IsClosedImmersion.exists_lift_of_reduced
      f (pullback.diagonal p) h
    simp
  · intro h
    have eq : f = (f ≫ pullback.fst p p) ≫ pullback.diagonal p := by
      apply pullback.hom_ext
      · simp
      · simpa using h.symm
    rw [eq]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩

/-- Bounded-degree maps over the base field can all be evaluated at the same high-degree
separable closed point. Their values avoid the prescribed exceptional set and distinguish the
maps. The degree bound is on the geometric degrees of the pullbacks of the chosen very ample
bundle. On an integral projective geometric curve, the two degree rules can be supplied by
`Numerical.curveFacts` via `CurveFacts.tensor_deg` and `CurveFacts.section_deg`. -/
public lemma one_point_of_degree_bound
    (tensor_deg : ∀ (L M : (Cgeom).Modules), IsLine L → IsLine M →
      degree (tensor L M) = degree L + degree M)
    (dim : topologicalKrullDim ↥Cgeom = 1)
    (section_deg : ∀ (L : (Cgeom).Modules) (_ : IsLine L) (s : Γ(L, ⊤)),
      s ≠ 0 → degree L = zeros L s)
    (p : Z ⟶ Spec (.of k)) [IsProjective p]
    {E : Set Z} (hE : IsClosed E) {H : Line Z} (hH : H.IsVeryAmple p)
    (P : Set (C ⟶ Z)) (hP : ∀ f ∈ P, f ≫ p = c ∧ f ⁻¹' E ≠ Set.univ)
    (d : ℤ) (hd : ∀ f ∈ P, gdeg ((Scheme.Modules.pullback f).obj (sheaf H)) ≤ d) :
    ∃ N : ℕ, ∀ {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K]
      (t : Spec (.of K) ⟶ C) [Mono t], t ≫ c = Spec.algebraMap k K → N < Module.finrank k K →
      (∀ f ∈ P, ∀ x, (t ≫ f) x ∉ E) ∧ Set.InjOn (t ≫ ·) P := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton c
  have : IsProper p := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper p
  have := isNoetherian_of_finiteType p
  have := isNoetherian_of_finiteType (pullback.snd p p ≫ p)
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p p ≫ p)
  have bd (f) (hf : f ∈ P) : gdeg (sheaf (lineMap f H)) ≤ d := by
    obtain ⟨e⟩ := Line.realize_pull H f
    rw [← Comparison.degree_iso ((Scheme.Modules.pullback q).mapIso e)]
    exact hd f hf
  have ample := ((hH.baseChange (IsPullback.of_hasPullback p p)).comp hH).isAmple
  obtain ⟨u, hu⟩ := detect_maps c tensor_deg dim section_deg hE hH.isAmple d
  obtain ⟨v, hv⟩ := detect_maps c tensor_deg dim section_deg
    (pullback.diagonal p).isClosedEmbedding.isClosed_range ample (d + d)
  refine ⟨max u v, ?_⟩
  intro K _ _ _ _ t _ ht hN
  obtain ⟨nu, nv⟩ := max_lt_iff.mp hN
  refine ⟨fun f hf => hu t ht nu f (bd f hf) (hP f hf).2, ?_⟩
  intro f hf g hg eq
  let j := pullback.lift f g ((hP f hf).1.trans (hP g hg).1.symm)
  have hj₁ : j ≫ pullback.fst p p = f := pullback.lift_fst ..
  have hj₂ : j ≫ pullback.snd p p = g := pullback.lift_snd ..
  have hatPoint := (diag_iff p (t ≫ j)).mpr (by
    simpa only [Category.assoc, hj₁, hj₂] using eq)
  have hj : gdeg (sheaf (lineMap j (lineMap (pullback.fst p p) H *
      lineMap (pullback.snd p p) H))) ≤ d + d := by
    rw [map_mul, geomDegree_mul c tensor_deg, ← MonoidHom.comp_apply, ← comp_lineMap,
      ← MonoidHom.comp_apply, ← comp_lineMap, hj₁, hj₂]
    exact add_le_add (bd f hf) (bd g hg)
  -- Equality at the test point forces the paired map to lie in the diagonal.
  have hdiag : j ⁻¹' Set.range (pullback.diagonal p) = Set.univ := by
    by_contra ne
    let x : Spec (.of K) := IsLocalRing.closedPoint K
    exact hv t ht nv j hj ne x (hatPoint.ge (Set.mem_univ x))
  simpa only [hj₁, hj₂] using (diag_iff p j).mp hdiag

end AbcDConjecture.Vojta.Geometry.Lang
