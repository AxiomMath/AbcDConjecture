/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.CoordinatePoint
public import AbcDConjecture.Vojta.Statements
public import Mathlib.LinearAlgebra.Projectivization.Basic
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Transcendence.Geo.Proj.AppLE
import AbcDConjecture.Transcendence.Geo.Proj.Chart
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-! # Homogeneous coordinates on the field-valued points of the polynomial Proj -/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

variable {k : Type} [Field k] {n : ℕ}

section ChartSections

variable {R S : Type} [CommRing R] [CommRing S] {ι : Type}

/-- The open of literal polynomial Proj where `X i` does not vanish. -/
public abbrev coordinateOpen (R : Type) [CommRing R] (i : ι) :
    (Proj (homogeneousSubmodule ι R)).Opens :=
  Proj.basicOpen (homogeneousSubmodule ι R) (X i)

private theorem chartInclusion_preimage (i : ι) :
    ⊤ ≤ chartInclusion R i ⁻¹ᵁ coordinateOpen R i := by
  have h : (chartInclusion R i).opensRange = coordinateOpen R i := Proj.opensRange_awayι ..
  intro x _
  change chartInclusion R i x ∈ coordinateOpen R i
  rw [← h]
  exact ⟨x, rfl⟩

/-- The coordinate point lands in its chosen standard open on the whole source. -/
public theorem coordinatePoint_preimage (φ : R →+* S) (a : ι → S) (i : ι) (hi : IsUnit (a i)) :
    ⊤ ≤ coordinatePoint φ a i hi ⁻¹ᵁ coordinateOpen R i :=
  fun _ _ ↦ chartInclusion_preimage (R := R) i trivial

end ChartSections

/-- The `k`-point over `k` defined in the chart of a nonzero coordinate. -/
@[expose] public def fieldCoordinatePoint (v : Fin n → k) (i : Fin n) (hi : v i ≠ 0) :
    Vojta.Pt (projection k n) k :=
  ⟨coordinatePoint (RingHom.id k) v i hi.isUnit,
    coordinatePoint_projection (RingHom.id k) v i hi.isUnit⟩

/-- The `i`th chart contains the field-valued coordinate point when `v i` is nonzero. -/
public theorem fieldCoordinatePoint_preimage (v : Fin n → k) (i : Fin n) (hi : v i ≠ 0) :
    ⊤ ≤ (fieldCoordinatePoint v i hi).val ⁻¹ᵁ coordinateOpen k i :=
  coordinatePoint_preimage (RingHom.id k) v i hi.isUnit

/-- Homogeneous evaluation at the `k`-point defined by the given coordinates. -/
public theorem fieldCoordinatePoint_mem_zeroLocus (v : Fin n → k) (i : Fin n) (hi : v i ≠ 0)
    {d : ℕ} {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous d) :
    (fieldCoordinatePoint v i hi).val (IsLocalRing.closedPoint _) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) k) {f} ↔ eval v f = 0 := by
  change coordinatePoint (RingHom.id k) v i hi.isUnit (IsLocalRing.closedPoint _) ∈ _ ↔ _
  rw [coordinatePoint_mem_zeroLocus_iff _ _ _ _ _ hf,
    show (IsLocalRing.closedPoint k).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,
    Ideal.mem_bot]
  rfl

private theorem variableCharts_cover (R : Type) [CommRing R] (ι : Type) :
    ⨆ i : ι, Proj.basicOpen (homogeneousSubmodule ι R) (X i) = ⊤ := by
  let A := homogeneousSubmodule ι R
  refine Proj.iSup_basicOpen_eq_top' A _ (fun i ↦ ⟨1, isHomogeneous_X R i⟩) ?_
  refine top_le_iff.mp ?_
  rintro f -
  induction f using MvPolynomial.induction_on with
  | C r =>
    exact (Algebra.adjoin (A 0) (Set.range (X : ι → MvPolynomial ι R))).algebraMap_mem
      ⟨C r, isHomogeneous_C ι r⟩
  | add _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul_X _ i h => exact mul_mem h (Algebra.subset_adjoin ⟨i, rfl⟩)

private abbrev chartConstants (i : Fin n) : k →+* coordinateChart k i :=
  let A := homogeneousSubmodule (Fin n) k
  (algebraMap (A 0) (coordinateChart k i)).comp (algebraMap k (A 0))

private theorem exists_chart_of_fieldPoint (p : Vojta.Pt (projection k n) k) :
    ∃ i : Fin n, p.val (IsLocalRing.closedPoint k) ∈
      Proj.basicOpen (homogeneousSubmodule (Fin n) k) (X i) :=
  TopologicalSpace.Opens.mem_iSup.mp (by rw [variableCharts_cover]; trivial)

private theorem fieldPoint_chart_factor (p : Vojta.Pt (projection k n) k) (i : Fin n)
    (hi : p.val (IsLocalRing.closedPoint k) ∈
      Proj.basicOpen (homogeneousSubmodule (Fin n) k) (X i)) :
    ∃ g : coordinateChart k i →+* k,
      (∀ r, g (chartConstants i r) = r) ∧
      Spec.map (CommRingCat.ofHom g) ≫ chartInclusion k i = p.val := by
  have hrange : Set.range p.val ⊆ Set.range (chartInclusion k i) := by
    rintro _ ⟨x, rfl⟩
    rw [show x = IsLocalRing.closedPoint k from Subsingleton.elim (α := PrimeSpectrum k) _ _]
    change p.val (IsLocalRing.closedPoint k) ∈ (chartInclusion k i).opensRange
    rwa [Proj.opensRange_awayι]
  let l := IsOpenImmersion.lift (chartInclusion k i) p.val hrange
  let g := Spec.preimage l
  have hl : Spec.map g ≫ chartInclusion k i = p.val := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  refine ⟨g.hom, fun r ↦ ?_, hl⟩
  have h := congrArg (fun f ↦ f ≫ projection k n) hl
  rw [Category.assoc, chartInclusion_projection, p.property, ← Spec.map_comp] at h
  exact ConcreteCategory.congr_hom (Spec.map_injective h) r

/-- Over the same field, a point of polynomial Proj is determined by its underlying point. -/
public theorem fieldPoint_ext {p q : Vojta.Pt (projection k n) k}
    (h : p.val (IsLocalRing.closedPoint k) = q.val (IsLocalRing.closedPoint k)) : p = q := by
  obtain ⟨i, hi⟩ := exists_chart_of_fieldPoint p
  obtain ⟨g, hg, hp⟩ := fieldPoint_chart_factor p i hi
  obtain ⟨g', hg', hq⟩ := fieldPoint_chart_factor q i (h ▸ hi)
  let x : ↥(Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
  change p.val x = q.val x at h
  rw [← hp, ← hq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  have hk := (chartInclusion k i).isOpenEmbedding.injective h
  have hker (x : coordinateChart k i) : g x = 0 ↔ g' x = 0 := by
    change g x ∈ (⊥ : Ideal k) ↔ g' x ∈ (⊥ : Ideal k)
    rw [← IsLocalRing.maximalIdeal_eq_bot]
    change x ∈ ((Spec.map (CommRingCat.ofHom g)) (IsLocalRing.closedPoint k)).asIdeal ↔
      x ∈ ((Spec.map (CommRingCat.ofHom g')) (IsLocalRing.closedPoint k)).asIdeal
    rw [hk]
  have he : g = g' := by
    ext x : 1
    have hx : g (x - chartConstants i (g x)) = 0 := by rw [map_sub, hg, sub_self]
    have hx' := (hker _).mp hx
    rwa [map_sub, hg', sub_eq_zero, eq_comm] at hx'
  apply Subtype.ext
  rw [← hp, ← hq, he]

private theorem fieldCoordinatePoint_eq_of_eval {v w : Fin n → k} {i j : Fin n}
    (hi : v i ≠ 0) (hj : w j ≠ 0)
    (h : ∀ (d : ℕ) (f : MvPolynomial (Fin n) k), f.IsHomogeneous d →
      (eval v f = 0 ↔ eval w f = 0)) :
    fieldCoordinatePoint v i hi = fieldCoordinatePoint w j hj := by
  apply fieldPoint_ext
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d f hf
  let p := (fieldCoordinatePoint v i hi).val (IsLocalRing.closedPoint k)
  let q := (fieldCoordinatePoint w j hj).val (IsLocalRing.closedPoint k)
  have hs (z : ProjectiveSpectrum (homogeneousSubmodule (Fin n) k)) :
      z ∈ ProjectiveSpectrum.zeroLocus _ {f} ↔ f ∈ z.asHomogeneousIdeal :=
    (ProjectiveSpectrum.mem_zeroLocus _ z _).trans Set.singleton_subset_iff
  change f ∈ p.asHomogeneousIdeal ↔ f ∈ q.asHomogeneousIdeal
  rw [← hs p, ← hs q]
  have hf' := (mem_homogeneousSubmodule _ _).mp hf
  exact (fieldCoordinatePoint_mem_zeroLocus v i hi hf').trans
    ((h d f hf').trans (fieldCoordinatePoint_mem_zeroLocus w j hj hf').symm)

/-- Choice of the nonzero coordinate does not affect the resulting field point. -/
public theorem fieldCoordinatePoint_eq (v : Fin n → k) {i j : Fin n}
    (hi : v i ≠ 0) (hj : v j ≠ 0) : fieldCoordinatePoint v i hi = fieldCoordinatePoint v j hj :=
  fieldCoordinatePoint_eq_of_eval hi hj (fun _ _ _ ↦ Iff.rfl)

private theorem fieldCoordinatePoint_smul (v : Fin n → k) (t : k) (ht : t ≠ 0)
    {i j : Fin n} (hi : (t • v) i ≠ 0) (hj : v j ≠ 0) :
    fieldCoordinatePoint (t • v) i hi = fieldCoordinatePoint v j hj := by
  apply fieldCoordinatePoint_eq_of_eval hi hj
  intro d f hf
  change eval₂Hom (RingHom.id k) (t • v) f = 0 ↔ eval₂Hom (RingHom.id k) v f = 0
  have h := AlgebraicGeometry.PSpace.hom_eval_scale hf
    (eval₂Hom (RingHom.id k) (t • v)) (eval₂Hom (RingHom.id k) v) t
    (fun r ↦ (eval₂Hom_C _ _ _).trans (eval₂Hom_C _ _ _).symm)
    (fun j ↦ by
      change eval₂ (RingHom.id k) (t • v) (X j) = t * eval₂ (RingHom.id k) v (X j)
      rw [eval₂_X, eval₂_X]
      rfl)
  rw [h, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ ht)

private theorem exists_ne_zero_coordinate {v : Fin n → k} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  contrapose! hv
  exact funext hv

private def pointOfVector (v : {v : Fin n → k // v ≠ 0}) : Vojta.Pt (projection k n) k :=
  fieldCoordinatePoint v.val (exists_ne_zero_coordinate v.property).choose
    (exists_ne_zero_coordinate v.property).choose_spec

private def pointOfProjectivization :
    Projectivization k (Fin n → k) → Vojta.Pt (projection k n) k :=
  Projectivization.lift pointOfVector fun a b t h ↦ by
    have ht : t ≠ 0 := fun e ↦ a.property (by simpa [e] using h)
    rcases a with ⟨a, ha⟩
    change a = t • b.val at h
    subst a
    exact fieldCoordinatePoint_smul b.val t ht _ _

private theorem pointOfProjectivization_mk (v : Fin n → k) (hv : v ≠ 0)
    (i : Fin n) (hi : v i ≠ 0) : pointOfProjectivization (Projectivization.mk k v hv) =
      fieldCoordinatePoint v i hi := by
  unfold pointOfProjectivization
  rw [Projectivization.lift_mk]
  exact fieldCoordinatePoint_eq v _ hi

private theorem pointOfProjectivization_injective :
    Function.Injective (pointOfProjectivization (k := k) (n := n)) := by
  intro x y
  induction x using Projectivization.ind with
  | h v hv =>
    induction y using Projectivization.ind with
    | h w hw =>
      obtain ⟨i, hi⟩ := exists_ne_zero_coordinate hv
      obtain ⟨l, hl⟩ := exists_ne_zero_coordinate hw
      intro h
      rw [pointOfProjectivization_mk v hv i hi, pointOfProjectivization_mk w hw l hl] at h
      have hz {d : ℕ} {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous d) :
          eval v f = 0 ↔ eval w f = 0 := by
        rw [← fieldCoordinatePoint_mem_zeroLocus v i hi hf,
          ← fieldCoordinatePoint_mem_zeroLocus w l hl hf, h]
      have hwi : w i ≠ 0 := by
        have hX := hz (isHomogeneous_X k i)
        rw [eval_X, eval_X] at hX
        exact mt hX.mpr hi
      apply (Projectivization.mk_eq_mk_iff' k v w hv hw).mpr
      refine ⟨v i / w i, funext fun j ↦ ?_⟩
      have hf := (isHomogeneous_C_mul_X (w i) j).sub (isHomogeneous_C_mul_X (w j) i)
      have he := (hz hf).mpr (by simp [mul_comm])
      simp only [map_sub, map_mul, eval_C, eval_X, sub_eq_zero] at he
      symm
      change v j = v i / w i * w j
      calc
        v j = (w i * v j) / w i := by field_simp
        _ = _ := by rw [he, mul_comm (w j), mul_div_right_comm]

private theorem pointOfProjectivization_surjective :
    Function.Surjective (pointOfProjectivization (k := k) (n := n)) := by
  classical
  intro p
  obtain ⟨i, hi⟩ := exists_chart_of_fieldPoint p
  obtain ⟨g, hg, hp⟩ := fieldPoint_chart_factor p i hi
  let v (j : Fin n) := if j = i then 1 else g (chartRatio k i j)
  have vi : v i = 1 := ite_eq_left rfl
  have hvi : v i ≠ 0 := vi.trans_ne one_ne_zero
  have hv : v ≠ 0 := fun h ↦ hvi (congrFun h i)
  refine ⟨Projectivization.mk k v hv, ?_⟩
  rw [pointOfProjectivization_mk v hv i hvi]
  apply Subtype.ext
  rw [← hp]
  change Spec.map (CommRingCat.ofHom (coordinateEval (RingHom.id k) v i hvi.isUnit)) ≫
    chartInclusion k i = Spec.map (CommRingCat.ofHom g) ≫ chartInclusion k i
  congr 2
  apply CommRingCat.hom_ext
  obtain ⟨e, hC, hX⟩ := projective_chart k (Fin n) i
  suffices h : (coordinateEval (RingHom.id k) v i hvi.isUnit).comp e.toRingHom =
      g.comp e.toRingHom from RingHom.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact RingHom.congr_fun h y
  apply MvPolynomial.ringHom_ext
  · intro r
    change coordinateEval (RingHom.id k) v i hvi.isUnit (e (C r)) = g (e (C r))
    rw [hC, coordinateEval_C]
    exact (hg r).symm
  · intro j
    change coordinateEval (RingHom.id k) v i hvi.isUnit (e (X j)) = g (e (X j))
    rw [hX]
    simpa only [vi, mul_one, v, ite_eq_right j.property] using
      coordinateEval_chartRatio (RingHom.id k) v i j.val hvi.isUnit

/-- The canonical equivalence from homogeneous vector classes to points of literal polynomial
Proj over its base field. -/
public def projectivePointEquiv (k : Type) [Field k] (n : ℕ) :
    Projectivization k (Fin n → k) ≃ Vojta.Pt (projection k n) k :=
  Equiv.ofBijective pointOfProjectivization
    ⟨pointOfProjectivization_injective, pointOfProjectivization_surjective⟩

/-- Any nonzero coordinate may be used to compute the image under the field-point equivalence. -/
public theorem projectivePointEquiv_mk (v : Fin n → k) (hv : v ≠ 0) (i : Fin n) (hi : v i ≠ 0) :
    projectivePointEquiv k n (Projectivization.mk k v hv) = fieldCoordinatePoint v i hi :=
  pointOfProjectivization_mk v hv i hi

/-- Evaluating a homogeneous polynomial on a representative detects vanishing at its point. -/
public theorem projectivePointEquiv_mem_zeroLocus (v : Fin n → k) (hv : v ≠ 0)
    {d : ℕ} {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous d) :
    ((projectivePointEquiv k n) (Projectivization.mk k v hv)).val (IsLocalRing.closedPoint _) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) k) {f} ↔ eval v f = 0 := by
  obtain ⟨i, hi⟩ := exists_ne_zero_coordinate hv
  rw [projectivePointEquiv_mk v hv i hi, fieldCoordinatePoint_mem_zeroLocus v i hi hf]

end

end AbcDConjecture.Threshold
