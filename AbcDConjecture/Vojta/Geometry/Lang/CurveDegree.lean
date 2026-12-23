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
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Data.Fintype.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Transcendence.MixedTate.Nori.CurveGeometry
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.KrullDimension
import AbcDConjecture.Vojta.Noetherian
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Data.ENat.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-! # Specialization on curves

Proper maps from an integral curve that are nonconstant on points are finite. Over a
separable closed point of the curve, the distinct conjugate points in the geometric fibre
contribute separately to the total vanishing multiplicity of a section.
-/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace AbcDConjecture.Vojta.Geometry.Lang

variable {k : Type} [Field k] {C : Scheme.{0}}

/-- An integral curve has distinct points. -/
public lemma curve_nontrivial [IsIntegral C] (dim : topologicalKrullDim C = 1) : Nontrivial C :=
  (nontrivial_iff_topologicalKrullDim_pos C).mpr (by rw [dim]; exact zero_lt_one)

/-- A proper closed boundary on an integral finite-type curve consists of finitely many
closed points. -/
public lemma curve_finite [IsIntegral C] (c : C ⟶ Spec (.of k))
    [LocallyOfFiniteType c] [QuasiCompact c] (dim : topologicalKrullDim C = 1)
    {D : Set C} (hD : IsClosed D) (hne : D ≠ Set.univ) :
    D.Finite ∧ D ⊆ closedPoints C := by
  have := LocallyOfFiniteType.jacobsonSpace c
  have := isNoetherian_of_finiteType c
  exact Transcendence.MixedTate.finite_closed_curve dim hD hne

variable {X : Scheme.{0}} {L : X.Modules}

noncomputable local instance (L : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (L.presheaf.stalk x : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) (M := L.val) x

private lemma mult_eq_zero_iff (s : Γ(L, ⊤)) (x : X) :
    mult L s x = 0 ↔ Generates L s x trivial := by
  unfold mult Generates
  rw [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff]

private lemma generates_coordinate {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U)
    (e : (L.presheaf.stalk x : Type) ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x) :
    Generates L s x hx ↔ IsUnit (e (L.presheaf.germ U x hx s)) := by
  unfold Generates
  rw [← (Submodule.map_injective_of_injective e.injective).eq_iff,
    Submodule.map_top, LinearEquiv.range, Submodule.map_span, Set.image_singleton]
  exact Ideal.span_singleton_eq_top

open TopCat.Presheaf in
private lemma local_coordinate (hL : IsLine L) (s : Γ(L, ⊤)) (x : X) :
    ∃ (V : X.Opens) (_ : x ∈ V) (a : Γ(X, V)) (t : Γ(L, V)),
      L.presheaf.map (homOfLE le_top : V ⟶ ⊤).op s = a • t ∧
        ∀ y (hy : y ∈ V), Generates L t y hy := by
  obtain ⟨U, hx, t, ht⟩ := Comparison.isLine_frame L hL x
  have hs : L.presheaf.Γgerm x s ∈
      Submodule.span (X.presheaf.stalk x) {L.presheaf.germ U x hx t} := by
    rw [ht x hx]; trivial
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hs
  obtain ⟨V, le, hxV, a, ha⟩ := X.presheaf.exists_le_germ_eq b hx
  let t' := L.presheaf.map (homOfLE le).op t
  have hxTop : x ∈ (⊤ : X.Opens) := trivial
  have sm (y : X) (hy : y ∈ V) : L.presheaf.germ V y hy (a • t') =
      X.presheaf.germ V y hy a • L.presheaf.germ V y hy t' :=
    PresheafOfModules.germ_smul (R := X.presheaf) (M := L.val) y V hy a t'
  have h : L.presheaf.germ V x hxV (a • t') = L.presheaf.germ ⊤ x hxTop s := by
    rw [sm, ha]
    change b • L.presheaf.germ V x hxV (L.presheaf.map (homOfLE le).op t) = _
    rw [germ_res_apply]
    exact hb
  obtain ⟨W, hxW, i, j, eq⟩ := L.presheaf.germ_eq x hxV hxTop _ _ h
  refine ⟨W, hxW, X.presheaf.map i.op a, L.presheaf.map i.op t', ?_, fun y hy => ?_⟩
  · have : j = homOfLE le_top := Subsingleton.elim _ _
    rw [← this, ← eq, L.map_smul]
  · unfold Generates
    rw [germ_res_apply]
    change Submodule.span (X.presheaf.stalk y)
      {L.presheaf.germ V y (i.le hy) (L.presheaf.map (homOfLE le).op t)} = ⊤
    rw [germ_res_apply]
    exact ht y _

open TopCat.Presheaf in
private lemma germ_global_eq_smul {U : X.Opens} {s : Γ(L, ⊤)} {a : Γ(X, U)} {t : Γ(L, U)}
    (h : L.presheaf.map (homOfLE le_top : U ⟶ ⊤).op s = a • t) (x : X) (hx : x ∈ U) :
    L.presheaf.Γgerm x s = X.presheaf.germ U x hx a • L.presheaf.germ U x hx t := by
  rw [← Γgerm_res_apply L.presheaf (i := homOfLE le_top) x hx, h]
  exact PresheafOfModules.germ_smul (R := X.presheaf) (M := L.val) x U hx a t

private lemma germ_ne_zero [IsIntegral X] (hL : IsLine L) (s : Γ(L, ⊤)) (hs : s ≠ 0) (x : X) :
    L.presheaf.Γgerm x s ≠ 0 := by
  obtain ⟨e⟩ := Comparison.isLine_coords L hL
  have on (y : X) : L.presheaf.Γgerm y s = 0 ↔ L.presheaf.Γgerm (genericPoint X) s = 0 := by
    obtain ⟨U, hy, a, t, heq, h⟩ := local_coordinate hL s y
    have hη := (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr ⟨y, trivial, hy⟩
    have atPoint (z : X) (hz : z ∈ U) : L.presheaf.Γgerm z s = 0 ↔ a = 0 := by
      have hu := (generates_coordinate t z hz (e z)).mp (h z hz)
      rw [← (e z).map_eq_zero_iff, germ_global_eq_smul heq z hz, LinearEquiv.map_smul, smul_eq_mul,
        mul_eq_zero, or_iff_left hu.ne_zero]
      exact map_eq_zero_iff _ (germ_injective_of_isIntegral X z hz)
    exact (atPoint y hy).trans (atPoint _ hη).symm
  intro hx
  apply hs
  apply TopCat.Presheaf.section_ext (SheafOfModules.toSheaf _ |>.obj L) ⊤
  intro y hy
  change L.presheaf.Γgerm y s = L.presheaf.Γgerm y 0
  rw [map_zero]
  exact (on y).mpr ((on x).mp hx)

/-- On an integral finite-type curve, a nonzero section of a line bundle has finite lengths
and its nonzero multiplicities are supported on finitely many closed points. -/
public lemma curve_finite_zeros [IsIntegral C] (c : C ⟶ Spec (.of k))
    [LocallyOfFiniteType c] [QuasiCompact c] (dim : topologicalKrullDim C = 1)
    {L : C.Modules} (hL : IsLine L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    (∀ x, mult L s x < ⊤) ∧ (Function.support (mult L s)).Finite ∧
      Function.support (mult L s) ⊆ closedPoints C := by
  obtain ⟨e⟩ := Comparison.isLine_coords L hL
  refine ⟨fun x => ?_, curve_finite c dim ?_ ?_⟩
  · have := LocallyOfFiniteType.isLocallyNoetherian c
    have : Ring.KrullDimLE 1 (C.presheaf.stalk x) := by
      apply krullDimLE_of_coheight_le
      have h := Order.coheight_le_krullDim ((irreducibleSetEquivPoints (α := C)).symm x)
      replace h := h.trans_eq dim
      rw [Order.coheight_orderIso] at h
      exact_mod_cast h
    let g := L.presheaf.Γgerm x s
    unfold mult
    rw [(Submodule.Quotient.equiv _ (Ideal.span {e x g}) (e x) (by
      rw [Submodule.map_span, Set.image_singleton]; rfl)).length_eq]
    exact lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr
      (isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero
        (map_ne_zero_iff _ (e x).injective |>.mpr (germ_ne_zero hL s hs x)))))
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hx := (mult_eq_zero_iff s x).mp (not_ne_iff.mp hx)
    obtain ⟨U, hxU, a, t, heq, h⟩ := local_coordinate hL s x
    have gen (y : C) (hy : y ∈ U) :
        Generates L s y trivial ↔ IsUnit (C.presheaf.germ U y hy a) := by
      rw [generates_coordinate s y trivial (e y)]
      change IsUnit (e y (L.presheaf.Γgerm y s)) ↔ _
      rw [germ_global_eq_smul heq y hy, LinearEquiv.map_smul, smul_eq_mul, mul_comm]
      exact ((generates_coordinate t y hy (e y)).mp (h y hy)).mul_left_iff
    refine Filter.mem_of_superset ((C.basicOpen a).isOpen.mem_nhds
      ((C.mem_basicOpen a x hxU).mpr ((gen x hxU).mp hx))) fun y hy => ?_
    have hyU := C.basicOpen_le a hy
    exact not_not_intro ((mult_eq_zero_iff s y).mpr
      ((gen y hyU).mpr ((C.mem_basicOpen a y hyU).mp hy)))
  · intro he
    have z := he.ge (Set.mem_univ (genericPoint C))
    apply z
    exact (mult_eq_zero_iff s _).mpr ((generates_coordinate s _ trivial (e _)).mpr
      (isUnit_iff_ne_zero.mpr (map_ne_zero_iff _ (e _).injective |>.mpr (germ_ne_zero hL s hs _))))

/-- Each distinct point at which the section fails to generate contributes at least one to
its total vanishing multiplicity. -/
public lemma card_le_zeros (s : Γ(L, ⊤))
    (hlen : ∀ x, mult L s x < ⊤) (hfin : (Function.support (mult L s)).Finite)
    {ι : Type} [Fintype ι] (x : ι → X) (inj : Function.Injective x)
    (h : ∀ i, ¬ Generates L s (x i) trivial) : Fintype.card ι ≤ zeros L s := by
  classical
  have z (i) : mult L s (x i) ≠ 0 := (mult_eq_zero_iff s (x i)).not.mpr (h i)
  unfold zeros
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
  · rw [← Finset.card_univ, ← Finset.card_map (f := (⟨x, inj⟩ : ι ↪ X))]
    refine (Finset.card_le_card (t := hfin.toFinset) ?_).trans ?_
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hy
      exact (Set.Finite.mem_toFinset _).mpr (z i)
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun y hy =>
      ENat.toNat_pos ((Set.Finite.mem_toFinset _).mp hy) (hlen y).ne
  intro y hy
  exact (Set.Finite.mem_toFinset _).mpr (fun e => hy (congrArg ENat.toNat e))

variable (c : C ⟶ Spec (.of k))

/-- The points of the geometric curve lying over a field-valued point given by a monomorphism
include distinct points indexed by the field embeddings into the algebraic closure. -/
public lemma conjugate_points [LocallyOfFiniteType c]
    {K : Type} [Field K] [Algebra k K] (t : Spec (.of K) ⟶ C) [Mono t]
    (ht : t ≫ c = Spec.algebraMap k K) (x : Spec (.of K)) :
    ∃ p : (K →ₐ[k] AlgebraicClosure k) → ↥(pullback c (Spec.algebraMap k (AlgebraicClosure k))),
      Function.Injective p ∧
        ∀ σ, pullback.fst c (Spec.algebraMap k (AlgebraicClosure k)) (p σ) = t x := by
  let a := Spec.algebraMap k (AlgebraicClosure k)
  let b (σ : K →ₐ[k] AlgebraicClosure k) := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have eq (σ) : (b σ ≫ t) ≫ c = 𝟙 _ ≫ a := by
    rw [Category.assoc, ht, Category.id_comp]
    unfold b a Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) σ.comp_algebraMap
  let q (σ) := pullback.lift (b σ ≫ t) (𝟙 _) (eq σ)
  let z : Spec (.of (AlgebraicClosure k)) := IsLocalRing.closedPoint (AlgebraicClosure k)
  refine ⟨fun σ => q σ z, ?_, fun σ => ?_⟩
  · intro σ τ same
    have e := ext_of_apply_closedPoint_eq (pullback.snd c a) (pullback.lift_snd .. :
      q σ ≫ pullback.snd c a = 𝟙 _) (pullback.lift_snd .. : q τ ≫ pullback.snd c a = 𝟙 _) same
    have h : b σ ≫ t = b τ ≫ t := by
      rw [← pullback.lift_fst _ _ (eq σ), ← pullback.lift_fst _ _ (eq τ)]
      exact congrArg (· ≫ pullback.fst c a) e
    have he := Spec.map_injective ((cancel_mono t).mp h)
    exact AlgHom.ext fun y => congrArg (fun f : CommRingCat.of K ⟶ .of (AlgebraicClosure k) =>
      f.hom y) he
  change (q σ ≫ pullback.fst c a) z = t x
  rw [pullback.lift_fst, Scheme.Hom.comp_apply]
  exact congrArg t (Subsingleton.elim ..)

/-- A section on the geometric curve whose zero count is less than the degree of a separable
closed point generates at some point above it. -/
public lemma detect_zeros [LocallyOfFiniteType c]
    {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K]
    (t : Spec (.of K) ⟶ C) [Mono t] (ht : t ≫ c = Spec.algebraMap k K) (x : Spec (.of K))
    {L : (pullback c (Spec.algebraMap k (AlgebraicClosure k))).Modules} (s : Γ(L, ⊤))
    (hlen : ∀ y, mult L s y < ⊤) (hfin : (Function.support (mult L s)).Finite)
    (hd : zeros L s < Module.finrank k K) :
    ∃ y, pullback.fst c (Spec.algebraMap k (AlgebraicClosure k)) y = t x ∧
      Generates L s y trivial := by
  classical
  obtain ⟨p, inj, hp⟩ := conjugate_points c t ht x
  by_contra! h
  have le := card_le_zeros s hlen hfin p inj (fun σ => h (p σ) (hp σ))
  exact hd.not_ge ((AlgHom.card k K (AlgebraicClosure k)).symm.le.trans le)

/-- The degree of a line bundle after extension to the algebraic closure. -/
@[expose] public noncomputable def geomDegree (L : C.Modules) : ℤ :=
  degree ((Scheme.Modules.pullback (pullback.fst c (Spec.algebraMap k (AlgebraicClosure k)))).obj L)

end AbcDConjecture.Vojta.Geometry.Lang
