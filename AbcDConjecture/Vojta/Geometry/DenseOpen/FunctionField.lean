/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.Geo.Smooth.Affine
public import AbcDConjecture.Transcendence.Geo.Smooth.RingDefs
public import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.TransferCriterion
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.AlgebraicGeometry.FunctionField
import AbcDConjecture.Transcendence.Geo.Proj.AppLE
import AbcDConjecture.Transcendence.Geo.Smooth.RingBasic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-!
# Function fields of logarithmic charts

## Subalgebras of a function field with étale coordinates

Stalkwise SNC coordinates persist on a small affine neighborhood with a formally étale coordinate
map and the prescribed fraction field.
-/

@[expose] public section
noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry
open CategoryTheory Filter Topology

namespace AbcDConjecture.Vojta.Geometry.DenseOpen.ChartTransfer

open WittTransfer

section Affine

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (.of k)) {U : X.Opens}

private def scalar (U : X.Opens) (e : U ≤ π ⁻¹ᵁ ⊤) : k →+* Γ(X, U) :=
  (π.appLE ⊤ U e).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

private lemma scalar_toFn [Nonempty U] (e : U ≤ π ⁻¹ᵁ ⊤) (a : k) :
    X.germToFunctionField U (scalar π U e a) = spFn π a := by
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty U›
  rw [← X.algebraMap_germ_eq_germToFunctionField hx, ← toFn_spOs π x, spOs_eq]
  let i : U ⟶ ⊤ := homOfLE le_top
  have h : π.appTop ≫ X.presheaf.map i.op = π.appLE ⊤ U e := by
    rw [← Scheme.Hom.appLE_top π]
    exact π.appLE_map (show (⊤ : X.Opens) ≤ π ⁻¹ᵁ ⊤ from fun _ _ => trivial) i.op
  change algebraMap (X.presheaf.stalk x) X.functionField
    (X.presheaf.germ U x hx ((π.appLE ⊤ U e) ((Scheme.ΓSpecIso (.of k)).inv a))) =
    algebraMap (X.presheaf.stalk x) X.functionField
      (X.presheaf.germ ⊤ x trivial (π.appTop ((Scheme.ΓSpecIso (.of k)).inv a)))
  rw [← h, ConcreteCategory.comp_apply, X.presheaf.germ_res_apply]

/-- Transport a formal chart to the actual range subalgebra in the fraction field. -/
private lemma chart_image {A K I : Type} [CommRing A] [Field K] [Algebra k K] [Algebra A K]
    [IsFractionRing A K] (c : k →+* A) (hc : ∀ a, algebraMap A K (c a) = algebraMap k K a)
    (z : I → A) (hz : c.FormalChart z) :
    ∃ (R : Subalgebra k K) (hm : ∀ i, algebraMap A K (z i) ∈ R),
      R.toSubring = (algebraMap A K).range ∧
      IsFractionRing R K ∧
      (algebraMap k R).FormalChart
        (fun i => (⟨algebraMap A K (z i), hm i⟩ : R)) := by
  let R : Subalgebra k K := {
    (algebraMap A K).range with
    algebraMap_mem' := fun a => ⟨_, hc a⟩ }
  let e : A ≃+* R := RingEquiv.ofBijective (algebraMap A K).rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective A K (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  refine ⟨R, fun i => ⟨_, rfl⟩, rfl, ?_, ?_⟩
  · apply IsFractionRing.of_ringEquiv_left e.symm
    intro x
    exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
  · have h : e.toRingHom.comp c = algebraMap k R :=
      RingHom.ext fun a => Subtype.ext (hc a)
    rw [← h]
    exact hz.postcomp (g := e.toRingHom) (.of_bijective e.bijective)

private lemma range_eventually {x : X} (s : Set X.functionField) (hs : s.Finite)
    (hsx : s ⊆ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ (V : X.Opens) [Nonempty V],
      x ∈ V → V ≤ W → s ⊆ (X.germToFunctionField V).hom.range := by
  have := hs.fintype
  have h (a : s) : ∃ t : Scheme.Raw X, Scheme.RegAt X x t ∧
      algebraMap (X.presheaf.stalk x) X.functionField (t x) = a := by
    obtain ⟨f, hf⟩ := hsx a.2
    obtain ⟨t, ht, he⟩ := Scheme.exists_regAt X f
    exact ⟨t, ht, he.symm ▸ hf⟩
  choose t hreg he using h
  obtain ⟨W, hW, ho, hx⟩ := mem_nhds_iff.mp (eventually_all.mpr (fun a => (hreg a).eventually))
  refine ⟨⟨W, ho⟩, hx, fun V _ hxV hv a ha => ?_⟩
  have hv' : Scheme.RegOn X V (t ⟨a, ha⟩) := fun _ hy => hW (hv hy) _
  refine ⟨hv'.sectionOf, ?_⟩
  change X.germToFunctionField V hv'.sectionOf = a
  rw [← X.algebraMap_germ_eq_germToFunctionField hxV, hv'.germ_sectionOf, he]

/-- Spread a stalkwise chart into an étale coordinate algebra near x, containing
prescribed rational functions regular at x. -/
lemma chart_affine {x : X} {I : Type} [Finite I] {t : I → X.presheaf.stalk x}
    (ht : π.Chart x t) (z : I → X.functionField)
    (hz : ∀ i, algebraMap (X.presheaf.stalk x) X.functionField (t i) = z i)
    (s : Set X.functionField) (hs : s.Finite)
    (hsx : s ⊆ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    letI := (spFn π).toAlgebra
    ∃ (R : Subalgebra k X.functionField) (hm : ∀ i, z i ∈ R),
      s ⊆ R ∧ IsFractionRing R X.functionField ∧
      (algebraMap k R).FormalChart (fun i => (⟨z i, hm i⟩ : R)) ∧
      ∀ᶠ y in 𝓝 x, R.toSubring ≤ (algebraMap (X.presheaf.stalk y) X.functionField).range := by
  let := (spFn π).toAlgebra
  obtain ⟨W, hx, hW⟩ := range_eventually s hs hsx
  obtain ⟨V, hxV, e, u, hV, ha, he, -, hc⟩ := ht.exists_affine (isAffineOpen_top _) trivial hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have ez : z = fun i => X.germToFunctionField V (u i) :=
    funext fun i => by rw [← X.algebraMap_germ_eq_germToFunctionField hxV, he, hz]
  subst z
  have : IsFractionRing Γ(X, V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V ha
  have hu : (scalar π V e).FormalChart u :=
    hc.precomp (.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv))
  obtain ⟨R, hm, eR, hf, hc⟩ := chart_image (K := X.functionField) _ (scalar_toFn π e) u hu
  refine ⟨R, hm, ?_, hf, hc, ?_⟩
  · change s ⊆ R.toSubring
    rw [eR]
    exact hW V hxV hV
  · rw [eR]
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy
    rintro _ ⟨a, rfl⟩
    exact ⟨_, X.algebraMap_germ_eq_germToFunctionField hy a⟩

end Affine

/-! ## Generic partial evaluation maps

Given any map `Y → X`, not necessarily dominant, there is a partial
evaluation map on function fields, defined on the local ring at
the image of the generic point.
-/

section Eval

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

local notation "η" => genericPoint Y

/-- The stalk map at the generic point of the source. -/
def evalOs (f : Y ⟶ X) : X.presheaf.stalk (f η) →+* Y.functionField := (f.stalkMap η).hom

/-- Agreement of a partial specialization with the stalk map on its domain. -/
def IsEval (f : Y ⟶ X) (g : X.functionField → Y.functionField) : Prop :=
  ∀ a, g (algebraMap (X.presheaf.stalk (f η)) X.functionField a) = evalOs f a

variable {f : Y ⟶ X} {g : X.functionField → Y.functionField}

lemma IsEval.one (h : IsEval f g) : g 1 = 1 := by simpa using h 1

lemma IsEval.mul (h : IsEval f g) {a b : X.functionField}
    (ha : a ∈ (algebraMap (X.presheaf.stalk (f η)) X.functionField).range)
    (hb : b ∈ (algebraMap (X.presheaf.stalk (f η)) X.functionField).range) :
    g (a * b) = g a * g b := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [← map_mul, h, h, h, map_mul]

lemma IsEval.pow (h : IsEval f g) {a : X.functionField}
    (ha : a ∈ (algebraMap (X.presheaf.stalk (f η)) X.functionField).range)
    (n : ℕ) : g (a ^ n) = g a ^ n := by
  obtain ⟨a, rfl⟩ := ha
  rw [← map_pow, h, h, map_pow]

lemma IsEval.ne_zero (h : IsEval f g) {a : X.functionField}
    (ha : a ∈ (algebraMap (X.presheaf.stalk (f η)) X.functionField).range)
    (hb : a⁻¹ ∈ (algebraMap (X.presheaf.stalk (f η)) X.functionField).range) (hne : a ≠ 0) :
    g a ≠ 0 :=
  left_ne_zero_of_mul (by rw [← h.mul ha hb, mul_inv_cancel₀ hne, h.one]; exact one_ne_zero)

omit [IsIntegral X] in
lemma at_image_generic (f : Y ⟶ X) (y : Y) {P : X → Prop}
    (h : ∀ᶠ x in 𝓝 (f y), P x) : P (f η) :=
  (h.filter_mono (((genericPoint_spec Y).specializes (show y ∈ Set.univ from trivial)).map
    f.continuous)).self_of_nhds

lemma IsEval.raw (h : IsEval f g) (y : Y) {s : Scheme.Raw X} (hs : Scheme.RegAt X (f y) s) :
    g (s (genericPoint X)) = f.rawMap s η := by
  obtain ⟨U, hu, t, ht⟩ := at_image_generic f y hs.eventually
  have : Nonempty U := ⟨⟨f η, hu⟩⟩
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).specializes (Set.mem_univ (f η))).mem_open U.isOpen hu
  have he : algebraMap (X.presheaf.stalk (f η)) X.functionField (s (f η)) = s (genericPoint X) :=
    calc
      _ = X.germToFunctionField U t := by
        rw [ht (f η) hu, X.algebraMap_germ_eq_germToFunctionField hu]
      _ = _ := (ht (genericPoint X) hη).symm
  rw [← he]
  exact h _

private lemma eval_extend {F G S : Type} [Field F] [Field G] [CommRing S]
    [Algebra k F] [Algebra k G] (c : k →+* S) (i : S →+* F) (j : S →+* G)
    (hi : Function.Injective i) (fi : ∀ a, i (c a) = algebraMap k F a)
    (gj : ∀ a, j (c a) = algebraMap k G a) :
    ∃ v : Eval k F G, v.R.toSubring = i.range ∧ ∀ a, v.g (i a) = j a := by
  classical
  let := c.toAlgebra
  let t : S →ₐ[k] F := ⟨i, fi⟩
  let e := AlgEquiv.ofInjective t hi
  let p := (⟨j, gj⟩ : S →ₐ[k] G).comp e.symm.toAlgHom
  let g (a : F) := if h : a ∈ t.range then p ⟨a, h⟩ else 0
  have hg (x : t.range) : g x = p x := dite_eq_left x.2
  exact ⟨⟨t.range, p, g, hg⟩, rfl, fun a => (hg (e a)).trans
    (congrArg j (e.symm_apply_apply a))⟩

lemma exists_eval (π : X ⟶ Spec (.of k)) (f : Y ⟶ X) :
    letI := (spFn π).toAlgebra
    letI := (spFn (f ≫ π)).toAlgebra
    ∃ v : Eval k X.functionField Y.functionField,
      v.R.toSubring = (algebraMap (X.presheaf.stalk (f η)) X.functionField).range ∧
      IsEval f v.g := by
  let := (spFn π).toAlgebra
  let := (spFn (f ≫ π)).toAlgebra
  refine eval_extend (spOs π (f η)) _ (evalOs f)
    (IsFractionRing.injective (X.presheaf.stalk (f η)) X.functionField) (toFn_spOs π _) ?_
  intro a
  have h := congrArg Spec.preimage (Scheme.SpecMap_stalkMap_fromSpecStalk_assoc f (x := η) π)
  rw [Spec.preimage_comp, Spec.preimage_map] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

end Eval

/-! ## Field-level transfer lemmas -/

section Field

variable {k F G I A J : Type} [Field k] [Field F] [Field G]
    [Algebra k F] [Algebra k G] [Fintype I] [DecidableEq I]

open MvPolynomial

/-- In dimension zero, simple scalar tensors suffice. -/
lemma transfer_empty [IsEmpty I] (Z : TargetData k F I A) : Transfer Z := by
  classical
  refine ⟨∅, fun L _ => ⟨∅, 1, ?_⟩⟩
  intro G J B _ _ _ _ _ _ v _ _ b c m
  refine ⟨{1}, fun T => ⟨T, le_rfl, Unit, inferInstance, 1, one_ne_zero, by simp, fun i d => ?_⟩⟩
  rw [map_one, coeff_one, TargetData.jac, Matrix.det_isEmpty]
  have h : v.g 1 = 1 := (v.agree 1).trans (map_one _)
  rw [h, one_pow, one_mul]
  split_ifs
  · exact Submodule.smul_mem _ (⟨_, pow_mem (m i).r_mem T⟩ : (c i).R)
      (Submodule.subset_span (by simp))
  · rw [mul_zero]
    exact zero_mem _

private lemma clears_span (R : Subalgebra k G) (S : Subring G) (h : R.toSubring ≤ S)
    (s : Set G) (u : G) (hu : ∀ a ∈ s, u * a ∈ S)
    {a : G} (ha : a ∈ Submodule.span R s) : u * a ∈ S := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact hu _ ha
  | zero => rw [mul_zero]; exact S.zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
  | smul r a _ ha =>
    change u * ((r : G) * a) ∈ S
    rw [mul_left_comm]
    exact S.mul_mem (h r.2) ha

/-- The change-of-frame coefficient `h` of the big bundle gives a multiple `h ^ T * t` clearing the
fixed loss module `ht`; `q` is the chart budget from `Supply`. -/
lemma coeff_budget (R : Subalgebra k G) (S : Subring G) (hR : R.toSubring ≤ S)
    (s : Set G) (T : ℕ) (h p t q : G)
    (hh : h ≠ 0) (hq : q ≠ 0) (hp : (h ^ 2)⁻¹ * (p / q) ∈ S)
    (ht : ∀ a ∈ s, h ^ T * (t * a) ∈ S)
    (f : MvPolynomial J G →ₐ[G] MvPolynomial J G)
    (P : MvPolynomial J G) (d : J →₀ ℕ)
    (hc : q ^ T * (f P).coeff d ∈ Submodule.span R s) :
    (f ((t * p ^ T) • P)).coeff d / h ^ T ∈ S := by
  have ht' : ∀ a ∈ s, (h ^ T * t) * a ∈ S := by simpa only [mul_assoc] using ht
  rw [map_smul, coeff_smul, smul_eq_mul]
  have e : t * p ^ T * (f P).coeff d / h ^ T =
      ((h ^ 2)⁻¹ * (p / q)) ^ T * (h ^ T * t * (q ^ T * (f P).coeff d)) := by
    rw [mul_pow, div_pow, inv_pow, sq, mul_pow]
    field_simp
  rw [e]
  exact S.mul_mem (S.pow_mem hp _) (clears_span R S hR s _ ht' hc)

end Field

end AbcDConjecture.Vojta.Geometry.DenseOpen.ChartTransfer
