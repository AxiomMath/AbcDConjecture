/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Determinant
public import AbcDConjecture.Geometry.LogDet.SchemeData
import AbcDConjecture.Extended.Five.FramedTwist
import AbcDConjecture.Extended.Five.IntegralMinor
import AbcDConjecture.Extended.Five.JetGauge
import AbcDConjecture.Extended.Five.JetGrowth
import AbcDConjecture.Extended.Five.TensorQuotient
import AbcDConjecture.Geometry.LogDet.FieldCoordinates
import AbcDConjecture.Geometry.LogDet.LogAdjugate
import AbcDConjecture.Geometry.LogDet.RatioBasis
import AbcDConjecture.Geometry.LogDet.SectionFrames
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

/-! # The cubic log-canonical twist on an actual surface in Theorem 7.1 -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AbcDConjecture.Extended

open LogDet
open scoped LogDet BigOperators

section Jet

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private def surfaceJet {J : Type*} (D : Fin 2 → Derivation k F F) (i j : Fin 2) (x : J → F) :
    Matrix (Fin 4) J F :=
  Matrix.of ![x, (fun a ↦ D 0 (x a)), (fun a ↦ D 1 (x a)), (fun a ↦ D i (D j (x a)))]

private theorem surfaceJet_submatrix {J H : Type*} (D : Fin 2 → Derivation k F F) (i j : Fin 2)
    (x : J → F) (g : H → J) : (surfaceJet D i j x).submatrix id g = surfaceJet D i j (x ∘ g) := by
  ext a b
  fin_cases a <;> rfl

private theorem surfaceJet_sum (D : Fin 2 → Derivation k F F) (i j : Fin 2) (x : Fin 5 → F)
    (hx : ∑ l, x l = 0) (a : Fin 4) : ∑ l, surfaceJet D i j x a l = 0 := by
  fin_cases a <;> simp [surfaceJet, ← map_sum, hx]

private theorem surfaceJet_det_ne_zero (D : Fin 2 → Derivation k F F) (i j : Fin 2)
    (x : Fin 5 → F) (hx : ∑ l, x l = 0)
    (hli : LinearIndependent F (Fin.cons (fun a ↦ D i (D j (x a)))
      (Fin.cons x (fun l a ↦ D l (x a))))) :
    (surfaceJet D i j (x ∘ (0 : Fin 5).succAbove)).det ≠ 0 := by
  let M := surfaceJet D i j x
  have hM : LinearIndependent F M.row := by
    convert hli.comp (finRotate 4) (finRotate 4).injective using 1
    funext a
    fin_cases a <;> rfl
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_row
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v : Fin 5 → F := ∑ a, c a • M.row a
  have hrest (l : Fin 4) : v l.succ = 0 := by
    have e := congrFun hc l
    rw [← surfaceJet_submatrix] at e
    simpa only [v, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.row,
      Matrix.submatrix_apply, id_eq, Fin.succAbove_zero] using e
  have hsum : ∑ l, v l = 0 := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, M, surfaceJet_sum D i j x hx, mul_zero, Finset.sum_const_zero]
  have h0 : v 0 = 0 := by
    simpa only [Fin.sum_univ_succ, hrest, Finset.sum_const_zero, add_zero] using hsum
  exact Fintype.linearIndependent_iff.mp hM c (funext (Fin.cases h0 hrest))

private theorem surfaceJet_normalized (D : Fin 2 → Derivation k F F) (i j : Fin 2)
    (y : Fin 4 → F) (hy : ∀ a, y a ≠ 0) (h : F) :
    let E := fun l ↦ h • D l
    let v := fun a ↦ D 0 (y a) / y a
    let w := fun a ↦ D 1 (y a) / y a
    let z := fun a ↦ E i (E j (y a)) / y a
    (surfaceJet E i j y).det = h ^ 2 * (∏ a, y a) * (Matrix.of ![1, v, w, z]).det := by
  intro E v w z
  let M : Matrix (Fin 4) (Fin 4) F := Matrix.of ![1, v, w, z]
  let r : Fin 4 → F := ![1, h, h, 1]
  have he : surfaceJet E i j y = Matrix.of (fun a b ↦ r a * (y b * M a b)) := by
    ext a b
    fin_cases a <;> simp [surfaceJet, E, M, r, v, w, z, Derivation.smul_apply, smul_eq_mul,
      hy, mul_comm (y b)]
  rw [he]
  change (Matrix.of (fun a b ↦ r a * (Matrix.of (fun a b ↦ y b * M a b)) a b)).det = _
  rw [Matrix.det_mul_column, Matrix.det_mul_row, Fin.prod_univ_four]
  simp [r, M, pow_two, mul_assoc]

/-- After deleting the unit column, the alternating pair of first derivative rows needs only
one factor of `h`. The fully rescaled determinant would put one factor on each row. -/
private theorem cubic_coefficient_mem (D : Fin 2 → Derivation k F F) (i j : Fin 2)
    (x : Fin 5 → F) (hx : ∀ a, x a ≠ 0) (hs : ∑ a, x a = 0)
    (R : Subring F) (h β : F) (hh : h ≠ 0) (hβ : β ≠ 0) (om : Fin 5)
    (hu : (β * x om)⁻¹ ∈ R)
    (hz : ∀ a, (h • D i) ((h • D j) (β * x a)) / (β * x a) ∈ R)
    (hp : ∀ a b, h * (D 0 (β * x a) / (β * x a) * (D 1 (β * x b) / (β * x b)) -
      D 0 (β * x b) / (β * x b) * (D 1 (β * x a) / (β * x a))) ∈ R) :
    (surfaceJet D i j (x ∘ (0 : Fin 5).succAbove)).det / (∏ a, x a) * h ^ 3 / β ∈ R := by
  let y : Fin 5 → F := fun a ↦ β * x a
  let E := fun l ↦ h • D l
  let v : Fin 4 → F := fun a ↦ D 0 (y (om.succAbove a)) / y (om.succAbove a)
  let w : Fin 4 → F := fun a ↦ D 1 (y (om.succAbove a)) / y (om.succAbove a)
  let z : Fin 4 → F := fun a ↦ E i (E j (y (om.succAbove a))) / y (om.succAbove a)
  let c : F := (-1) ^ om.val
  let W := (surfaceJet D i j (x ∘ (0 : Fin 5).succAbove)).det
  let δ := (Matrix.of ![(1 : Fin 4 → F), v, w, z]).det
  have hcc : c * c = 1 := by dsimp only [c]; rw [← mul_pow]; simp
  have hc : c ∈ R := R.pow_mem (R.neg_mem R.one_mem) _
  have hcoe : (surfaceJet D i j (x ∘ om.succAbove)).det = c * W := by
    have he := Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det'
      (surfaceJet D i j x) (surfaceJet_sum D i j x hs) om 0
    simpa only [surfaceJet_submatrix, Fin.val_zero, Nat.cast_zero, sub_zero, Units.smul_def,
      zsmul_eq_mul, Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one, c, W]
      using he
  have hdet : (surfaceJet E i j (y ∘ om.succAbove)).det = β ^ 4 * h ^ 4 * (c * W) := by
    rw [← hcoe]
    exact second_jet_det_rescale D i j (x ∘ om.succAbove) h β
  have hn := surfaceJet_normalized D i j (y ∘ om.succAbove)
    (fun a ↦ mul_ne_zero hβ (hx (om.succAbove a))) h
  change (surfaceJet E i j (y ∘ om.succAbove)).det =
    h ^ 2 * (∏ a : Fin 4, y (om.succAbove a)) * δ at hn
  have hprod : y om * ∏ a : Fin 4, y (om.succAbove a) = β ^ 5 * ∏ a, x a := by
    rw [← Fin.prod_univ_succAbove y om]
    simp [y, Finset.prod_mul_distrib]
  have hm : h * δ ∈ R :=
    det_mem_of_scaled_two_minors R 1 v w z h (fun _ ↦ R.one_mem)
      (fun a ↦ hz (om.succAbove a)) (fun a b ↦ hp (om.succAbove a) (om.succAbove b))
  have hfactor : c * (y om)⁻¹ * (h * δ) = W / (∏ a, x a) * h ^ 3 / β := by
    have h_eq : h ^ 2 * (∏ a : Fin 4, y (om.succAbove a)) * δ = β ^ 4 * h ^ 4 * (c * W) :=
      hn.symm.trans hdet
    have hp₁ : (∏ a : Fin 4, y (om.succAbove a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ mul_ne_zero hβ (hx (om.succAbove a))
    have hp₂ : (∏ a, x a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ hx a
    have hy : y om ≠ 0 := mul_ne_zero hβ (hx om)
    have e := (eq_div_iff (mul_ne_zero (pow_ne_zero _ hh) hp₁)).2
      ((mul_comm _ _).trans h_eq)
    rw [e]
    calc
      _ = (c * c) * W * (β ^ 4 * h ^ 3) / (y om * ∏ a : Fin 4, y (om.succAbove a)) := by
        field_simp
      _ = _ := by rw [hcc, hprod]; field_simp
  rw [← hfactor]
  exact R.mul_mem (R.mul_mem hc hu) hm

end Jet

private theorem pair_volume {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (b : Module.Basis (Fin 2) F M)
    (vol : M [⋀^Fin 2]→ₗ[F] N) (u v : M) :
    vol ![u, v] = (b.coord 0 u * b.coord 1 v - b.coord 0 v * b.coord 1 u) • vol b := by
  have h : vol = ((LinearMap.id : F →ₗ[F] F).smulRight (vol b)).compAlternatingMap b.det := by
    apply b.ext_alternating
    intro f hf
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    change vol (b ∘ σ) = b.det (b ∘ σ) • vol b
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Module.Basis.det_self]
    simp [Units.smul_def, ← Int.cast_smul_eq_zsmul F]
  calc
    vol ![u, v] = b.det ![u, v] • vol b := DFunLike.congr_fun h ![u, v]
    _ = _ := by rw [Module.Basis.det_apply, Matrix.det_fin_two]; rfl

/-- In the proof of Theorem 7.1, five sections of a line bundle on a smooth projective SNC
surface give a nonzero section of the third log-canonical tensor power divided by that line bundle.
-/
public theorem five_surface_section
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {V : Scheme.{0}} [IsIntegral V]
    (π : V ⟶ Spec (.of k)) [Smooth π] (hp : Vojta.Projective π) (hd : topologicalKrullDim V = 2)
    (Δ : V.IdealSheafData) (hΔ : Vojta.HasSimpleNormalCrossings Δ)
    (L : V.Modules) (hL : Vojta.IsLine L) (s : Fin 5 → Γ(L, ⊤)) (hne : ∀ i, s i ≠ 0)
    (hs : ∑ i, s i = 0) (hbase : ∀ p : V, ∃ i, Vojta.Generates L (s i) p trivial)
    (hboundary : ∀ (i : Fin 5) (p : V), p ∉ Δ.support → Vojta.Generates L (s i) p trivial)
    (hfield : letI := LogDet.fieldScalars π
      ∃ r : Fin 5 → V.functionField, (∀ i, LogDet.genericValue L (s i) =
        r i • LogDet.genericValue L (s 0)) ∧
        Algebra.trdeg k (IntermediateField.adjoin k (Set.range r)) = 2)
    (hsub : NoVanishingSubsum Finset.univ s) :
    ∃ Li : V.Modules, Vojta.IsLine Li ∧
      Nonempty (Vojta.tensor L Li ≅ SheafOfModules.unit V.ringCatSheaf) ∧
      ∃ t : Γ(Vojta.tensor (Vojta.tensorPow (Vojta.logCanonicalBundle π Δ) 3) Li, ⊤), t ≠ 0 := by
  classical
  let _ := fieldScalars π
  let _ := sectionScalars π L
  let A := Vojta.logCanonicalBundle π Δ
  let F := V.functionField
  obtain ⟨r, hr, htr⟩ := hfield
  obtain ⟨_, hqu, hrank, hgen, I, hI⟩ :=
    ratio_basis π (by decide : 1 ≤ 2) hd L hL s hne hs r hr htr
  obtain ⟨_, hdimr⟩ := hrank _ r (hgen 0) hr
  have hrne (i : Fin 5) : r i ≠ 0 := by
    intro e
    exact hgen i (by simpa only [e, zero_smul] using hr i)
  obtain ⟨b, hb, hconst⟩ := field_coordinates (r ∘ I) hI (fun i ↦ hrne (I i))
  let D (j : Fin 2) := (b.coord j).compDer (KaehlerDifferential.D k F)
  have : AlgebraicGeometry.IsProjective π := ⟨hp⟩
  have : IsProper π := AlgebraicGeometry.IsProjective.isProper π
  let m (p : V) := algebraMap (V.presheaf.stalk p) F
  let f (p : V) (e : frameCoord L p) (i : Fin 5) := e (L.presheaf.germ ⊤ p trivial (s i))
  have hframe (p : V) (e : frameCoord L p) (i : Fin 5) :
      genericValue L (s i) = m p (f p e i) • genericOfStalk L p (e.symm 1) := by
    have eq := generic_frame_smul p e (L.presheaf.germ ⊤ p trivial (s i))
    rwa [genericOfStalk_global_germ] at eq
  have hfn (p : V) (e : frameCoord L p) (i : Fin 5) : f p e i ≠ 0 := by
    intro he
    exact hgen i (by simpa only [he, map_zero, zero_smul] using hframe p e i)
  have hunitOff (p : V) (e : frameCoord L p) (i : Fin 5) : unitOff Δ p (f p e i) :=
    unitOff_frameCoord hL (hboundary i) p e
  have hratio (p : V) (e : frameCoord L p) (i : Fin 5) :
      m p (f p e i) = r i * m p (f p e 0) := by
    apply smul_left_injective F (generic_frame_ne_zero hL p e)
    change m p (f p e i) • _ = (r i * m p (f p e 0)) • _
    rw [← hframe, mul_smul, ← hframe, hr]
  have hmn (p : V) (e : frameCoord L p) (i : Fin 5) : m p (f p e i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (V.presheaf.stalk p) F)).2 (hfn p e i)
  have ratios (j : Fin 2) (p : V) : ∃ z w : V.presheaf.stalk p,
      unitOff Δ p z ∧ unitOff Δ p w ∧ z ≠ 0 ∧ w ≠ 0 ∧
      (r ∘ I) j = m p z / m p w := by
    obtain ⟨e⟩ := exists_frameCoord hL p
    exact ⟨f p e (I j), f p e 0, hunitOff p e (I j), hunitOff p e 0, hfn p e (I j), hfn p e 0,
      (eq_div_iff (hmn p e 0)).mpr (hratio p e (I j)).symm⟩
  obtain ⟨hA, vol, θ, hvol, hθ, hloc⟩ :=
    log_adjugate π Δ hΔ (r ∘ I) b hI (fun j ↦ hrne (I j)) hb ratios
  by_cases hq : Module.finrank k (Submodule.span k (Set.range s)) ≤ 3
  · obtain ⟨_, _, T, _, hT, Li, hLi, hLLi, t, ht⟩ :=
      logarithmic_determinant π hp 2 (by decide) hd Δ hΔ L hL 4 (by decide) s hne hs hbase
        hboundary ⟨r, hr, htr⟩ hsub
    have hT3 : T ≤ 3 := hT.trans (Nat.choose_le_choose 2 hq)
    obtain ⟨A', hA'⟩ := Vojta.Comparison.isLine_iff_exists_representation.mp hA
    obtain ⟨L', hL'⟩ := Vojta.Comparison.isLine_iff_exists_representation.mp hL
    have hθ' : θ ≠ 0 := by
      intro hz
      exact hθ (by simp [hz, genericValue])
    exact (framed_eff_and_pad hA' hL' hLi hLLi T t ht).2 θ hθ' 3 hT3
  have hrank4 : 4 ≤ Module.finrank k (Submodule.span k (Set.range r)) := by omega
  have hsum : ∑ l, r l = 0 := by
    apply smul_left_injective F (hgen 0)
    change (∑ l, r l) • genericValue L (s 0) = (0 : F) • genericValue L (s 0)
    rw [Finset.sum_smul, zero_smul]
    simpa only [← hr, ← map_sum, map_zero] using
      congrArg (fun z : Γ(L, ⊤) ↦ genericValue L z) hs
  have hr0 : r 0 = 1 := smul_left_injective F (hgen 0) ((hr 0).symm.trans (one_smul _ _).symm)
  have hcoord (l j : Fin 2) : D l (r (I j)) = if l = j then r (I j) else 0 := by
    have he := congrArg (b.coord l) (hb j)
    change b.coord l (b j) = _ at he
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at he
    simp only [map_smul, smul_eq_mul, Function.comp_apply] at he
    change _ = (r (I j))⁻¹ * D l (r (I j)) at he
    by_cases hj : l = j
    · subst l
      simp only [ite_true] at he ⊢
      simpa only [mul_inv_cancel_left₀ (hrne (I j)), mul_one] using
        (congrArg (fun t ↦ r (I j) * t) he).symm
    · simp only [hj, Ne.symm hj, ite_false] at he ⊢
      exact (mul_eq_zero.mp he.symm).resolve_left (inv_ne_zero (hrne (I j)))
  obtain ⟨i, j, hind⟩ := second_jet_independent D hconst r 0 hr0 I
    (fun l ↦ hrne (I l)) hcoord hrank4
  let Q := (surfaceJet D i j (r ∘ (0 : Fin 5).succAbove)).det / (∏ a, r a)
  have hQ : Q ≠ 0 := div_ne_zero (surfaceJet_det_ne_zero D i j r hsum hind)
    (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hrne a)
  apply tensor_quotient_of_stalk A L hA hL (genericValue A θ) (genericValue L (s 0))
    hθ (hgen 0) Q hQ 3
  intro p a e α β hα hβ
  have hαn : α ≠ 0 := fun h ↦ hθ (hα.trans (by rw [h, zero_smul]))
  have hβn : β ≠ 0 := fun h ↦ hgen 0 (hβ.trans (by rw [h, zero_smul]))
  have hαeq : m p (a (A.presheaf.germ ⊤ p trivial θ)) = α := by
    have eq := generic_frame_smul p a (A.presheaf.germ ⊤ p trivial θ)
    rw [genericOfStalk_global_germ] at eq
    exact smul_left_injective F (generic_frame_ne_zero hA p a) (eq.symm.trans hα)
  have hβeq : m p (f p e 0) = β :=
    smul_left_injective F (generic_frame_ne_zero hL p e) ((hframe p e 0).symm.trans hβ)
  have hy (l : Fin 5) : m p (f p e l) = β * r l := by
    rw [hratio, hβeq, mul_comm]
  obtain ⟨om, hom⟩ := hbase p
  have hunit : IsUnit (f p e om) := by
    change Submodule.span _ {L.presheaf.germ ⊤ p trivial (s om)} = ⊤ at hom
    rw [← Submodule.map_eq_top_iff (e := e), Submodule.map_span, Set.image_singleton] at hom
    exact Ideal.span_singleton_eq_top.mp hom
  have hu : (β * r om)⁻¹ ∈ (m p).range := by
    obtain ⟨u, hu⟩ := hunit
    refine ⟨↑(u⁻¹ : (V.presheaf.stalk p)ˣ), ?_⟩
    rw [← hy, ← hu]
    exact map_units_inv (m p) u
  obtain ⟨hpair, _, hstable⟩ := hloc p a
  have hstep (l : Fin 2) (t : Fin 5) (z : V.presheaf.stalk p) (hz : z ∈ Ideal.span {f p e t}) :
      ∃ w ∈ Ideal.span {f p e t}, m p w = (α • D l) (m p z) := by
    obtain ⟨w, hw, he⟩ := (hstable l).2 (f p e t) z (hunitOff p e t) hz
    change m p w = m p (a (A.presheaf.germ ⊤ p trivial θ)) * D l (m p z) at he
    exact ⟨w, hw, hαeq ▸ he⟩
  have hz (l : Fin 5) : (α • D i) ((α • D j) (β * r l)) / (β * r l) ∈ (m p).range := by
    have hf : f p e l ∈ Ideal.span {f p e l} := Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨u, hu, heu⟩ := hstep j l (f p e l) hf
    obtain ⟨v, hv, hev⟩ := hstep i l u hu
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    refine ⟨w, ?_⟩
    rw [← hy, ← heu, ← hev, map_mul, mul_div_cancel_right₀ _ (hmn p e l)]
  -- Evaluate the logarithmic volume on the two column differentials in the chosen stalk frame.
  have hvw (l t : Fin 5) : α * (D 0 (β * r l) / (β * r l) * (D 1 (β * r t) / (β * r t)) -
      D 0 (β * r t) / (β * r t) * (D 1 (β * r l) / (β * r l))) ∈ (m p).range := by
    let z : Fin 2 → V.presheaf.stalk p := ![f p e l, f p e t]
    let ω (u : V.presheaf.stalk p) := (m p u)⁻¹ • KaehlerDifferential.D k F (m p u)
    obtain ⟨v, hv⟩ := hpair z (by
      intro a
      fin_cases a
      · exact ⟨hunitOff p e l, hfn p e l⟩
      · exact ⟨hunitOff p e t, hfn p e t⟩)
    have hw : ω ∘ z = ![ω (f p e l), ω (f p e t)] := by
      funext a
      fin_cases a <;> rfl
    change vol (ω ∘ z) = _ at hv
    rw [hw, pair_volume b, ← hvol, hα, smul_smul] at hv
    have hv' := smul_left_injective F (generic_frame_ne_zero hA p a) hv.symm
    refine ⟨v, ?_⟩
    have hD (a : Fin 2) (x : F) : D a x = b.coord a (KaehlerDifferential.D k F x) := rfl
    simpa only [ω, hD, map_smul, smul_eq_mul, div_eq_inv_mul, hy, mul_comm α] using hv'
  exact cubic_coefficient_mem D i j r hrne hsum (m p).range α β hαn hβn om hu hz hvw

end AbcDConjecture.Extended
