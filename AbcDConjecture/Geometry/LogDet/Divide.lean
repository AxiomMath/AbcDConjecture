/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
public import AbcDConjecture.Geometry.LogDet.Rows
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import AbcDConjecture.Geometry.LogDet.GenericSection
import AbcDConjecture.Geometry.LogDet.PresentedFrame
import AbcDConjecture.Geometry.LogDet.Relative
import AbcDConjecture.Geometry.LogDet.SectionFrames
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Ring.Pi
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Topology.Sheaves.Stalks

/-! # Stalkwise division of the common determinant and gluing -/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators

namespace AbcDConjecture.LogDet

section Division

variable {k K R H : Type*} [Field k] [Field K] [CommRing R] [Algebra k K]

private theorem foldr_preserves_principal (D : H → Derivation k K K) (m : R →+* K)
    (f : R) (hD : ∀ j z, z ∈ Ideal.span {f} → ∃ v ∈ Ideal.span {f}, m v = D j (m z))
    (w : List H) : ∃ v ∈ Ideal.span {f}, m v = w.foldr (fun j y ↦ D j y) (m f) := by
  induction w with
  | nil => exact ⟨f, Ideal.subset_span (Set.mem_singleton _), rfl⟩
  | cons j w ih =>
    obtain ⟨v, hv, he⟩ := ih
    simpa only [List.foldr_cons, he] using hD j v hv

/-- Lift the divided minor by factoring each retained column in the stalk. The omitted
coordinate is a unit, so its reciprocal also lies in the stalk. -/
private theorem minor_quotient_regular (D : H → Derivation k K K) (m : R →+* K)
    (κ : k →+* R) (hκ : ∀ a, m (κ a) = algebraMap k K a) {n : ℕ}
    (f : Fin (n + 1) → R) (x : Fin (n + 1) → K) (hx : ∀ j, x j = m (f j))
    (hx0 : ∀ j, x j ≠ 0) (i : Fin (n + 1)) (hi : IsUnit (f i))
    (hD : ∀ j l z, z ∈ Ideal.span {f l} → ∃ v ∈ Ideal.span {f l}, m v = D j (m z))
    (c : Fin n → Fin (n + 1) → k) (w : Fin n → List H) :
    minor D x c w i / (∏ j, x j) ∈ Set.range m := by
  classical
  have hentry (a j : Fin n) : ∃ v : R,
      row D x (c a) (w a) (i.succAbove j) = x (i.succAbove j) * m v := by
    let l := i.succAbove j
    obtain ⟨u, hu, he⟩ := foldr_preserves_principal D m (f l) (fun q z ↦ hD q l z) (w a)
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hu
    refine ⟨κ (c a l) * v, ?_⟩
    change c a l • (w a).foldr (fun q y ↦ D q y) (x l) = x l * m (κ (c a l) * v)
    rw [hx l, ← he]
    simp only [Algebra.smul_def, map_mul, hκ]
    ring
  choose v hv using hentry
  let B : Matrix (Fin n) (Fin n) R := Matrix.of v
  let C : Matrix (Fin n) (Fin n) K := m.mapMatrix B
  have hC : (Matrix.of fun a j ↦ row D x (c a) (w a) (i.succAbove j)) =
      Matrix.of (fun a j ↦ x (i.succAbove j) * C a j) := by
    ext a j
    exact hv a j
  obtain ⟨u, hu⟩ := hi
  refine ⟨(↑u⁻¹ : R) * ((-1) ^ i.val * B.det), ?_⟩
  symm
  apply (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hx0 j))).mpr
  rw [minor, hC, Matrix.det_mul_row, Fin.prod_univ_succAbove _ i]
  simp only [map_mul, map_pow, map_neg, map_one, RingHom.map_det, hx i, ← hu]
  have hinv : m (↑u⁻¹ : R) * m (↑u : R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  calc
    (-1 : K) ^ i.val * ((∏ j : Fin n, x (i.succAbove j)) * C.det) =
        (m (↑u⁻¹ : R) * m (↑u : R)) *
          ((-1 : K) ^ i.val * ((∏ j : Fin n, x (i.succAbove j)) * C.det)) := by rw [hinv, one_mul]
    _ = _ := by
      dsimp only [C]
      ring

private theorem minor_quotient_rescale (D : H → Derivation k K K) {n : ℕ}
    (x : Fin (n + 1) → K) (hx : ∀ i, x i ≠ 0)
    (c : Fin n → Fin (n + 1) → k) (w : Fin n → List H)
    (b h : K) (hb : b ≠ 0) (i : Fin (n + 1))
    (hm : minor (fun j ↦ h • D j) (b • x) c w i =
      b ^ n * h ^ (∑ a, (w a).length) * minor D x c w 0) :
    minor (fun j ↦ h • D j) (b • x) c w i / (∏ j, (b • x) j) =
      (h ^ (∑ a, (w a).length) / b) * (minor D x c w 0 / (∏ j, x j)) := by
  classical
  have hp : (∏ j, x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hx j)
  rw [hm]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_succ]
  field_simp [hb, hp]

private theorem pow_mul_inv_frame_ratio (m : R →+* K) (u v : Rˣ) (U V : Kˣ) (t : ℕ) :
    (↑(U ^ t * V⁻¹) : K) / m (↑(u ^ t * v⁻¹) : R) =
      ((U : K) / m (u : R)) ^ t / ((V : K) / m (v : R)) := by
  have hu : m (u : R) ≠ 0 := (u.isUnit.map m).ne_zero
  have hv : m (v : R) ≠ 0 := (v.isUnit.map m).ne_zero
  have hV : (V : K) ≠ 0 := V.ne_zero
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, map_units_inv,
    Units.val_inv_eq_inv_val, div_pow]
  field_simp

end Division

section Scheme

variable {k : Type} [Field k] {V : Scheme.{0}} [IsIntegral V]

private def stalkBaseScalar (π : V ⟶ Spec (.of k)) (p : V) : k →+* V.presheaf.stalk p :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ V.presheaf.germ ⊤ p trivial).hom

private theorem stalkBaseScalar_compat (π : V ⟶ Spec (.of k)) (p : V) (r : k) :
    letI := fieldScalars π
    algebraMap (V.presheaf.stalk p) V.functionField (stalkBaseScalar π p r) =
      algebraMap k V.functionField r := by
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let f := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom r
  change algebraMap (V.presheaf.stalk p) V.functionField (V.presheaf.germ ⊤ p trivial f) =
    V.germToFunctionField ⊤ f
  exact V.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := p) trivial f

private theorem generic_coord_eq {M : V.Modules} (g : frameCoord M (genericPoint V))
    (p : V) (e : frameCoord M p) (v : M.presheaf.stalk p) :
    g (genericOfStalk M p v) = algebraMap (V.presheaf.stalk p) V.functionField (e v) *
      g (genericOfStalk M p (e.symm 1)) := by
  rw [generic_frame_smul p e v, map_smul, smul_eq_mul]

open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open Vojta.Comparison (coord)
open Vojta.Geometry.Bridge (sheaf)

private def rawUnitAt (u : (Raw V)ˣ) (p : V) : (V.presheaf.stalk p)ˣ :=
  Units.map (Pi.evalRingHom _ p).toMonoidHom u

private theorem quotient_frame_transition {A' L' : Line V} {A L N : V.Modules} (T : ℕ)
    (iA : A ≅ sheaf A') (iL : L ≅ sheaf L') (iN : N ≅ sheaf (A' ^ T * L'⁻¹)) (p : V) :
    coord iN (genericPoint V) (genericOfStalk N p ((coord iN p).symm 1)) =
      (coord iA (genericPoint V) (genericOfStalk A p ((coord iA p).symm 1))) ^ T /
        coord iL (genericPoint V) (genericOfStalk L p ((coord iL p).symm 1)) := by
  obtain ⟨u, hu⟩ := A'.exists_frame' p
  obtain ⟨v, hv⟩ := L'.exists_frame' p
  rw [presented_frame_ratio iN p (u ^ T * v⁻¹) ((hu.pow T).mul hv.inv),
    presented_frame_ratio iA p u hu, presented_frame_ratio iL p v hv]
  exact pow_mul_inv_frame_ratio (algebraMap (V.presheaf.stalk p) V.functionField)
    (rawUnitAt u p) (rawUnitAt v p) (rawUnitAt u (genericPoint V)) (rawUnitAt v (genericPoint V)) T

end Scheme

open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open Vojta.Comparison (Represents coord represents_unit)
open Vojta.Geometry.Bridge (sheaf)

/-- A regular determinant after division in each local frame gives a genuine nonzero section
of the stated tensor product. The input `θ` is only a rational section of `A`. -/
theorem exists_section_of_minor {k : Type} [Field k]
    {V : Scheme.{0}} [IsIntegral V] (π : V ⟶ Spec (.of k)) (L A : V.Modules)
    (hL : Vojta.IsLine L) (hA : Vojta.IsLine A) {n : ℕ} (s : Fin (n + 1) → Γ(L, ⊤))
    (hs : ∀ i, s i ≠ 0) (hbase : ∀ p : V, ∃ i, Vojta.Generates L (s i) p trivial)
    (θ : A.presheaf.stalk (genericPoint V)) (hθ : θ ≠ 0) :
    letI := fieldScalars π
    ∀ {H : Type} (D : H → Derivation k V.functionField V.functionField)
      (x : Fin (n + 1) → V.functionField),
      (∀ i, genericValue L (s i) = x i • genericValue L (s 0)) →
      (∀ (p : V) (a : frameCoord A p) (e : frameCoord L p) (h : V.functionField),
        θ = h • genericOfStalk A p (a.symm 1) →
        let m := algebraMap (V.presheaf.stalk p) V.functionField
        ∀ j, (∀ z : V.presheaf.stalk p, h * D j (m z) ∈ Set.range m) ∧
          ∀ i z, let f := e (L.presheaf.germ ⊤ p trivial (s i))
            z ∈ Ideal.span {f} → ∃ v ∈ Ideal.span {f}, m v = h * D j (m z)) →
      ∀ (c : Fin n → Fin (n + 1) → k) (w : Fin n → List H),
        (∀ a, c a ∈ relations k x) →
        LinearIndependent V.functionField (fun a ↦ row D x (c a) (w a)) →
        (∀ l, Submodule.span V.functionField {v | ∃ a, (w a).length ≤ l ∧ row D x (c a) (w a) = v} =
          filtration D x l) →
        ∃ Li : V.Modules, Vojta.IsLine Li ∧
          Nonempty (Vojta.tensor L Li ≅ SheafOfModules.unit V.ringCatSheaf) ∧
          ∃ t : Γ(Vojta.tensor (Vojta.tensorPow A (∑ a, (w a).length)) Li, ⊤), t ≠ 0 := by
  let := fieldScalars π
  intro H D x hx hstable c w hc hind hfil
  classical
  let T := ∑ a, (w a).length
  let Q := minor D x c w 0 / (∏ j, x j)
  obtain ⟨hcommon, hminor, hrescale⟩ := minor_relative x D c w hc hind hfil
  have hlocal (hx0 : ∀ j, x j ≠ 0) (p : V) (a : frameCoord A p) (e : frameCoord L p)
      (h b : V.functionField) (hh : h ≠ 0) (hb : b ≠ 0)
      (hframe : θ = h • genericOfStalk A p (a.symm 1))
      (hf : ∀ j, (b • x) j = algebraMap (V.presheaf.stalk p) V.functionField
        (e (L.presheaf.germ ⊤ p trivial (s j)))) :
      h ^ T / b * Q ∈ Set.range (algebraMap (V.presheaf.stalk p) V.functionField) := by
    obtain ⟨i, hi⟩ := hbase p
    let f (j : Fin (n + 1)) := e (L.presheaf.germ ⊤ p trivial (s j))
    have hfi : IsUnit (f i) := by
      change Submodule.span _ {L.presheaf.germ ⊤ p trivial (s i)} = ⊤ at hi
      rw [← Submodule.map_eq_top_iff (e := e), Submodule.map_span, Set.image_singleton] at hi
      exact Ideal.span_singleton_eq_top.mp hi
    let m := algebraMap (V.presheaf.stalk p) V.functionField
    have hreg := minor_quotient_regular (fun j ↦ h • D j) m (stalkBaseScalar π p)
      (stalkBaseScalar_compat π p) f (b • x) hf (fun j ↦ mul_ne_zero hb (hx0 j)) i hfi
      (fun j l z hz ↦ by
        simpa only [Derivation.smul_apply, smul_eq_mul] using (hstable p a e h hframe j).2 l z hz)
      c w
    have hm := hrescale b h hb hh i
    rw [hcommon i] at hm
    rw [minor_quotient_rescale D x hx0 c w b h hb i hm] at hreg
    exact hreg
  -- The generic coefficient in fixed frames is `Q * α ^ T / σ`. In a pair of stalk frames
  -- this coefficient picks up the inverse of the transition of the quotient line.
  have hcoeff (gA : frameCoord A (genericPoint V)) (gL : frameCoord L (genericPoint V)) :
      let α := gA θ
      let σ := gL (genericValue L (s 0))
      α ≠ 0 ∧ σ ≠ 0 ∧ Q ≠ 0 ∧
      ∀ (p : V) (a : frameCoord A p) (e : frameCoord L p),
        let dA := gA (genericOfStalk A p (a.symm 1))
        let dL := gL (genericOfStalk L p (e.symm 1))
        Q * α ^ T / σ * (dL / dA ^ T) ∈
          Set.range (algebraMap (V.presheaf.stalk p) V.functionField) := by
    let α := gA θ
    let σ (j : Fin (n + 1)) := gL (genericValue L (s j))
    have hα : α ≠ 0 := fun hz ↦ hθ (gA.injective (hz.trans (map_zero gA).symm))
    have hσ (j : Fin (n + 1)) : σ j ≠ 0 := by
      intro hj
      have he := gL.injective (hj.trans (map_zero gL).symm)
      apply hs j (injective_genericGerm L (genericOfStalk_injective hL) (U := ⊤) trivial ?_)
      simpa only [genericValue, map_zero] using he
    have hxσ (j : Fin (n + 1)) : σ j = x j * σ 0 := by
      simpa only [σ, map_smul, smul_eq_mul] using congrArg gL (hx j)
    have hx0 (j : Fin (n + 1)) : x j ≠ 0 := by
      intro hj
      exact hσ j (by rw [hxσ, hj, zero_mul])
    refine ⟨hα, hσ 0, div_ne_zero hminor (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hx0 j)), ?_⟩
    intro p a e
    let m := algebraMap (V.presheaf.stalk p) V.functionField
    let f (j : Fin (n + 1)) := e (L.presheaf.germ ⊤ p trivial (s j))
    let dA := gA (genericOfStalk A p (a.symm 1))
    let dL := gL (genericOfStalk L p (e.symm 1))
    have hdA : dA ≠ 0 := fun hz ↦
      generic_frame_ne_zero hA p a (gA.injective (hz.trans (map_zero gA).symm))
    have hdL : dL ≠ 0 := fun hz ↦
      generic_frame_ne_zero hL p e (gL.injective (hz.trans (map_zero gL).symm))
    let h := α / dA
    let b := m (f 0)
    have hframe : θ = h • genericOfStalk A p (a.symm 1) := by
      apply gA.injective
      rw [map_smul, smul_eq_mul]
      exact (div_mul_cancel₀ α hdA).symm
    have hcoord (j : Fin (n + 1)) : σ j = m (f j) * dL := by
      change gL (genericValue L (s j)) = _
      rw [← genericOfStalk_global_germ p (s j), generic_coord_eq gL p e]
    have hb : b ≠ 0 := fun hz ↦ hσ 0 (by rw [hcoord, show m (f 0) = b from rfl, hz, zero_mul])
    have hf (j : Fin (n + 1)) : (b • x) j = m (f j) := by
      apply mul_right_cancel₀ hdL
      change b * x j * dL = m (f j) * dL
      rw [← hcoord j, hxσ j, hcoord 0]
      dsimp only [b]
      ring
    have hr := hlocal hx0 p a e h b (div_ne_zero hα hdA) hb hframe hf
    have heq : Q * α ^ T / σ 0 * (dL / dA ^ T) = h ^ T / b * Q := by
      rw [hcoord 0]
      dsimp only [h, b]
      rw [div_pow]
      have hb' : m (f 0) ≠ 0 := hb
      field_simp
    change Q * α ^ T / σ 0 * (dL / dA ^ T) ∈ Set.range m
    rwa [heq]
  -- Choose frames on the quotient line compatible with tensor multiplication and evaluation.
  suffices hquotient : ∃ (Li : V.Modules) (hLi : Vojta.IsLine Li),
      Nonempty (Vojta.tensor L Li ≅ SheafOfModules.unit V.ringCatSheaf) ∧
      let N := Vojta.tensor (Vojta.tensorPow A T) Li
      Vojta.IsLine N ∧
      ∃ (gA : frameCoord A (genericPoint V)) (gL : frameCoord L (genericPoint V))
        (gN : frameCoord N (genericPoint V)), ∀ p : V,
        ∃ (a : frameCoord A p) (e : frameCoord L p) (f : frameCoord N p),
          gN (genericOfStalk N p (f.symm 1)) =
            gA (genericOfStalk A p (a.symm 1)) ^ T / gL (genericOfStalk L p (e.symm 1)) by
    obtain ⟨Li, hLi, heval, hN, gA, gL, gN, hchange⟩ := hquotient
    let N := Vojta.tensor (Vojta.tensorPow A T) Li
    obtain ⟨hα, hσ, hQ, hreg⟩ := hcoeff gA gL
    let F := Q * (gA θ) ^ T / gL (genericValue L (s 0))
    have hF : F ≠ 0 := div_ne_zero (mul_ne_zero hQ (pow_ne_zero T hα)) hσ
    let r := gN.symm F
    have hr : r ≠ 0 := fun hz ↦ hF (by
      simpa only [r, gN.apply_symm_apply, map_zero] using congrArg gN hz)
    have hregular (p : V) : ∃ v : N.presheaf.stalk p, genericOfStalk N p v = r := by
      obtain ⟨a, e, f, hf⟩ := hchange p
      let dA := gA (genericOfStalk A p (a.symm 1))
      let dL := gL (genericOfStalk L p (e.symm 1))
      obtain ⟨z, hz⟩ := hreg p a e
      have hdA : dA ≠ 0 := fun hz ↦
        generic_frame_ne_zero hA p a (gA.injective (hz.trans (map_zero gA).symm))
      have hdL : dL ≠ 0 := fun hz ↦
        generic_frame_ne_zero hL p e (gL.injective (hz.trans (map_zero gL).symm))
      refine ⟨f.symm z, gN.injective ?_⟩
      rw [generic_coord_eq gN p f, f.apply_symm_apply, hf, gN.apply_symm_apply]
      change _ * (dA ^ T / dL) = F
      change _ = F * (dL / dA ^ T) at hz
      rw [hz]
      field_simp
    obtain ⟨t, _, ht⟩ := globalOfStalk N (genericOfStalk_injective hN) r hregular
    exact ⟨Li, hLi, heval, t, ht hr⟩
  suffices hraw : ∃ (A' L' : Line V), Represents A' A ∧ Represents L' L ∧
      let Li := sheaf L'⁻¹
      let N := Vojta.tensor (Vojta.tensorPow A T) Li
      Represents (L' * L'⁻¹) (Vojta.tensor L Li) ∧ Represents (A' ^ T * L'⁻¹) N ∧
        Vojta.IsLine Li ∧ Vojta.IsLine N by
    obtain ⟨A', L', ⟨iA⟩, ⟨iL⟩, hEval, ⟨iN⟩, hLi, hN⟩ := hraw
    rw [mul_inv_cancel] at hEval
    obtain ⟨iEval⟩ := hEval
    obtain ⟨iUnit⟩ := represents_unit V
    let η := genericPoint V
    refine ⟨sheaf L'⁻¹, hLi, ⟨iEval ≪≫ iUnit.symm⟩, hN, coord iA η, coord iL η, coord iN η, ?_⟩
    intro p
    exact ⟨coord iA p, coord iL p, coord iN p, quotient_frame_transition T iA iL iN p⟩
  obtain ⟨A', hA'⟩ := Vojta.Comparison.isLine_iff_exists_representation.mp hA
  obtain ⟨L', hL'⟩ := Vojta.Comparison.isLine_iff_exists_representation.mp hL
  have hi := Vojta.Comparison.represents_sheaf L'⁻¹
  have hN := (hA'.pow T).mul hi
  exact ⟨A', L', hA', hL', hL'.mul hi, hN, hi.line, hN.line⟩

end AbcDConjecture.LogDet
