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
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import AbcDConjecture.Geometry.LogDet.ChartLattice
import AbcDConjecture.Geometry.LogDet.ChartVolume
import AbcDConjecture.Geometry.LogDet.GenericSection
import AbcDConjecture.Geometry.LogDet.NativeChart
import AbcDConjecture.Geometry.LogDet.SectionFrames
import AbcDConjecture.Vojta.Comparison.LogCanonical
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Comparison.Variety
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring.RingNF

/-! # The wedge of independent logarithmic differentials -/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AbcDConjecture.LogDet

section Lattice

variable {k R F M N : Type*} [CommRing k] [CommRing R] [Field F]
  [Algebra k F] [Algebra R F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  {d : ℕ}

/-- A vector belongs to the lattice generated over `R` by the basis `q`. -/
private def inLattice (R : Type*) [CommRing R] [Algebra R F]
    (q : Module.Basis (Fin d) F M) (v : M) : Prop :=
  ∀ i, q.coord i v ∈ Set.range (algebraMap R F)

private theorem lattice_sub (q : Module.Basis (Fin d) F M) {x y : M}
    (hx : inLattice R q x) (hy : inLattice R q y) : inLattice R q (x - y) := by
  intro i
  obtain ⟨a, ha⟩ := hx i
  obtain ⟨b, hb⟩ := hy i
  exact ⟨a - b, by rw [map_sub, ha, hb, map_sub]⟩

private theorem det_integral (q : Module.Basis (Fin d) F M) (v : Fin d → M)
    (hv : ∀ i, inLattice R q (v i)) : q.det v ∈ Set.range (algebraMap R F) := by
  classical
  choose a ha using hv
  let A : Matrix (Fin d) (Fin d) R := Matrix.of fun i j ↦ a j i
  refine ⟨A.det, ?_⟩
  rw [RingHom.map_det, Module.Basis.det_apply]
  congr 1
  ext i j
  exact ha j i

private theorem volume_eq_det_smul (q : Module.Basis (Fin d) F M)
    (vol : M [⋀^Fin d]→ₗ[F] N) (v : Fin d → M) : vol v = q.det v • vol q := by
  have h : vol = ((LinearMap.id : F →ₗ[F] F).smulRight (vol q)).compAlternatingMap q.det := by
    apply q.ext_alternating
    intro i hi
    let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change vol (q ∘ σ) = q.det (q ∘ σ) • vol q
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Module.Basis.det_self]
    simp [Units.smul_def, ← Int.cast_smul_eq_zsmul F]
  exact DFunLike.congr_fun h v

private theorem det_update (q b : Module.Basis (Fin d) F M) (j : Fin d) (x : M) :
    q.det (Function.update b j x) = q.det b * b.coord j x := by
  have h : q.det = q.det b • b.det := q.det.eq_smul_basis_det b
  have hb : b.det (Function.update b j x) = b.coord j x := by
    let f := b.det.toMultilinearMap.toLinearMap b j
    have hf : f = b.coord j := by
      apply b.ext
      intro i
      change b.det (Function.update b j (b i)) = b.coord j (b i)
      by_cases e : j = i
      · subst i
        simp [Module.Basis.det_self]
      · rw [b.det.map_update_self b e]
        simp [e]
    exact DFunLike.congr_fun hf x
  calc
    q.det (Function.update b j x) = (q.det b • b.det) (Function.update b j x) :=
      DFunLike.congr_fun h _
    _ = _ := by rw [smul_apply, smul_eq_mul, hb]

/-- The coefficients of a single-column replacement are integral by the determinant formula. -/
private theorem lattice_adjugate (q b : Module.Basis (Fin d) F (KaehlerDifferential k F))
    (hb : ∀ i, inLattice R q (b i)) (u : R) (j : Fin d) {x : KaehlerDifferential k F}
    (hx : inLattice R q x) :
    (algebraMap R F u * q.det b) * b.coord j x ∈ Set.range (algebraMap R F) := by
  obtain ⟨a, ha⟩ := det_integral q (Function.update b j x) (R := R) (fun i ↦ by
    by_cases e : i = j
    · subst i
      simpa using hx
    · simpa [Function.update_of_ne e] using hb i)
  exact ⟨u * a, by rw [map_mul, ha, det_update, mul_assoc]⟩

end Lattice

section Geometry

open Vojta.Geometry (dlog dlog_div self_smul_dlog)

variable {V : Scheme.{0}} [IsIntegral V] {k : Type} [Field k]
  [Algebra k V.functionField] {d : ℕ}

/-- Rational log bases at the stalks and their determinant comparison with the canonical line. -/
private structure LogVolumeData (A : V.Modules) (Δ : V.IdealSheafData) where
  volume : (KaehlerDifferential k V.functionField) [⋀^Fin d]→ₗ[V.functionField]
    (A.presheaf.stalk (genericPoint V))
  basis (p : V) : Module.Basis (Fin d) V.functionField (KaehlerDifferential k V.functionField)
  log_mem (p : V) (z : V.presheaf.stalk p) (hz : unitOff Δ p z) (hn : z ≠ 0) :
    inLattice (V.presheaf.stalk p) (basis p) (dlog k (algebraMap _ V.functionField z))
  diff_mem (p : V) (z : V.presheaf.stalk p) :
    inLattice (V.presheaf.stalk p) (basis p) (KaehlerDifferential.D k V.functionField
      (algebraMap _ V.functionField z))
  basis_log (p : V) : ∃ z : Fin d → V.presheaf.stalk p,
    (∀ i, unitOff Δ p (z i) ∧ z i ≠ 0) ∧
    ∀ i, basis p i = dlog k (algebraMap _ V.functionField (z i))
  basis_volume (p : V) (a : frameCoord A p) : ∃ u : (V.presheaf.stalk p)ˣ,
    volume (basis p) = algebraMap _ V.functionField (u : V.presheaf.stalk p) •
      genericOfStalk A p (a.symm 1)

end Geometry

open Vojta.Geometry (dlog dlog_div self_smul_dlog spFn spFn_eq spOs toFn_spOs)

/-- Logarithmic volume in the chosen canonical line, with its local lattice normalization.
The operators obtained by multiplying each dual derivative by the volume coefficient act
integrally and preserve all ideals of local functions invertible off the boundary. -/
theorem log_adjugate {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k] {V : Scheme.{0}} [IsIntegral V] (π : V ⟶ Spec (.of k)) [Smooth π]
    [IsProper π] (Δ : V.IdealSheafData) (hΔ : Vojta.HasSimpleNormalCrossings Δ) {d : ℕ} :
    letI := fieldScalars π
    let F := V.functionField
    let A := Vojta.logCanonicalBundle π Δ
    ∀ (t : Fin d → F) (b : Module.Basis (Fin d) F (KaehlerDifferential k F)),
      IsTranscendenceBasis k t → (∀ i, t i ≠ 0) →
      (∀ i, b i = (t i)⁻¹ • KaehlerDifferential.D k F (t i)) →
      (∀ i (p : V), ∃ z w : V.presheaf.stalk p, unitOff Δ p z ∧ unitOff Δ p w ∧
        z ≠ 0 ∧ w ≠ 0 ∧ t i = algebraMap _ F z / algebraMap _ F w) →
      Vojta.IsLine A ∧
        ∃ (vol : (KaehlerDifferential k F) [⋀^Fin d]→ₗ[F] (A.presheaf.stalk (genericPoint V)))
          (θ : Γ(A, ⊤)), genericValue A θ = vol (fun i ↦ b i) ∧ genericValue A θ ≠ 0 ∧
          ∀ (p : V) (a : frameCoord A p),
            let m := algebraMap (V.presheaf.stalk p) F
            let h := m (a (A.presheaf.germ ⊤ p trivial θ))
            let logw := fun z : V.presheaf.stalk p ↦ (m z)⁻¹ • KaehlerDifferential.D k F (m z)
            (∀ z : Fin d → V.presheaf.stalk p, (∀ i, unitOff Δ p (z i) ∧ z i ≠ 0) →
              ∃ v : V.presheaf.stalk p, vol (logw ∘ z) = m v • genericOfStalk A p (a.symm 1)) ∧
            (∃ z : Fin d → V.presheaf.stalk p, (∀ i, unitOff Δ p (z i) ∧ z i ≠ 0) ∧
              ∃ v : (V.presheaf.stalk p)ˣ, vol (logw ∘ z) = m (v : _) •
                genericOfStalk A p (a.symm 1)) ∧
            ∀ j, let D := (b.coord j).compDer (KaehlerDifferential.D k F)
              (∀ z : V.presheaf.stalk p, h * D (m z) ∈ Set.range m) ∧
                ∀ f z, unitOff Δ p f → z ∈ Ideal.span {f} →
                  ∃ v ∈ Ideal.span {f}, m v = h * D (m z) := by
  dsimp only
  let _ := fieldScalars π
  let F := V.functionField
  let A := Vojta.logCanonicalBundle π Δ
  intro t b _ _ hb hratio
  classical
  suffices hdata : Vojta.IsLine A ∧ Nonempty (LogVolumeData (k := k) (d := d) A Δ) by
    obtain ⟨hA, ⟨L⟩⟩ := hdata
    have hmem (p : V) (i : Fin d) : inLattice (V.presheaf.stalk p) (L.basis p) (b i) := by
      obtain ⟨z, w, hz, hw, hzn, hwn, hzw⟩ := hratio i p
      let m := algebraMap (V.presheaf.stalk p) F
      have hm := IsFractionRing.injective (V.presheaf.stalk p) F
      rw [hb i]
      change inLattice (V.presheaf.stalk p) (L.basis p) (dlog k (t i))
      rw [hzw, dlog_div k ((map_ne_zero_iff m hm).2 hzn) ((map_ne_zero_iff m hm).2 hwn)]
      exact lattice_sub (L.basis p) (L.log_mem p z hz hzn) (L.log_mem p w hw hwn)
    have heval (p : V) (a : frameCoord A p) (v : Fin d → KaehlerDifferential k F)
        (hv : ∀ i, inLattice (V.presheaf.stalk p) (L.basis p) (v i)) :
        ∃ c : V.presheaf.stalk p, L.volume v = algebraMap _ F c •
          genericOfStalk A p (a.symm 1) := by
      obtain ⟨u, hu⟩ := L.basis_volume p a
      obtain ⟨c, hc⟩ := det_integral (L.basis p) v hv
      exact ⟨c * u, by rw [volume_eq_det_smul (L.basis p), hu, smul_smul, map_mul, hc]⟩
    obtain ⟨θ, hθ, _⟩ := globalOfStalk A (genericOfStalk_injective hA) (L.volume b) (by
      intro p
      obtain ⟨a⟩ := exists_frameCoord hA p
      obtain ⟨c, hc⟩ := heval p a b (hmem p)
      exact ⟨a.symm c, by rw [generic_frame_smul, a.apply_symm_apply, hc]⟩)
    have hθn : genericValue A θ ≠ 0 := by
      obtain ⟨a⟩ := exists_frameCoord hA (genericPoint V)
      obtain ⟨u, hu⟩ := L.basis_volume (genericPoint V) a
      rw [hθ, volume_eq_det_smul (L.basis (genericPoint V)), hu]
      exact smul_ne_zero ((L.basis (genericPoint V)).isUnit_det b).ne_zero
        (smul_ne_zero (IsUnit.ne_zero (u.isUnit.map _)) (generic_frame_ne_zero hA _ a))
    refine ⟨hA, L.volume, θ, hθ, hθn, fun p a ↦ ⟨?_, ?_, ?_⟩⟩
    · exact fun z hz ↦ heval p a _ fun i ↦ L.log_mem p (z i) (hz i).1 (hz i).2
    · obtain ⟨z, hz, hbz⟩ := L.basis_log p
      refine ⟨z, hz, ?_⟩
      change ∃ u : (V.presheaf.stalk p)ˣ, L.volume ((fun x ↦
        dlog k (algebraMap _ F x)) ∘ z) = algebraMap _ F (u : V.presheaf.stalk p) •
          genericOfStalk A p (a.symm 1)
      rw [← show ⇑(L.basis p) = (fun x ↦ dlog k (algebraMap _ F x)) ∘ z from funext hbz]
      exact L.basis_volume p a
    · intro j
      let m := algebraMap (V.presheaf.stalk p) F
      let g := genericOfStalk A p (a.symm 1)
      let h := m (a (A.presheaf.germ ⊤ p trivial θ))
      change (∀ z, h * b.coord j (KaehlerDifferential.D k F (m z)) ∈ Set.range m) ∧
        ∀ f z, unitOff Δ p f → z ∈ Ideal.span {f} →
          ∃ v ∈ Ideal.span {f}, m v = h * b.coord j (KaehlerDifferential.D k F (m z))
      obtain ⟨u, hu⟩ := L.basis_volume p a
      have hcoef : h = m u * (L.basis p).det b := by
        have hvg : h • g = L.volume b := by
          rw [← hθ, ← genericOfStalk_global_germ p θ, generic_frame_smul]
        apply smul_left_injective F (generic_frame_ne_zero hA p a)
        change h • g = (m u * (L.basis p).det b) • g
        rw [hvg, volume_eq_det_smul (L.basis p), hu, smul_smul, mul_comm]
      have hadj {v : KaehlerDifferential k F} (hv : inLattice (V.presheaf.stalk p) (L.basis p) v) :
          h * b.coord j v ∈ Set.range m := by
        rw [hcoef]
        exact lattice_adjugate (L.basis p) b (hmem p) (u : V.presheaf.stalk p) j hv
      have hdiff z := hadj (L.diff_mem p z)
      refine ⟨hdiff, fun f z hf hz ↦ ?_⟩
      by_cases hfn : f = 0
      · subst f
        have hz₀ : z = 0 := by simpa using hz
        subst z
        exact ⟨0, Ideal.zero_mem _, by simp⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨v, hv⟩ := hadj (L.log_mem p f hf hfn)
      obtain ⟨s, hs⟩ := hdiff r
      refine ⟨(r * v + s) * f, Ideal.mem_span_singleton'.mpr ⟨r * v + s, rfl⟩, ?_⟩
      simp only [map_mul, Derivation.leibniz, ← self_smul_dlog k (m f), map_add,
        map_smul, smul_eq_mul, hv, hs]
      ring
  have hrep := Vojta.Comparison.represents_logCanonicalBundle π
    (Vojta.Comparison.normalCrossings_of_simple hΔ)
  refine ⟨hrep.line, ?_⟩
  obtain ⟨e⟩ := hrep
  obtain ⟨hn, vol, hv⟩ := exists_chart_volume π Δ hΔ e b
  let _ : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  have hF : (spFn π).toAlgebra = fieldScalars π := congrArg RingHom.toAlgebra (spFn_eq π)
  have hTower (p : V) :
      letI := (spOs π p).toAlgebra
      IsScalarTower k (V.presheaf.stalk p) F := by
    let _ := (spOs π p).toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun x ↦
      (DFunLike.congr_fun (spFn_eq π) x).symm.trans (toFn_spOs π p x).symm
  choose z hchart eR heR hz hmon using fun p : V ↦ exists_native_chart π Δ hΔ p (hn p)
  have hbChart (p : V) : ∃ q : Module.Basis (Fin d) F (KaehlerDifferential k F),
      ∀ i, q i = dlog k (algebraMap _ F (z p i)) := by
    have h := (hchart p).dlog_basis
    rw [hF] at h
    exact h
  choose q hq using hbChart
  refine ⟨⟨vol, q, ?_, ?_, ?_, ?_⟩⟩
  · intro p y hyOff hy
    let _ := (spOs π p).toAlgebra
    have := hTower p
    exact chart_integral_dlog (IsFractionRing.injective (V.presheaf.stalk p) F)
      (fun i ↦ (hz p i).2) (eR p) (heR p) (q p) (hq p) hy (hmon p y hyOff hy)
  · intro p y
    let _ := (spOs π p).toAlgebra
    have := hTower p
    exact chart_integral_d (eR p) (heR p) (q p) (hq p) y
  · exact fun p ↦ ⟨z p, hz p, hq p⟩
  · intro p a
    have he : ⇑(q p) = (fun i ↦ dlog k (algebraMap _ F (z p i))) := funext (hq p)
    rw [he]
    exact hv p (z p) (hchart p) a

end AbcDConjecture.LogDet
