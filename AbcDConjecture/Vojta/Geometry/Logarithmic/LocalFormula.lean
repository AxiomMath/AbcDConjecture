/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Logarithmic.Volume
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Transcendence.Geo.Log.Kaehler
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.Geo.Smooth.Criterion
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced

/-!
# Dlog local generator formula

The determinant volume of a coordinate tuple is the determinant of its Kähler derivatives
in a fixed basis, up to a unit. Passage to the generic point gives a uniform scalar for
all logarithmic charts.
-/

@[expose] public section
noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence

open TopologicalSpace
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (atGen)

namespace AbcDConjecture.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {n : ℕ} {D : Set X} {x : X}

namespace SmoothN

open cotangent KaehlerDifferential

lemma volume_det (h : SmoothN π n) (x : X) :
    letI := (spOs π x).toAlgebra
    ∃ (b : Module.Basis (Fin n) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k])
      (c : X.presheaf.stalk x), IsUnit c ∧
        ∀ z, h.volume x z = c * b.det (KaehlerDifferential.D k (X.presheaf.stalk x) ∘ z) := by
  let := (spOs π x).toAlgebra
  have hh (a : k) : dx π x (spOs π x a) = 0 := by
    have he : spOs π x a = π.stalkMap x (spOs (𝟙 _) (π x) a) := by
      simp only [spOs, Category.comp_id, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
        Spec.preimage_comp, Spec.preimage_map]
      rfl
    rw [he, dx_rel]
  obtain ⟨u, hu⟩ : ∃ u : Ω[X.presheaf.stalk x⁄k] →ₗ[X.presheaf.stalk x] cotangent π x,
      ∀ a, u (KaehlerDifferential.D k (X.presheaf.stalk x) a) = dx π x a :=
    Diff.exists_ofKaehler (B := X.presheaf.stalk x) (A := k) (E := (family π).diff.stalk x) hh
  obtain ⟨z, hz⟩ := h.exists_chart x
  have hc := (Sp.chart_iff.mp hz).2
  change (algebraMap k (X.presheaf.stalk x)).FormalChart z at hc
  let w := (h.cot.volume x).compLinearMap u
  have he (t) : w (KaehlerDifferential.D k (X.presheaf.stalk x) ∘ t) = h.volume x t :=
    congrArg (h.cot.volume x) (funext fun i => hu (t i))
  refine ⟨hc.basis, w hc.basis, ?_, ?_⟩
  · have : ⇑hc.basis = KaehlerDifferential.D k (X.presheaf.stalk x) ∘ z :=
      funext hc.basis_apply
    rw [this, he]
    exact h.volume_chart hz
  · intro t
    rw [← he]
    exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det hc.basis w) _

open Topology Filter LineBundle

lemma frame_log (h : SmoothN π n) (hc : (vanishingIdeal (Closeds.closure D)).IsCartier)
    (z : Fin n → X.Raw) (hz : ∀ i, X.RegAt x (z i)) (c : IsLogChart π D x (fun i => z i x)) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧ ∀ᶠ y in 𝓝 x,
      (∏ i, z i y) * u.val y = h.volume y (fun i => z i y) * boundarySection D y := by
  let v : X.Raw := fun y => h.volume y (fun i => z i y)
  have hv : (canonical π).RegAt x v :=
    h.cot.regAt_volume fun i => regAt_dx π (hz i)
  obtain ⟨a, ha⟩ := (c.associated hc).symm
  obtain ⟨u, hu, e⟩ := exists_unit_frame (logCanonical π D)
    ((h.volume_chart c.chart).mul a.isUnit)
  have ht : X.RegAt x (∏ i, z i) := (X.regAtSubring x).prod_mem fun _ _ => hz _
  have htu : (logCanonical π D).RegAt x ((∏ i, z i) * u.val) :=
    ht.smul (M := (logCanonical π D).toMod) hu
  refine ⟨u, hu, ?_⟩
  have he : ((∏ i, z i) * u.val) x = (v * boundarySection D) x := by
    rw [Pi.mul_apply, Pi.mul_apply, e, Finset.prod_apply, ← ha, mul_left_comm]
  filter_upwards [Sheets.RegAt.eventuallyEq htu (hv.mul ((cuts_boundary hc).reg x)) he] with y hy
  rw [← Finset.prod_apply]
  exact hy

variable [IsIntegral X]

def genericVolume (h : SmoothN π n) (z : Fin n → X.functionField) : X.functionField :=
  h.volume (genericPoint X) z

lemma genericVolume_det (h : SmoothN π n) :
    letI := (spFn π).toAlgebra
    ∃ (b : Module.Basis (Fin n) X.functionField Ω[X.functionField⁄k]) (c : X.functionField),
      IsUnit c ∧ ∀ z, h.genericVolume z =
        c * b.det (KaehlerDifferential.D k X.functionField ∘ z) :=
  h.volume_det (genericPoint X)

lemma frame_atGen (h : SmoothN π n) (hc : (vanishingIdeal (Closeds.closure D)).IsCartier)
    {z : Fin n → X.presheaf.stalk x} (c : IsLogChart π D x z) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧
      (∏ i, algebraMap (X.presheaf.stalk x) X.functionField (z i)) * atGen X u.val =
        h.genericVolume (algebraMap (X.presheaf.stalk x) X.functionField ∘ z) *
          atGen X (boundarySection D) := by
  choose s hs e using fun i => X.exists_regAt (z i)
  obtain rfl : z = (fun i => s i x) := (funext e).symm
  obtain ⟨u, hu, he⟩ := h.frame_log hc s hs c
  refine ⟨u, hu, ?_⟩
  simp only [Function.comp_def, (hs _).toFn]
  have hg : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  exact (he.filter_mono hg).self_of_nhds

end SmoothN

/-- The generic scalar is uniform across all local charts. Only the Cartier condition is
needed on the boundary for this identity; a global enumeration of its branches is unnecessary. -/
theorem chartGenerator_of_cartier [IsIntegral X] [Smooth π]
    (hI : (vanishingIdeal (Closeds.closure D)).IsCartier) :
    letI := (spFn π).toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) X.functionField Ω[X.functionField⁄k]) (c : X.functionField),
      (∀ x : X, π.rdim x = n) ∧ c ≠ 0 ∧
      ∀ (x : X) (z : Fin n → X.presheaf.stalk x), IsLogChart π D x z →
        ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧ atGen X u.val = c * b.det (fun i =>
          let a := algebraMap (X.presheaf.stalk x) X.functionField (z i)
          a⁻¹ • KaehlerDifferential.D k X.functionField a) := by
  let := (spFn π).toAlgebra
  obtain ⟨n, ec⟩ := π.isLocallyConstant_rdim.exists_eq_const
  have e := congrFun ec
  have hn : SmoothN π n := ⟨inferInstance, e⟩
  obtain ⟨b, c, hc, hb⟩ := hn.genericVolume_det
  have hd : atGen X (boundarySection D) ≠ 0 :=
    nonZeroDivisors.ne_zero ((cuts_boundary hI).regular hI (genericPoint X))
  refine ⟨n, b, _, e, mul_ne_zero hd hc.ne_zero, ?_⟩
  intro x z hz
  obtain ⟨u, hu, he⟩ := hn.frame_atGen hI hz
  refine ⟨u, hu, ?_⟩
  rw [hb] at he
  rw [b.det.map_smul_univ, Finset.prod_inv_distrib, smul_eq_mul, mul_left_comm,
    eq_inv_mul_iff_mul_eq₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hz.toFn_ne_zero i)),
    he, mul_comm _ (atGen X _), ← mul_assoc]
  rfl

/-- Dlog determinants generate the log canonical line at every logarithmic chart. -/
theorem chartGeneratorThm : ChartGeneratorThm := by
  intro k _ X _ π D h
  have := h.smooth
  exact chartGenerator_of_cartier (π := π) h.isCartier

end AbcDConjecture.Vojta.Geometry
