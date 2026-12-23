/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-!
# Dlog Jacobians for function-field coordinates

Rational functions can be evaluated, up to eventual equality, along families of points whose
supports tend to the generic point. A finite atlas represents line bundle frames by logarithmic
Jacobians relative to a common generic frame.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.Transcendence Filter Topology

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge

variable {X : Scheme.{0}} [IsIntegral X]

local notation "η" => genericPoint X
local notation "K" => X.functionField
local notation "evη" => Pi.evalRingHom (fun z : X => (X.presheaf.stalk z : Type)) η

section eval

variable {I : Type} {p : Filter I} {F : I → Type} [∀ i, Field (F i)]
  {x : ∀ i, Scheme.pt X (F i)} (hx : Tendsto (fun i => (x i).support) p (𝓝 (genericPoint X)))

/-- A raw representative of a rational function, regular at the generic point. -/
def genRepr (f : K) : Scheme.Raw X := (Scheme.exists_regAt X f).choose

/-- The chosen representative is regular at the generic point. -/
lemma genRepr_reg (f : K) : Scheme.RegAt X η (genRepr f) :=
  (Scheme.exists_regAt X f).choose_spec.1

/-- The value of the chosen representative at the generic point is the original function. -/
lemma genRepr_eq (f : K) : evη (genRepr f) = f := (Scheme.exists_regAt X f).choose_spec.2

/-- Evaluation in varying fields, well-defined up to eventual equality. -/
def eval (x : ∀ i, Scheme.pt X (F i)) (f : K) (i : I) : F i := (x i).eval (genRepr f)

include hx

/-- Evaluation eventually agrees with that of any representative regular at the generic point. -/
lemma eval_eq {s : Scheme.Raw X} (hs : Scheme.RegAt X η s) {f : K} (he : evη s = f) :
    ∀ᶠ i in p, eval x f i = (x i).eval s := by
  filter_upwards [hx.eventually ((genRepr_reg f).eventuallyEq hs ((genRepr_eq f).trans he.symm))]
    with i hi using (x i).eval_congr hi

/-- Evaluation eventually preserves zero. -/
lemma eval_zero : ∀ᶠ i in p, eval x 0 i = 0 :=
  (eval_eq hx (Scheme.regAt_zero X η) (map_zero evη)).mono fun i hi =>
    hi.trans (map_zero (x i).eval)

/-- Evaluation eventually preserves one. -/
lemma eval_one : ∀ᶠ i in p, eval x 1 i = 1 :=
  (eval_eq hx (Scheme.regAt_one X η) (map_one evη)).mono fun i hi =>
    hi.trans (map_one (x i).eval)

/-- Evaluation eventually preserves addition. -/
lemma eval_add (f g : K) : ∀ᶠ i in p, eval x (f + g) i = eval x f i + eval x g i := by
  have h : evη (genRepr f + genRepr g) = f + g := by rw [map_add, genRepr_eq, genRepr_eq]
  filter_upwards [eval_eq hx ((genRepr_reg f).add (genRepr_reg g)) h] with i hi
  exact hi.trans (map_add (x i).eval _ _)

/-- Evaluation eventually preserves multiplication. -/
lemma eval_mul (f g : K) : ∀ᶠ i in p, eval x (f * g) i = eval x f i * eval x g i := by
  have h : evη (genRepr f * genRepr g) = f * g := by rw [map_mul, genRepr_eq, genRepr_eq]
  filter_upwards [eval_eq hx ((genRepr_reg f).mul (genRepr_reg g)) h] with i hi
  exact hi.trans (map_mul (x i).eval _ _)

end eval

open KaehlerDifferential

private lemma rat_dlog_change {k L : Type} [Field k] [NumberField k]
    [Field L] [CharZero L] [Algebra k L]
    {n : ℕ} (b : Module.Basis (Fin n) L Ω[L⁄k]) :
    ∃ b' : Module.Basis (Fin n) L Ω[L⁄ℚ], ∀ f : Fin n → L,
      b'.det (fun i => dlog ℚ (f i)) = b.det (fun i => dlog k (f i)) := by
  have := Algebra.FormallyUnramified.of_isSeparable ℚ k
  have hin : Function.Injective (map ℚ k L L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map ℚ k L x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  let e := LinearEquiv.ofBijective (map ℚ k L L) ⟨hin, map_surjective _ _ _⟩
  refine ⟨b.map e.symm, fun f => ?_⟩
  rw [Module.Basis.det_map, LinearEquiv.symm_symm]
  congr 1
  funext i
  change map ℚ k L L ((f i)⁻¹ • D ℚ L (f i)) = (f i)⁻¹ • D k L (f i)
  rw [map_smul, map_D]
  rfl

/-- A rational function represented by a unit near a given point. -/
def UnitAt (c : X) (a : K) : Prop :=
  ∃ u : (Scheme.Raw X)ˣ, Scheme.RegAt X c u ∧ evη u = a

/-- Being represented by a unit persists on a neighborhood of the given point. -/
lemma UnitAt.eventually {c : X} {a : K} (ha : UnitAt c a) :
    ∀ᶠ z in 𝓝 c, UnitAt z a := by
  obtain ⟨u, hu, hu'⟩ := ha
  exact hu.eventually.mono (fun _ hz => ⟨u, hz, hu'⟩)

/-- Any nonzero generic value is represented by a local frame at the generic point. -/
lemma generic_frame (L : Scheme.Line X) (s : K) (hs : s ≠ 0) :
    ∃ u : (Scheme.Raw X)ˣ, L.RegAt η u.val ∧ evη u = s := by
  obtain ⟨g, hg, e⟩ := L.sheets.exists_regAt s
  change L.RegAt η g at hg
  have hu : IsUnit (g η) := e.symm ▸ isUnit_iff_ne_zero.mpr hs
  exact ⟨_, hg.unitize hu, (LineBundle.unitize_apply hu).trans e⟩

variable [CharZero X.functionField]

/-- Finitely many local frames given by logarithmic Jacobians relative to a common generic
frame. Away from `D` the local frame can be chosen using only unit coordinates. -/
structure Atlas (L : Scheme.Line X) (D : Set X) where
  /-- The dimension of the space of differentials. -/
  n : ℕ
  /-- The fixed basis used to compute Jacobians. -/
  b : Module.Basis (Fin n) K Ω[K⁄ℚ]
  /-- The common reference frame at the generic point. -/
  refFrame : (Scheme.Raw X)ˣ
  /-- The chart index type. -/
  A : Type
  [finite_A : Fintype A]
  /-- The rational coordinates of each chart. -/
  f : A → Fin n → K
  nonzero : ∀ a i, f a i ≠ 0
  /-- The raw frame of each chart. -/
  frame : A → (Scheme.Raw X)ˣ
  ratio : ∀ a, Scheme.RegAt X η (refFrame⁻¹.val * (frame a).val) ∧
    evη (refFrame⁻¹.val * (frame a).val) = b.det (fun i => dlog ℚ (f a i))
  cover : ∀ c, ∃ a, L.RegAt c (frame a).val ∧ (c ∉ D → ∀ i, UnitAt c (f a i))

attribute [instance] Atlas.finite_A

namespace Atlas

variable {L : Scheme.Line X} {D : Set X} (T : Atlas L D)

instance : Nonempty T.A := (T.cover η).nonempty

/-- Each chart has nonzero logarithmic Jacobian. -/
lemma det_ne_zero (a : T.A) : T.b.det (fun i => dlog ℚ (T.f a i)) ≠ 0 := by
  rw [← (T.ratio a).2]
  exact ((T.refFrame⁻¹ * T.frame a).isUnit.map evη).ne_zero

end Atlas

open TopologicalSpace

private lemma fin_cover {X : Type} [TopologicalSpace X] [NoetherianSpace X] (D : Set X)
    (P Q : X → X → Prop)
    (hP : ∀ c, ∀ᶠ z in 𝓝 c, P c z)
    (hQ : ∀ c ∉ D, ∀ᶠ z in 𝓝 c, Q c z) :
    ∃ s : Finset X, ∀ z, ∃ c ∈ s, P c z ∧ (z ∉ D → Q c z) := by
  classical
  obtain ⟨s, -, hs⟩ := (NoetherianSpace.isCompact D).elim_nhds_subcover
    (fun c => {z | P c z}) (fun c _ => hP c)
  obtain ⟨t, -, ht⟩ := (NoetherianSpace.isCompact Dᶜ).elim_nhds_subcover
    (fun c => {z | P c z ∧ Q c z}) (fun c hc => (hP c).and (hQ c hc))
  refine ⟨s ∪ t, fun z => ?_⟩
  by_cases h : z ∈ D
  · obtain ⟨c, hc, hP⟩ := Set.mem_iUnion₂.mp (hs h)
    exact ⟨c, Finset.mem_union_left _ hc, hP, fun hn => (hn h).elim⟩
  · obtain ⟨c, hc, hPQ⟩ := Set.mem_iUnion₂.mp (ht h)
    exact ⟨c, Finset.mem_union_right _ hc, hPQ.1, fun _ => hPQ.2⟩

/-- On a Noetherian scheme, pointwise frames given by relative logarithmic Jacobians over
a number field admit a finite atlas with Jacobians over `ℚ`. -/
lemma atlas_of_relative [NoetherianSpace X] {L : Scheme.Line X} {D : Set X}
    {k : Type} [Field k] [NumberField k] [Algebra k K]
    (n : ℕ) (b : Module.Basis (Fin n) K Ω[K⁄k]) (s : K) (hs : s ≠ 0)
    (h : ∀ c : X, ∃ (f : Fin n → K) (u : (Scheme.Raw X)ˣ),
      (∀ i, f i ≠ 0) ∧ L.RegAt c u.val ∧
      evη u = s * b.det (fun i => dlog k (f i)) ∧
      (c ∉ D → ∀ i, UnitAt c (f i))) :
    Nonempty (Atlas L D) := by
  obtain ⟨b', hb'⟩ := rat_dlog_change b
  obtain ⟨ν, hν, hν'⟩ := generic_frame L s hs
  choose f u hn hr hu hf using h
  obtain ⟨S, hS⟩ := fin_cover D (fun c z => L.RegAt z (u c).val)
    (fun c z => ∀ i, UnitAt z (f c i)) (fun c => (hr c).eventually)
    (fun c hc => eventually_all.mpr (fun i => (hf c hc i).eventually))
  refine ⟨⟨n, b', ν, S, fun c => f c, fun c => hn c, fun c => u c, fun c => ⟨?_, ?_⟩, ?_⟩⟩
  · apply hν.frame_iff'.mp
    exact ((hr c.val).eventually.filter_mono (genericPoint_specializes _)).self_of_nhds
  · rw [hb', map_mul, hu, ← hν']
    exact Units.inv_mul_cancel_left (Units.map (evη).toMonoidHom ν) _
  · intro z
    obtain ⟨c, hc, h⟩ := hS z
    exact ⟨⟨c, hc⟩, h⟩

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge
