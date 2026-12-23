/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.DenseOpen.ArcTransfer
public import AbcDConjecture.Vojta.Geometry.DenseOpen.ChartPadding
public import AbcDConjecture.Vojta.Geometry.DenseOpen.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Smooth.Rdim
import AbcDConjecture.Transcendence.Geo.Smooth.RingCriterion
import AbcDConjecture.Vojta.Geometry.DenseOpen.BigLineBundles
import AbcDConjecture.Vojta.Geometry.DenseOpen.FunctionField
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.Logarithmic.Monomial
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionFieldExtension
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# A uniform open for log-cotangent tensors

Finite atlases turn local marks for the Witt transfer into a single tensor on the source.
The target atlas and the Witt degree bound are fixed before choosing the source.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter Topology Module
open AbcDConjecture
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw atGen fnLocal exists_regAt)
open AbcDConjecture.AlgebraicGeometry.Scheme renaming RegAt → StructureRegAt
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (rdim)
open AbcDConjecture.Transcendence.LineBundle (RegAt)
open KaehlerDifferential

local macro "toFn(" X:term ", " x:term ")" : term =>
  `(algebraMap (($X).presheaf.stalk $x) ($X).functionField)

namespace AbcDConjecture.Vojta.Geometry.DenseOpen.ChartTransfer

open WittTransfer

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  {π : X ⟶ Spec (.of k)} {D : Set X} {n : ℕ}

/-- Function-field coordinates realized as a log chart at `x`. -/
def Coords (π : X ⟶ Spec (.of k)) (D : Set X) (x : X) (z : Fin n → X.functionField) : Prop :=
  ∃ t, IsLogChart π D x t ∧ ∀ i, toFn(X, x) (t i) = z i

variable {x : X} {z : Fin n → X.functionField}

lemma Coords.raw (h : Coords π D x z) :
    ∃ s : Fin n → Raw X, (∀ i, StructureRegAt X x (s i)) ∧
      IsLogChart π D x (fun i => s i x) ∧ ∀ i, atGen X (s i) = z i := by
  obtain ⟨t, ht, he⟩ := h
  choose s hs e using fun i => exists_regAt X (t i)
  exact ⟨s, hs, by rwa [funext e], fun i => by rw [← (hs i).toFn, e, he]⟩

lemma Coords.ne (h : Coords π D x z) (i : Fin n) : z i ≠ 0 := by
  obtain ⟨t, ht, he⟩ := h
  rw [← he]
  exact ht.toFn_ne_zero i

/-- A tuple of rational coordinates describing a log chart still describes a log chart
throughout a neighborhood. -/
lemma Coords.eventually (h : Coords π D x z) (hsnc : SNC π D) :
    ∀ᶠ y in 𝓝 x, Coords π D y z := by
  obtain ⟨s, hs, hc, he⟩ := h.raw
  filter_upwards [hc.eventually s hs hsnc.isCartier,
    eventually_all.mpr (fun i => (hs i).eventually)] with y hy hr
  exact ⟨_, hy, fun i => (hr i).toFn.trans (he i)⟩

lemma Coords.dlog_basis (h : Coords π D x z) :
    letI := (spFn π).toAlgebra
    ∃ e : Basis (Fin n) X.functionField Ω[X.functionField⁄k], ∀ i, e i = dlog k (z i) := by
  obtain ⟨t, ht, he⟩ := h
  rw [← funext he]
  exact ht.dlog_basis

private lemma finite_cover {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {A : Type*} (P : T → A → Prop) (h : ∀ x : T, ∃ a, ∀ᶠ y in 𝓝 x, P y a) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (z : B → A),
      (∀ b, ∃ x, P x (z b)) ∧ ∀ x, ∃ b, P x (z b) := by
  choose a ha using h
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | P y (a x)}) (fun x _ => ha x)
  have cover (y : T) : ∃ b : s, P y (a b) := by
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact ⟨⟨x, hx⟩, hy⟩
  exact ⟨s, inferInstance, ⟨(cover (Classical.ofNonempty)).choose⟩, fun b => a b,
    fun b => ⟨b, (ha b).self_of_nhds⟩, cover⟩

private lemma det_formula {F : Type} [Field F] [Algebra k F]
    (b : Basis (Fin n) F Ω[F⁄k]) (z : Fin n → F) :
    (Matrix.of fun i j => b.coord j (KaehlerDifferential.D k F (z i)) / z i).det =
      b.det (fun i => dlog k (z i)) := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  change _ / z j = b.coord i (_ • _)
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]

private lemma target_of_charts (gen : ChartGeneratorThm) [CompactSpace X] (h : SNC π D)
    (hex : ∀ (d : ℕ) (x : X), rdim π x = d →
      ∃ t : Fin d → X.presheaf.stalk x, IsLogChart π D x t)
    (hopen : ∀ (d : ℕ) (x : X) (z : Fin d → X.functionField), Coords π D x z →
      ∀ᶠ y in 𝓝 x, Coords π D y z) :
    letI := (spFn π).toAlgebra
    (∀ (d : ℕ) {x : X} {t : Fin d → X.presheaf.stalk x}, IsLogChart π D x t →
      ∃ b : Basis (Fin d) X.functionField Ω[X.functionField⁄k],
        ∀ i, b i = KaehlerDifferential.D k X.functionField (toFn(X, x) (t i))) →
    (∀ (d : ℕ) {x : X} {t : Fin d → X.presheaf.stalk x}, IsLogChart π D x t →
      (∀ i, toFn(X, x) (t i) ≠ 0) ∧
      ∃ e : Basis (Fin d) X.functionField Ω[X.functionField⁄k],
        ∀ i, e i = dlog k (toFn(X, x) (t i))) →
    ∃ (n : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (Z : TargetData k X.functionField (Fin n) A) (c : X.functionField),
      c ≠ 0 ∧ ∀ x, ∃ a, Coords π D x (Z.f a) ∧ IsFrame (logCanonical π D) x (c * Z.jac a) := by
  let := (spFn π).toAlgebra
  intro hpilot hlog
  obtain ⟨d, b₀, c, hn, hc, hframe⟩ := gen h
  obtain ⟨t, ht⟩ := hex d (genericPoint X) (hn _)
  obtain ⟨b, hbasis⟩ := hpilot d ht
  have hcov (x : X) : ∃ z : Fin d → X.functionField, ∀ᶠ y in 𝓝 x, Coords π D y z := by
    obtain ⟨t, ht⟩ := hex d x (hn x)
    exact ⟨_, hopen d x _ ⟨t, ht, fun _ => rfl⟩⟩
  obtain ⟨A, _, _, z, hz, hcover⟩ := finite_cover (Coords π D) hcov
  have hz' (a : A) : (∀ i, z a i ≠ 0) ∧
      ∃ e : Basis (Fin d) X.functionField Ω[X.functionField⁄k],
        ∀ i, e i = dlog k (z a i) := by
    obtain ⟨x, w, hw, he⟩ := hz a
    rw [← funext he]
    exact hlog d hw
  let Z : TargetData k X.functionField (Fin d) A := {
    t := t
    b := b
    hb := fun i => (hbasis i).trans (congrArg (KaehlerDifferential.D k X.functionField)
      (AbcDConjecture.AlgebraicGeometry.Scheme.toFn_genericPoint X (t i)))
    f := z
    hf := fun a => (hz' a).1
    hne := fun a => by
      obtain ⟨e, he⟩ := (hz' a).2
      rw [det_formula, ← funext he]
      exact (b.isUnit_det e).ne_zero }
  refine ⟨d, A, ‹_›, ‹_›, Z, c * b₀.det b,
    mul_ne_zero hc (b₀.isUnit_det b).ne_zero, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hcover x
  refine ⟨a, ha, ?_⟩
  change Coords π D x (Z.f a) at ha
  obtain ⟨w, hw, he⟩ := ha
  obtain ⟨e, he'⟩ := (hlog d hw).2
  rw [mul_assoc, TargetData.jac, det_formula, ← funext he, ← funext he',
    show Z.b = b from rfl, Basis.det_mul_det, funext he']
  exact hframe x w hw

/-- Finite target log atlas with a common scalar relating chart Jacobians to local frames. -/
lemma target (gen : ChartGeneratorThm) [CompactSpace X] (h : SNC π D) :
    letI := (spFn π).toAlgebra
    ∃ (n : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (Z : TargetData k X.functionField (Fin n) A) (c : X.functionField),
      c ≠ 0 ∧ ∀ x, ∃ a, Coords π D x (Z.f a) ∧ IsFrame (logCanonical π D) x (c * Z.jac a) := by
  let := (spFn π).toAlgebra
  apply target_of_charts gen h (fun _ => h.exists_logChart) (fun _ _ _ hc => hc.eventually h)
  · intro n x t ht
    have hb : (algebraMap k X.functionField).FormalChart (toFn(X, x) ∘ t) :=
      chart_formal_atGen ht.chart
    exact ⟨hb.basis, hb.basis_apply⟩
  · exact fun _ _ _ ht => ⟨ht.toFn_ne_zero, ht.dlog_basis⟩

/-- A finite cover of paid marks suffices for the arc criterion. -/
lemma source (gen : ChartGeneratorThm) (arc : ArcGoal) [CharZero k]
    (ρ : Y ⟶ Spec (.of k)) [IsProjective ρ] {E : Set Y} (h : SNC ρ E)
    {H : Line Y} (hH : Big H) {q : Y.functionField} (hq : q ≠ 0)
    {F A : Type} [Field F] [Algebra k F]
    (Z : TargetData k F (Fin n) A) (S : Finset F) (L N : ℕ) :
    letI := (spFn ρ).toAlgebra
    ∀ v : Eval k F Y.functionField,
      (∀ (d : ℕ) {B : Type} [Fintype B] [Nonempty B]
        (b : Basis (Fin d) Y.functionField Ω[Y.functionField⁄k])
        (c : B → Chart k Y.functionField (Fin d)) (m : ∀ i, Mark Z S v (c i)),
        Supply L N b c m) →
      (∀ (d : ℕ) (y : Y) (z : Fin d → Y.functionField), Coords ρ E y z →
        ∃ (c : Chart k Y.functionField (Fin d)) (m : Mark Z S v c), c.x = z ∧
          ∀ᶠ y' in 𝓝 y, Paid H L q y' c m) →
      QEff (logCanonical ρ E ^ (N + 1) / H) := by
  let := (spFn ρ).toAlgebra
  intro v hsup hlocal
  have := h.smooth
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have := quasiSeparatedSpace_of_quasiSeparated ρ
  obtain ⟨d, b, r, hd, hr, hf⟩ := gen h
  let P (y : Y) (p : Σ c : Chart k Y.functionField (Fin d), Mark Z S v c) :=
    Coords ρ E y p.1.x ∧ Paid H L q y p.1 p.2
  have hp (y : Y) : ∃ p, ∀ᶠ y' in 𝓝 y, P y' p := by
    obtain ⟨t, ht⟩ := h.exists_logChart y (hd y)
    have hz : Coords ρ E y _ := ⟨t, ht, fun _ => rfl⟩
    obtain ⟨c, m, he, hmk⟩ := hlocal d y _ hz
    rw [← he] at hz
    exact ⟨⟨c, m⟩, (hz.eventually h).and hmk⟩
  obtain ⟨B, _, _, p, -, hcov⟩ := finite_cover P hp
  obtain ⟨T, Slots, _, R, hne, hdeg, hcoeff⟩ :=
    supply_padding (hsup d b (fun i => (p i).1) (fun i => (p i).2)) hH hq
  refine arc ρ _ _ H _ (cuts_boundary h.isCartier).reg hH d b r hr R T _ hne hdeg ?_
  intro y
  obtain ⟨i, ⟨t, ht, he⟩, hpaid⟩ := hcov y
  have hb (j) : (p i).1.b j = dlog k (toFn(Y, y) (t j)) := by
    rw [he]
    exact (p i).1.hb _
  refine ⟨t, _, ht.formallyEtale, ht.ne_zero, ht.associated h.isCartier, hb, ?_, hcoeff y i hpaid⟩
  obtain ⟨u, hu, e⟩ := hf y t ht
  rw [funext hb]
  exact ⟨u.val, hu, Pi.isUnit_iff.mp u.isUnit _, e⟩

/-- Pullback of a target chart coordinate is monomial in source chart coordinates.
The pullback is evaluated by partial specialization, so dominance is not needed. -/
lemma monomial {f : Y ⟶ X} {g : X.functionField → Y.functionField}
    (hg : IsEval f g) (h : SNC π D) (hY : SNC (f ≫ π) (f ⁻¹' D))
    {d : ℕ} (y : Y) (w : Fin d → Y.functionField)
    (hw : Coords (f ≫ π) (f ⁻¹' D) y w) (hz : Coords π D (f y) z) (i : Fin n) :
    Monomial y w (g (z i)) := by
  obtain ⟨s, hs, hc, he⟩ := hz.raw
  obtain ⟨t, ht, e⟩ := hw
  have hr : StructureRegAt Y y (f.rawMap (s i)) := (hs i).map f y
  have hu : ∀ᶠ y' in 𝓝 y, y' ∉ f ⁻¹' D → IsUnit (f.rawMap (s i) y') := by
    filter_upwards [f.continuous.continuousAt.eventually (hc.eventually s hs h.isCartier)]
      with y' hc' hy'
    exact (hc'.isUnit_off h.isClosed hy' i).map (f.stalkMap y').hom
  obtain ⟨m, hm⟩ := ht.monomial hY.nc hr hu
  obtain ⟨u, eu⟩ := hm.symm
  refine ⟨toFn(Y, y) (u : Y.presheaf.stalk y), (u.isUnit.map _).ne_zero,
    ⟨AbcDConjecture.AlgebraicGeometry.Scheme.toFn_mem ..,
      AbcDConjecture.AlgebraicGeometry.Scheme.toFn_inv_mem Y u.isUnit⟩, m, ?_⟩
  rw [← he, show atGen X (s i) = s i (genericPoint X) from rfl, hg.raw y (hs i)]
  change atGen Y (f.rawMap (s i)) = _
  rw [← hr.toFn, ← eu, map_mul, mul_comm, map_prod]
  simp only [map_pow, e]

end AbcDConjecture.Vojta.Geometry.DenseOpen.ChartTransfer

namespace AbcDConjecture.Vojta.Geometry.DenseOpen

open ChartTransfer WittTransfer

/-- The finite target atlas, padding exponent and Witt denominator sets fix an open and
an exponent uniformly, before any source morphism is chosen. -/
theorem denseOpen_step (gen : ChartGeneratorThm) (wt : TransferTheorem) (arc : ArcGoal) :
    DenseOpenTheorem := by
  intro k _ _ _ X π _ _ D h hK H
  let := (spFn π).toAlgebra
  have := h.smooth
  have := essFiniteType_spFn π
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, A, _, _, Z, c, hc, hcover⟩ := target gen h
  have ht : Transfer Z := by
    cases isEmpty_or_nonempty (Fin n)
    · exact transfer_empty Z
    · exact wt Z
  obtain ⟨S, hS⟩ := ht
  let M := (H ^ 2)⁻¹
  obtain ⟨L, hL, p, hpad⟩ := exists_padding hK M S hc
  obtain ⟨E, N, hwt⟩ := hS L hL
  obtain ⟨U, hU, ho, hn⟩ := mem_nhds_iff.mp ((eventually_both_finset S).and
    ((eventually_both_finset E).and ((eventually_both_line M p).and
      (eventually_all.mpr (fun a => eventually_both (Z.jac a))))))
  refine ⟨U, ho, ⟨_, hn⟩, N + 1, Nat.succ_pos _, ?_⟩
  rintro Y f _ _ _ hY hH ⟨y₀, hy₀⟩
  let := (spFn (f ≫ π)).toAlgebra
  have := hY.smooth
  have := essFiniteType_spFn (f ≫ π)
  let x := f (genericPoint Y)
  have hx : x ∈ U := at_image_generic f y₀ (ho.eventually_mem hy₀)
  obtain ⟨hs, he, hp, hj⟩ := hU hx
  obtain ⟨v, hdom, hg⟩ := exists_eval π f
  have good {T : Finset X.functionField} (hT : ∀ d ∈ T, Both x d) : v.Good T := by
    intro d hd
    change d ∈ v.R.toSubring ∧ d⁻¹ ∈ v.R.toSubring
    rw [hdom]
    exact hT d hd
  refine source gen arc _ hY hH (hg.ne_zero_line hp hpad.ne) Z S L N v
    (fun _ _ _ _ => hwt v (good hs) (good he)) ?_
  intro d y w hw
  obtain ⟨a, ha, hf⟩ := hcover (f y)
  obtain ⟨r, hr, hrmem, hclr, hreg⟩ := hpad.budget hg y hs hp (hj a) (Z.hne a) hf
  rw [show f.lineMap M = ((f.lineMap H) ^ 2)⁻¹ by dsimp only [M]; rw [map_inv, map_pow]]
    at hreg
  obtain ⟨b, hb⟩ := hw.dlog_basis
  obtain ⟨t, ht, ht'⟩ := hw
  exact exists_paid _ ht.chart ht' (Coords.ne ⟨_, ht, ht'⟩) b hb v a
    (hg.ne_zero (hj a).1 (hj a).2 (Z.hne a))
    (monomial hg h hY y w ⟨_, ht, ht'⟩ ha) r hr hrmem hclr hreg

end AbcDConjecture.Vojta.Geometry.DenseOpen
