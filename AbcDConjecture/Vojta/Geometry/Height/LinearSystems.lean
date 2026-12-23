/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.Tautological
public import AbcDConjecture.Vojta.Geometry.Height.Metric
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Topology.Sober
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Operations
import AbcDConjecture.Transcendence.Arith.AlgHeight.Scalar
import AbcDConjecture.Transcendence.Arith.Place.Budget
import AbcDConjecture.Transcendence.Geo.Point.AChart
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Proj.LineExtension
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Vojta.Geometry.LineBundle.RationalFunctions
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# Height comparisons for linear systems

The projective height of a finite family of section values is bounded above by a Weil height
for the line bundle, and the difference is bounded in both directions for a generating family.
Ratios of sections then bound the absolute logarithmic heights of rational function values.
For ample line bundles, these bounds and arithmetic Northcott give finiteness of points of
bounded height over a fixed number field.
-/

public section

open CategoryTheory AlgebraicGeometry Filter
open AbcDConjecture.AlgebraicGeometry (AChart Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw RegAt RegOn pt unitOpen atGen)
open AbcDConjecture.Transcendence.Arith
open AbcDConjecture.Transcendence.LineBundle

namespace AbcDConjecture.Vojta.Geometry.IsWeil

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {L : Line X} {h : X → ℝ}
variable (S : CenterSpec)

include S

/-- The projective height of section values is at most the Weil height plus a constant,
away from the common zero locus of the sections. -/
lemma projective_le {ι : Type} [Finite ι] {s : ι → Raw X}
    (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π] (hs : ∀ j, L.Reg (s j)) :
    ∃ B : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : pt X F),
      (fun j => x.eval (s j)) ≠ 0 →
        projectiveHeight (fun j => x.eval (s j)) ≤ h x.support + B := by
  obtain ⟨m, C, hm⟩ := hh
  choose D hD using fun j => m.uniform_upper S π (hs j)
  obtain ⟨E, hE⟩ := (Set.finite_range D).bddAbove
  refine ⟨C + ∑ᶠ b, E b, ?_⟩
  intro F _ _ x hn
  let t := fun j => x.eval (s j)
  have ht := Set.finite_range t
  have : Nonempty ι := (Function.ne_iff.mp hn).nonempty
  have loc (v : Place F) : Real.log (v.abvMax t) - m.price x v ≤ E v.base := by
    obtain ⟨j, hj⟩ := v.exists_eq_abvMax ht
    rw [← hj]
    refine (hD j x v ?_).trans (hE (Set.mem_range_self j) v.base)
    exact v.abv.pos_iff.mp (hj.symm ▸ v.abvMax_pos ht hn)
  have glob := E.weighted_sub_le (Place.hasFiniteSupport_log_abvMax ht) (m.finite_price x) loc
  unfold Place.abvMax at glob
  rw [← Place.logHeight_eq t ht, ← projectiveHeight_eq ht, ← HeightMetric.height] at glob
  change projectiveHeight t ≤ _
  linarith only [glob, (abs_le.mp (hm x)).1]

/-- A Weil height agrees with the projective height of any finite generating family of
sections up to a uniformly bounded error. -/
lemma projective {ι : Type} [Finite ι] {s : ι → Raw X}
    (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π] (hs : L.Generates s) :
    ∃ B : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : pt X F),
      |h x.support - projectiveHeight (fun j => x.eval (s j))| ≤ B := by
  obtain ⟨A, hA⟩ := hh.projective_le S π hs.reg
  obtain ⟨m, C, hm⟩ := hh
  obtain ⟨D, hD⟩ := S.uniform π
    (fun x v b => m.price x v - Real.log (v.abvMax (fun j => x.eval (s j))) ≤ b)
    (fun _ _ _ _ hle h => h.trans hle) (by
      intro I u F _ _ x v c hc
      obtain ⟨j, hj⟩ := hs.exists_isUnit c
      obtain ⟨E, hE⟩ := m.frame hc (hs.reg j c) hj
      refine ⟨E, ?_⟩
      filter_upwards [hE, hc.eventually_ne (hs.reg j c) hj] with i hi hn
      exact (sub_le_sub_left (Real.log_le_log ((v i).abv.pos hn)
        ((v i).le_abvMax (Set.finite_range fun k => (x i).eval (s k)) j)) _).trans (abs_le.mp hi).2)
  refine ⟨max A (C + ∑ᶠ b, D b), fun x => ?_⟩
  let t := fun j => x.eval (s j)
  have ht := Set.finite_range t
  have glob := D.weighted_sub_le (m.finite_price x) (Place.hasFiniteSupport_log_abvMax ht) (hD x)
  unfold Place.abvMax at glob
  rw [← Place.logHeight_eq t ht, ← projectiveHeight_eq ht, ← HeightMetric.height] at glob
  refine abs_le.mpr ⟨neg_le.mp (le_max_of_le_left ?_), le_max_of_le_right ?_⟩
  · rw [neg_sub, sub_le_iff_le_add']
    obtain ⟨j, hj⟩ := hs.exists_isUnit x.support
    exact hA x (Function.ne_iff.mpr ⟨j, (hj.map x.evalOs).ne_zero⟩)
  · change _ - projectiveHeight t ≤ _
    simpa only [sub_add_sub_cancel] using add_le_add (abs_le.mp (hm x)).2 glob

private lemma eval_ratio (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {p q r : Raw X} (hp : L.Reg p) (hq : L.Reg q) {U : Set X}
    (hu : U ⊆ unitOpen X p) (he : ∀ x ∈ U, q x = (p * r) x) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : pt X F),
      x.support ∈ U → NumberField.absLogHeight₁ (x.eval r) ≤ h x.support + C := by
  let g (i : Option Unit) := i.elim p (fun _ => q)
  have hg : ∀ i, L.Reg (g i) := by
    rintro (_ | _)
    · exact hp
    · exact hq
  obtain ⟨C, hC⟩ := hh.projective_le S π hg
  refine ⟨C, ?_⟩
  intro F _ _ x hx
  have hp' : x.eval p ≠ 0 := ((hp.mem_unitOpen.mp (hu hx)).map x.evalOs).ne_zero
  let y (i : Option Unit) := i.elim 1 (fun _ => x.eval r)
  have e : (fun i => x.eval (g i)) = fun i => x.eval p * y i := by
    funext i
    cases i with
    | none => exact (mul_one _).symm
    | some =>
      change x.eval q = x.eval p * x.eval r
      rw [← map_mul]
      exact x.eval_congr (he _ hx)
  rw [absLogHeight₁_eq_affineHeight]
  change projectiveHeight y ≤ _
  rw [← projectiveHeight_mul (Set.finite_range y) hp', ← e]
  exact hC x (Function.ne_iff.mpr ⟨none, hp'⟩)

/-- A regular function on the unit open of a section has height bounded above by a positive
integer multiple of the Weil height plus a constant. -/
lemma eval_unitOpen (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {p r : Raw X} (hp : L.Reg p) (hr : RegOn X (unitOpen X p) r) :
    ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : pt X F),
        x.support ∈ unitOpen X p → NumberField.absLogHeight₁ (x.eval r) ≤ n * h x.support + C := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, hn, q, hq, he, _⟩ :=
    ((eventually_gt_atTop 0).and (hp.eventually_extend_func hr)).exists
  have hu : (unitOpen X p : Set X) ⊆ unitOpen X (p ^ n) := by
    rw [AbcDConjecture.AlgebraicGeometry.Scheme.unitOpen_pow _ _ hn.ne']
  obtain ⟨C, hC⟩ := (hh.pow n).eval_ratio S π (hp.pow n) hq hu he
  exact ⟨n, hn, C, hC⟩

/-- Off a proper closed subset, the values of a generically regular function have absolute
logarithmic height bounded by a positive integer multiple of the height of a big line bundle
plus a constant. -/
lemma eval_big [IsIntegral X] (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (hL : Big L) {r : Raw X} (hr : RegAt X (genericPoint X) r) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : pt X F),
        x.support ∉ Z → NumberField.absLogHeight₁ (x.eval r) ≤ n * h x.support + C := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, hn, p, hp, hp0, hratio⟩ :=
    ((eventually_gt_atTop 0).and (hL.eventually_ratios 1 (Set.finite_singleton (atGen X r)))).exists
  obtain ⟨q, hq, he⟩ := hratio (atGen X r) (Set.mem_singleton _)
  rw [mul_one] at hp hq
  obtain ⟨U, hU, hreg⟩ := hr.exists_regOn
  let V := U ⊓ unitOpen X p
  have hg : genericPoint X ∈ V :=
    ⟨hU, hp.mem_unitOpen.mpr (isUnit_iff_ne_zero.mpr hp0)⟩
  have eqOn (x : X) (hx : x ∈ V) : q x = (p * r) x := by
    apply AbcDConjecture.AlgebraicGeometry.Scheme.toFn_injective X x
    have hpr : (L ^ n).RegAt x (p * r) :=
      mul_comm r p ▸ (hp x).left_mul' (hreg x hx.1)
    rw [(hq x).toFn, hpr.toFn, map_mul, he, mul_comm (atGen X p)]
  obtain ⟨C, hC⟩ := (hh.pow n).eval_ratio S π hp hq (fun _ hx => hx.2) eqOn
  refine ⟨_, V.isOpen.isClosed_compl, ?_, n, hn, C, fun x hx => hC x (not_not.mp hx)⟩
  intro e
  exact e.ge (Set.mem_univ (genericPoint X)) hg

variable {F : Type} [Field F] [NumberField F]

private lemma northcott_on (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {p : Raw X} (hp : L.Reg p) (ha : IsAffineOpen (unitOpen X p)) (C : ℝ) :
    {x : pt X F | x.support ∈ unitOpen X p ∧ h x.support ≤ C}.Finite := by
  obtain ⟨c, he⟩ := AChart.exists_chart π ha
  have hr (i : c.I) : RegOn X (unitOpen X p) (c.z i) := he ▸ c.reg i
  choose n _ B hB using fun i => hh.eval_unitOpen S π hp (hr i)
  let read (x : pt X F) := ((AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt π x).toRingHom, c.ev x)
  have : Finite (K →+* F) := Finite.of_injective _ (RingHom.equivRatAlgHom K F).injective
  refine Set.Finite.of_finite_image (f := read) ?_ ?_
  · refine (Set.finite_univ.prod (Set.Finite.pi' fun i =>
      NumberField.finite_setOfPred_logHeight₁_le F
        ((n i * C + B i) * Module.finrank ℚ F))).subset ?_
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    refine ⟨Set.mem_univ _, fun i => ?_⟩
    have hb : NumberField.absLogHeight₁ (c.ev x i) ≤ n i * C + B i :=
      (hB i x hx).trans (add_le_add (mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg _)) le_rfl)
    rw [height_eq] at hb
    exact (div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)).mp hb
  · rintro x ⟨hx, _⟩ y ⟨hy, _⟩ e
    refine c.pt_ext (he.symm ▸ hx) (he.symm ▸ hy) ?_ (congrArg Prod.snd e)
    simpa only [read, Sp.pt_toRingHom] using congrArg (fun a => Sp.pt a.1) e

/-- On a proper scheme with an ample framed line bundle, only finitely many points over a
fixed number field have Weil height at most a given bound. -/
lemma northcott (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (ha : L.IsAmple) (C : ℝ) : {x : pt X F | h x.support ≤ C}.Finite := by
  obtain ⟨n, _, J, _, p, hp, ha⟩ := ha.exists_generates
  refine (Set.finite_iUnion fun i : J =>
    (hh.pow n).northcott_on S π (hp.reg i) (ha i) (n * C)).subset ?_
  intro x (hx : h x.support ≤ C)
  obtain ⟨i, hi⟩ := hp.exists_isUnit x.support
  exact Set.mem_iUnion.mpr ⟨i, (hp.reg i).mem_unitOpen.mpr hi,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)⟩

end AbcDConjecture.Vojta.Geometry.IsWeil
