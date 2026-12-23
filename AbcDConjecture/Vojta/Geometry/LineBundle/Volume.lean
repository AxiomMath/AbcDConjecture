/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.LineBundle.Big
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.Residue
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Smooth.Dimension
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import AbcDConjecture.Vojta.Geometry.LineBundle.RationalFunctions
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionFieldExtension
import AbcDConjecture.Vojta.Geometry.Scheme.IntegralSaturation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.Data.Finsupp.Fintype
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.SetTheory.Cardinal.ToNat
import Mathlib.Topology.Sober

/-!
# Volume criterion for bigness

On a proper integral variety in characteristic zero, bigness is equivalent to a lower bound
of order `n ^ dim X` for the dimension of sections of the `n`th power, infinitely often.
For a big line bundle the same lower bound holds eventually after changing the constant.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter Module
open AbcDConjecture.Transcendence.LineBundle
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw RegAt atGen)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (spCoord spCoord_apply regAt_spCoord)
open scoped Pointwise

namespace AbcDConjecture.Vojta.Geometry.Volume

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
variable (π : X ⟶ Spec (.of K)) (L : Line X)

/-- Global sections, viewed in the function field using their generic values. -/
@[expose] public def sections :
    letI := (spFn π).toAlgebra; Submodule K X.functionField :=
  letI := (spFn π).toAlgebra
  { carrier := {a | ∃ s : Raw X, L.Reg s ∧ atGen X s = a}
    zero_mem' := ⟨_, reg_zero _, map_zero _⟩
    add_mem' := by
      rintro _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩
      exact ⟨_, hs.add ht, map_add ..⟩
    smul_mem' := by
      rintro c _ ⟨s, hs, rfl⟩
      refine ⟨spCoord π c * s, fun x ↦ (hs x).left_mul' (regAt_spCoord π c x), ?_⟩
      rw [Algebra.smul_def, map_mul]
      exact congrArg (· * atGen X s) (spCoord_apply π c (genericPoint X)) }

/-- The dimension of the space of global sections over the base field. -/
@[expose] public def h0 : ℕ :=
  letI := (spFn π).toAlgebra; finrank K (sections π L)

/-- Dimension as a natural number (finite on varieties). -/
@[expose] public def dim (X : Scheme.{0}) : ℕ :=
  ((topologicalKrullDim X).unbotD 0).toNat

variable [IsProper π]

include π in
/-- The natural number dimension agrees with the topological Krull dimension. -/
public lemma coe_dim : (dim X : WithBot ℕ∞) = topologicalKrullDim X := by
  let x := genericPoint X
  unfold dim
  rw [AbcDConjecture.AlgebraicGeometry.Scheme.dim_eq_height (x := x)
    (fun _ ↦ (genericPoint_spec X).specializes trivial)]
  exact_mod_cast ENat.natCast_toNat
    (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.height_lt_top π x).ne

private lemma trdeg :
    letI := (spFn π).toAlgebra; Algebra.trdeg K X.functionField = dim X := by
  let x := genericPoint X
  let r : X.functionField →+* X.residueField x := IsLocalRing.residue (X.presheaf.stalk x)
  have h : (dim X : ℕ∞) = Order.height x := by
    exact_mod_cast (coe_dim π).trans (AbcDConjecture.AlgebraicGeometry.Scheme.dim_eq_height
      (x := x) (fun _ ↦ (genericPoint_spec X).specializes trivial))
  open AbcDConjecture.AlgebraicGeometry in
  rw [Scheme.Hom.height_eq_trdeg π, show Scheme.ptRes X x = (Scheme.ptOs X x).map r from rfl,
    Scheme.pt.pt_map, Sp.toRingHom_map] at h
  change (dim X : ℕ∞) = AbcDConjecture.RingHom.trdegENat (r.comp (spFn π)) at h
  rw [AbcDConjecture.RingHom.trdegENat_comp_field,
    AbcDConjecture.RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective
      (R := X.presheaf.stalk x)), add_zero] at h
  exact Cardinal.toENat_eq_natCast.mp h.symm

private lemma frame_bound (V : ValuationSubring X.functionField)
    (x : AbcDConjecture.AlgebraicGeometry.Scheme.pt X V)
    (hx : Spec.algebraMap V X.functionField ≫ x.hom = X.fromSpecStalk (genericPoint X))
    {u : (Raw X)ˣ} (hu : L.RegAt x.support u.val)
    {n : ℕ} {s : Raw X} (hs : (L ^ n).Reg s) :
    ∃ z ∈ V, atGen X s = atGen X u.val ^ n * z := by
  let r : Raw X := ((u ^ n)⁻¹).val * s
  have h : (L ^ n).RegAt x.support (u ^ n).val := hu.pow n
  have hr : RegAt X x.support r := h.frame_iff'.mp (hs _)
  refine ⟨atGen X r, ?_, ?_⟩
  · have he : x.map (algebraMap V X.functionField) =
        AbcDConjecture.AlgebraicGeometry.Scheme.ptOs X (genericPoint X) :=
      AbcDConjecture.AlgebraicGeometry.Scheme.pt.ext hx
    have hv := x.eval_map_of_reg (algebraMap V X.functionField) r hr
    rw [he, AbcDConjecture.AlgebraicGeometry.Scheme.pt.eval_ptOs] at hv
    change r (genericPoint X) ∈ V
    rw [hv]
    exact (x.eval r).property
  · rw [← map_pow, ← map_mul]
    exact congrArg (atGen X) (Units.mul_inv_cancel_left (u ^ n) s).symm

variable [CharZero K]

private lemma box (f : X.functionField) :
    letI := (spFn π).toAlgebra
    ∃ W : Submodule K X.functionField, W.FG ∧
      ∀ n, ∀ a ∈ sections π (L ^ n), ∀ i ≤ n, a * f ^ i ∈ W ^ (n + 1) := by
  let := (spFn π).toAlgebra
  have := essFiniteType_spFn π
  have := QuasiCompact.compactSpace_of_compactSpace π
  choose u hu using exists_frame' L
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x ↦ {y | L.RegAt y (u x).val}) (fun x _ ↦ (hu x).eventually)
  let g (x : X) := atGen X (u x).val
  obtain ⟨W, hW, hb⟩ := saturation (K := K)
    ((s.finite_toSet.image g).union (s.finite_toSet.image (fun x ↦ g x * f)))
  refine ⟨W, hW, ?_⟩
  rintro n _ ⟨t, ht, rfl⟩ i hi
  apply hb
  intro V hV
  obtain ⟨p, hp⟩ := extends_ptFn π V hV
  let q : AbcDConjecture.AlgebraicGeometry.Scheme.pt X V := ⟨p⟩
  obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ q.support))
  obtain ⟨z, hz, he⟩ := frame_bound L V q hp hv ht
  change atGen X t = g x ^ n * z at he
  rw [he]
  by_cases h : f ∈ V
  · exact ⟨_, Or.inl ⟨x, hx, rfl⟩, _, mul_mem hz (pow_mem h i), mul_assoc ..⟩
  · have nz : f ≠ 0 := fun e ↦ h (by rw [e]; exact V.zero_mem)
    have hm := (V.mem_or_inv_mem f).resolve_left h
    refine ⟨_, Or.inr ⟨x, hx, rfl⟩, _, mul_mem hz (pow_mem hm (n - i)), ?_⟩
    rw [mul_pow, mul_mul_mul_comm _ (f ^ n), inv_pow,
      ← pow_sub₀ f nz (Nat.sub_le ..), Nat.sub_sub_self hi]

/-- The generic values of global sections form a finite-dimensional space. -/
public lemma finite_sections :
    letI := (spFn π).toAlgebra; Module.Finite K (sections π L) := by
  let := (spFn π).toAlgebra
  obtain ⟨W, hW, hw⟩ := box π L 0
  have := Module.Finite.iff_fg.mpr (hW.pow 2)
  have incl : sections π L ≤ W ^ 2 := by
    intro x hx
    simpa using hw 1 x (by simpa) 0 (by decide)
  exact Submodule.finiteDimensional_of_le incl

/-- Effectivity is equivalent to having positive-dimensional global sections. -/
public lemma eff_iff : Eff L ↔ 0 < h0 π L := by
  let := (spFn π).toAlgebra
  have := finite_sections π L
  rw [h0, eff_iff_atGen, finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  exact ⟨fun ⟨_, hs, h⟩ ↦ ⟨_, ⟨_, hs, rfl⟩, h⟩, fun ⟨_, ⟨_, hs, rfl⟩, h⟩ ↦ ⟨_, hs, h⟩⟩

private lemma mon_ind {R F ι : Type} [Field R] [Field F] [Algebra R F] [Fintype ι]
    {x : ι → F} (h : AlgebraicIndependent R x) :
    LinearIndependent R (fun a : ι → ℕ ↦ ∏ i, x i ^ a i) := by
  have := ((MvPolynomial.basisMonomials ι R).linearIndependent.map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr h)).comp
    Finsupp.equivFunOnFinite.symm Finsupp.equivFunOnFinite.symm.injective
  simpa [Function.comp_def, MvPolynomial.aeval_monomial, Finsupp.prod_fintype] using this

private lemma nonmax {f : X.functionField} (hf : Transcendental (ratioField L) f) :
    ∃ C : ℕ, ∀ n : ℕ, (n + 1) * h0 π (L ^ n) ≤ C * (n + 2) ^ dim X := by
  let := (spFn π).toAlgebra
  obtain ⟨W, hW, hw⟩ := box π L f
  obtain ⟨C, hC⟩ := growth hW (trdeg π).le
  refine ⟨C, fun n ↦ le_trans ?_ (hC (n + 1))⟩
  let U := sections π (L ^ n)
  have : Module.Finite K U := finite_sections ..
  have := Module.Finite.iff_fg.mpr (hW.pow (n + 1))
  let g : (Fin (n + 1) → U) →ₗ[K] ↥(W ^ (n + 1)) :=
    { toFun := fun a ↦ ⟨∑ i, (a i).val * f ^ i.val,
        sum_mem fun i _ ↦ hw _ _ (a i).property _ (Nat.le_of_lt_succ i.isLt)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Finset.smul_sum]) }
  rw [show (n + 1) * _ = finrank K (Fin (n + 1) → U) by
    rw [finrank_pi_fintype]; simp [h0, U]]
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  rw [injective_iff_map_eq_zero]
  intro a ha
  have eq : ∑ i, (a i).val * f ^ i.val = 0 := congrArg Subtype.val ha
  funext j
  apply Subtype.ext
  change (a j).val = 0
  by_contra nz
  let R := ratioField L
  have hi : LinearIndependent R (fun i : Fin (n + 1) ↦ f ^ i.val) := by
    have hind : AlgebraicIndependent R (fun _ : Unit ↦ f) :=
      algebraicIndependent_unique_type_iff.mpr hf
    simpa [Function.comp_def] using (mon_ind hind).comp
      (fun i : Fin (n + 1) ↦ fun _ ↦ i.val)
      (fun _ _ e ↦ Fin.ext (congrFun e ()))
  let b (i : Fin (n + 1)) : R := ⟨(a j).val⁻¹ * (a i).val, by
    obtain ⟨s, hs, es⟩ := (a j).property
    obtain ⟨t, ht, et⟩ := (a i).property
    exact ⟨n, s, t, hs, ht, by rwa [es],
      by rw [es, et, mul_right_comm, inv_mul_cancel₀ nz, one_mul]⟩⟩
  have h : ∑ i, b i • f ^ i.val = 0 := by
    change ∑ i, (a j).val⁻¹ * (a i).val * f ^ i.val = 0
    simp only [mul_assoc, ← Finset.mul_sum, eq, mul_zero]
  have hj : (a j).val⁻¹ * (a j).val = 0 :=
    congrArg Subtype.val (Fintype.linearIndependent_iff.mp hi b h j)
  exact mul_ne_zero (inv_ne_zero nz) nz hj

omit [CharZero K] in
private lemma lower (h : Big L) :
    letI := (spFn π).toAlgebra
    ∀ (x : Fin (dim X) → X.functionField),
      ∃ m > 0, ∀ n ≥ m, ∃ z : X.functionField, z ≠ 0 ∧
        ∀ a : Fin (dim X) → ℕ, (∀ i, a i ≤ n / m) →
          z * ∏ i, x i ^ a i ∈ sections π (L ^ n) := by
  let := (spFn π).toAlgebra
  intro x
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  let s (a : Fin (dim X) → Fin 2) := ∏ i, x i ^ (a i).val
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℕ)).and (h.eventually_ratios 1 (Set.finite_range s)))
  simp only [mul_one] at hm
  have mp := (hm m le_rfl).1
  refine ⟨m, mp, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < 2 * m
    · obtain ⟨t, -, hnz, ht⟩ := (hm n hn).2
      refine ⟨_, hnz, fun a ha ↦ ?_⟩
      have bd : n / m < 2 := (Nat.div_lt_iff_lt_mul mp).mpr hlt
      rw [mul_comm]
      exact ht _ ⟨fun i ↦ ⟨a i, lt_of_le_of_lt (ha i) bd⟩, rfl⟩
    · obtain ⟨z, nz, hz⟩ := ih (n - m) (by omega) (by omega)
      obtain ⟨w, nw, hw⟩ := ih m (by omega) le_rfl
      refine ⟨z * w, mul_ne_zero nz nw, fun a ha ↦ ?_⟩
      have div : n / m = (n - m) / m + 1 := by
        rw [← Nat.add_div_right _ mp, Nat.sub_add_cancel hn]
      obtain ⟨u, hu, eu⟩ :=
        hz (fun i ↦ a i - 1) (fun i ↦ Nat.sub_le_iff_le_add.mpr ((ha i).trans_eq div))
      obtain ⟨v, hv, ev⟩ := hw (fun i ↦ min (a i) 1)
        (fun i ↦ by rw [Nat.div_self mp]; omega)
      rw [← Nat.sub_add_cancel hn, pow_add]
      refine ⟨u * v, hu.mul hv, ?_⟩
      rw [map_mul, eu, ev, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← pow_add, show a i - 1 + min (a i) 1 = a i by omega]

/-- The section dimensions of powers of a big line bundle eventually grow at least as `n ^ dim X`,
up to a constant factor. -/
public theorem volume_of_big (h : Big L) :
    ∃ C : ℕ, ∀ᶠ n in atTop, n ^ dim X ≤ C * h0 π (L ^ n) := by
  let := (spFn π).toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K X.functionField
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hs.cardinalMk_eq_trdeg.trans (trdeg π))
  let x := Subtype.val ∘ e.symm
  have hx : AlgebraicIndependent K x := hs.1.comp _ e.symm.injective
  obtain ⟨m, mp, hm⟩ := lower π L h x
  refine ⟨m ^ dim X, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨z, nz, hz⟩ := hm n hn
  have := finite_sections π (L ^ n)
  let v (a : Fin (dim X) → Fin (n / m + 1)) : sections π (L ^ n) :=
    ⟨_, hz (fun i ↦ (a i).val) (fun i ↦ Nat.le_of_lt_succ (a i).isLt)⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp
      ((LinearMap.mulLeft K z⁻¹).comp (sections π (L ^ n)).subtype)
    change LinearIndependent K (fun a : Fin _ → Fin (n / m + 1) ↦
      z⁻¹ * (z * ∏ i, x i ^ (a i).val))
    simp only [inv_mul_cancel_left₀ nz]
    exact (mon_ind hx).comp (fun (a : Fin (dim X) → Fin (n / m + 1)) i ↦ (a i).val)
      (fun _ _ he ↦ funext fun i ↦ Fin.ext (congrFun he i))
  have hle := hv.fintype_card_le_finrank
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  refine le_trans ?_ (Nat.mul_le_mul_left _ hle)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left
    (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul mp).mp (by simp) |>.le) _

/-- A line bundle is big if and only if the lower bound of order `n ^ dim X` for the dimension of
sections of its powers holds infinitely often, up to a constant factor. -/
public theorem big_iff_volume :
    Big L ↔ ∃ C : ℕ, ∃ᶠ n in atTop, n ^ dim X ≤ C * h0 π (L ^ n) := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := volume_of_big π L h
    exact ⟨C, hC.frequently⟩
  · rintro ⟨C, h⟩
    have := QuasiCompact.compactSpace_of_compactSpace π
    have := quasiSeparatedSpace_of_quasiSeparated π
    rw [big_iff]
    constructor
    · obtain ⟨n, hn, hp⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
      exact ⟨n, hp, (eff_iff π _).mpr (Nat.pos_of_mul_pos_left
        (lt_of_lt_of_le (pow_pos hp _) hn))⟩
    · constructor
      intro f
      by_contra hf
      obtain ⟨B, hB⟩ := nonmax π L hf
      obtain ⟨n, hn, hp⟩ := (h.and_eventually
        (eventually_gt_atTop (C * (B * 3 ^ dim X)))).exists
      have hle : (n + 2) ^ dim X ≤ 3 ^ dim X * n ^ dim X := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      have bad := Nat.mul_le_mul_left (n + 1) hn
      rw [mul_left_comm (n + 1) C] at bad
      have h' := bad.trans (Nat.mul_le_mul_left _ ((hB n).trans (Nat.mul_le_mul_left _ hle)))
      rw [← mul_assoc B, ← mul_assoc C] at h'
      have := Nat.le_of_mul_le_mul_right h' (pow_pos (by omega) _)
      omega

end AbcDConjecture.Vojta.Geometry.Volume
