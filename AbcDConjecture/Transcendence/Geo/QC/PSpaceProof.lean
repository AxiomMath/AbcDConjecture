/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.QC.Cech
public import AbcDConjecture.Transcendence.Geo.QC.Cohom
public import AbcDConjecture.Transcendence.Geo.QC.LaurentCover
public import AbcDConjecture.Transcendence.Geo.QC.LineDuality
public import AbcDConjecture.Transcendence.Geo.QC.PSpace
public import AbcDConjecture.Transcendence.Geo.QC.Plane
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.AbCohom
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Topology.Sets.Opens
import AbcDConjecture.Transcendence.Geo.Cx.Basic
import AbcDConjecture.Transcendence.Geo.Proj.Polynomial
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.RelClasses
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Order

/-!
# Twist cohomology and duality

Proof of `PSpaceCohom` by the Laurent coefficient model. We identify
the section basis with polynomial monomials; via multiplication, the
negative-exponent basis of top cohomology pairs with the section basis
of the complementary twist, by the top residue coefficient calculation
and Čech naturality.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open AbcDConjecture TopologicalSpace Filter Topology Function

namespace QC
open CategoryTheory Limits _root_.AlgebraicGeometry
open Cech
open AbcDConjecture.AlgebraicGeometry (PSpace)

variable {ι : Type} [Fintype ι]

namespace Plane

attribute [local instance] scalar

variable (A : Type) [CommRing A]

section Polynomial
open MvPolynomial

variable (ι)

def weights (d : ℕ) : Set (ι →₀ ℕ) :=
  {e | Finsupp.weight (1 : ι → ℕ) e = d}

omit [Fintype ι] in
lemma homogeneous_weights (d : ℕ) :
    homogeneousSubmodule ι A d = restrictSupport A (weights ι d) := by
  ext p
  rw [mem_restrictSupport_iff]
  change p.IsHomogeneous d ↔ _
  simp [IsHomogeneous, IsWeightedHomogeneous, Set.subset_def, weights]

lemma weights_iff (d : ℕ) (e : ι →₀ ℕ) :
    e ∈ weights ι d ↔ ∑ i, e i = d := by
  simp [weights, Finsupp.weight_eq_sum]

def expStd (d : ℕ) (w : weights ι d) : Exp.StdIndex ι d :=
  ⟨⟨fun i => w.val i, by exact_mod_cast (weights_iff ..).mp w.prop⟩, Exp.std (fun _ => by simp)⟩

lemma expStd_bijective (d : ℕ) : Bijective (expStd ι d) := by
  constructor
  · intro a b h
    apply Subtype.ext
    ext i
    exact Int.ofNat_inj.mp (congrArg (fun e => e.val.val i) h)
  · intro e
    let w : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (e.val i).toNat)
    have hw (i) : (w i : ℤ) = e.val i :=
      Int.toNat_of_nonneg (e.prop.nn_of (by simp) i)
    have hd : (∑ i, (w i : ℤ)) = d := by simp_rw [hw]; exact e.val.sum
    exact ⟨⟨w,(weights_iff ..).mpr (by exact_mod_cast hd)⟩,
      Subtype.ext (Exp.ext (funext hw))⟩

def polyMon (d : ℕ) (w : weights ι d) : homogeneousSubmodule ι A d :=
  ⟨monomial w.val 1, by
    rw [homogeneous_weights]
    exact (monomial_mem_restrictSupport ..).mpr (.inl w.prop)⟩

omit [Fintype ι] in
lemma polyMon_span (d : ℕ) : Submodule.span A (Set.range (polyMon ι A d)) = ⊤ := by
  apply Submodule.map_injective_of_injective (Submodule.subtype_injective _)
  rw [Submodule.map_span, Submodule.map_top,
    Submodule.range_subtype]
  conv_rhs => rw [homogeneous_weights, restrictSupport_eq_span]
  rw [← Set.range_comp]
  congr 1
  exact Set.range_domRestrict (fun x => monomial x (1 : A)) (weights ι d)

variable [Nonempty ι]

lemma polyMon_basis (d : ℕ) (w : weights ι d) :
    twistPoly A ι d (polyMon ι A d w) = (cover A ι d).stdBasis (expStd ι d w) := by
  let L := cover A ι d
  apply fromGlobal_injective L.good.cover L.inj
  rw [L.std_restrict]
  ext x
  change PSpace.poly (monomial w.val (1 : A)) x =
    mon (fun i => coord A i x) (fun i => w.val i)
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
    Finset.prod_apply]
  simp [mon, coord]

omit [Fintype ι] in
lemma poly_bijective [Finite ι] (d : ℕ) : Bijective (twistPoly A ι d) := by
  let := Fintype.ofFinite ι
  let f : homogeneousSubmodule ι A d →ₗ[A] (sheaf A ι d).Sections := twistPoly A ι d
  let b := (cover A ι d).stdBasis
  have eq : ⇑f ∘ polyMon ι A d = ⇑b ∘ expStd ι d :=
    funext (polyMon_basis ι A d)
  change Bijective f
  constructor
  · apply LinearMap.injective_of_linearIndependent (polyMon_span ι A d)
    rw [eq]
    exact b.linearIndependent.comp _ (expStd_bijective ι d).1
  · rw [← LinearMap.range_eq_top, ← Submodule.map_top, ← polyMon_span,
      Submodule.map_span, ← Set.range_comp, eq, Set.range_comp,
      (expStd_bijective ι d).2.range_eq, Set.image_univ, b.span_eq]

end Polynomial

section Duality

private lemma dual_basis {I J V W : Type*} [Finite J] [DecidableEq J]
    [AddCommGroup V] [AddCommGroup W] [Module A V] [Module A W]
    (b : Module.Basis I A V) (c : Module.Basis J A W) (e : I ≃ J)
    (g : V →ₗ[A] Module.Dual A W)
    (h : ∀ i j, g (b i) (c j) = if j = e i then 1 else 0) :
    Bijective g := by
  have eq : g = (b.equiv c.dualBasis e).toLinearMap :=
    b.ext fun i => c.ext fun j => by
      rw [h, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.dualBasis_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
  rw [eq]
  exact LinearEquiv.bijective _

abbrev kdeg (ι : Type) : ℤ := -(Nat.card ι : ℤ)

variable (ι)

def minusOne : Exp.NegIndex ι (kdeg ι) :=
  ⟨⟨fun _ => -1, by simp [kdeg]⟩,fun _ => by simp⟩

variable [Nontrivial ι]

def complement (d : ℤ) : Exp.NegIndex ι d ≃ Exp.StdIndex ι (kdeg ι - d) where
  toFun i :=
    ⟨⟨fun k => -1 - i.val k, by simp [Finset.sum_sub_distrib, i.val.sum, kdeg]⟩,
      Exp.std fun k => sub_nonneg.mpr (by have := i.prop k; omega)⟩
  invFun j :=
    ⟨⟨fun k => -1 - j.val k, by simp [Finset.sum_sub_distrib, j.val.sum, kdeg]⟩,
      fun k => show -1 - j.val k < 0 by have := j.prop.nn k; omega⟩
  left_inv _ := Subtype.ext (Exp.ext (funext fun _ => sub_sub_cancel _ _))
  right_inv _ := Subtype.ext (Exp.ext (funext fun _ => sub_sub_cancel _ _))

variable [LinearOrder ι]

/-- Top residue coefficient at the all-(-1) monomial. -/
def trace : (twistLine A ι).Trace (planeSections A ι) (dim ι) (kdeg ι) :=
  (cover A ι (kdeg ι)).negBasis.coord (minusOne ι)

open Classical in
lemma trace_mono (e : Exp ι (kdeg ι)) :
    trace ι A ((good A _).residue (mono A e)) =
      if (minusOne ι).val = e then 1 else 0 := by
  exact ((cover A ι _).neg_repr (mono A e) (minusOne ι)).trans ((cover A ι _).coeff_mono e _)

variable {ι}

lemma mul_basis_residue (d b : ℤ) (e : Exp ι d) (j : Exp.StdIndex ι (b - d))
    (t : Exp ι b) (ht : t.val = j.val.val + e.val) :
    ((twistLine A ι).powMul d b ((cover A ι _).stdBasis j)).H (dim ι)
      ((good A d).residue (mono A e)) =
      (good A b).residue (mono A t) := by
  let y := (cover A ι _).stdBasis j
  let f := (twistLine A ι).powMul d b y
  have h := (good A d).residue_nat (good A b) f.ab.arrow (fun _ => le_rfl) (mono A e)
  rw [f.ab.arrow_H] at h
  refine h.trans (congrArg _ ?_)
  ext x hx
  change f x (raw A e.val x) = raw A t.val x
  have hy : y x () = raw A j.val.val x :=
    congrArg (fun s => s x hx) ((cover A ι _).std_restrict j)
  rw [ht, raw_add hx.down _ _ (by simp) (by simp)]
  exact (LineBundle.powMul_apply ..).trans (congrArg (· * raw A e.val x) hy)

variable (ι)

omit [LinearOrder ι] in
private lemma complement_iff (d : ℤ) (i : Exp.NegIndex ι d)
    (j : Exp.StdIndex ι (kdeg ι - d)) (t : Exp ι (kdeg ι))
    (ht : t.val = j.val.val + i.val.val) :
    (minusOne ι).val = t ↔ j = complement ι d i := by
  constructor
  · intro h
    refine Subtype.ext (Exp.ext (funext fun k => ?_))
    have hk := congrFun (ht.symm.trans (congrArg Exp.val h).symm) k
    change j.val k + i.val k = -1 at hk
    change j.val k = -1 - i.val k
    omega
  · rintro rfl
    refine Exp.ext (funext fun k => ?_)
    rw [ht]
    change -1 = (-1 - i.val k) + i.val k
    omega

open Classical in
private lemma dualizing_entry (d : ℤ) (i : Exp.NegIndex ι d)
    (j : Exp.StdIndex ι (kdeg ι - d)) :
    (twistLine A ι).powDual (planeSections A ι) (dim ι) (kdeg ι) (trace ι A) d
      ((cover A ι d).negBasis i) ((cover A ι (kdeg ι - d)).stdBasis j) =
    if j = complement ι d i then 1 else 0 := by
  let t : Exp ι (kdeg ι) :=
    ⟨j.val.val + i.val.val, by simp [Finset.sum_add_distrib, j.val.sum, i.val.sum]⟩
  rw [LineBundle.powDual_apply, (cover A ι d).negBasis_apply]
  refine (congrArg (trace ι A) (mul_basis_residue A d (kdeg ι) i.val j t rfl)).trans ?_
  rw [trace_mono]
  exact if_congr (complement_iff ι d i j t rfl) rfl rfl

lemma dualizing :
    (twistLine A ι).IsDualizing (planeSections A ι) _ _ (trace ι A) := by
  classical
  intro d
  exact dual_basis A (cover A ι d).negBasis (cover A ι (kdeg ι - d)).stdBasis
    (complement ι d) _ (dualizing_entry ι A d)

omit [Fintype ι] in
lemma duality [Finite ι] :
    (twistLine A ι).HasDuality (planeSections A ι) (dim ι) (kdeg ι) := by
  let := Fintype.ofFinite ι
  exact ⟨_, dualizing ι A⟩

end Duality

end Plane

omit [Fintype ι] in
lemma Cech.Good.empty {X : Type} [TopologicalSpace X] {U : ι → Opens X}
    {F : AbSh (TopSite X)} (h : Good U F) [IsEmpty ι] (n : ℤ) :
    Subsingleton (F.H n) := by
  let := Fintype.ofFinite ι
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have : Subsingleton ((cech U F).E n) :=
    ⟨fun _ _ => Cech.ext fun _ ⟨i,_⟩ => (IsEmpty.false i).elim⟩
  exact (h.equiv n).surjective.subsingleton

namespace Plane

attribute [local instance] scalar

theorem twist_cohom (A ι : Type) [CommRing A] [Finite ι] : TwistCohom A ι := by
  let := Fintype.ofFinite ι
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  cases isEmpty_or_nonempty ι
  · have h0 : Nat.card ι = 0 := by simp
    exact {
      finite := fun d n => by
        change Module.Finite A ((sheaf A ι d).H n)
        have := (good A (ι := ι) d).empty n
        infer_instance
      vanish := fun d n _ _ => (good A d).empty n
      poly := by omega
      duality := by omega }
  exact {
    finite := fun d n => (cover A ι d).finite n
    vanish := fun d _ h₀ hn => (cover A ι d).vanish (h₀ Nat.card_pos) (hn Nat.card_pos)
    poly := fun _ => poly_bijective ι A
    duality := fun h => by
      let := Finite.one_lt_card_iff_nontrivial.mp h
      exact duality ι A }

end Plane

end QC
end AbcDConjecture.Transcendence
