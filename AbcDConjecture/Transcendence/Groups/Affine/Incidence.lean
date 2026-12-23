/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Groups.Affine.Fiber
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import AbcDConjecture.Transcendence.Groups.Affine.CartierTest
import AbcDConjecture.Transcendence.Groups.Tangent.Radical
import AbcDConjecture.Transcendence.Shared.FieldDerivation
import Mathlib.RingTheory.FiniteStability

/-!
# Irreducibility of incidence varieties

If a dominant map of irreducible complex affine varieties, out of a
normal source, induces no integral extension in the coordinate ring,
its self-incidence (fiber square) is irreducible after shrinking to a
suitable open set of the domain (`Regular.exists_irreducible_fiberSquare`).
The function field extension is regular, so two independent copies of
the generic point can be amalgamated over the base with no relations.
The locus of this pair contains every component of the incidence
dominant under both projections.

For products in algebraic groups, failure of the regular-extension criterion can yield a nontrivial
isogeny by a rank-minimizing argument.
-/

noncomputable section

namespace AbcDConjecture.Transcendence.Groups

open Set TensorProduct Function

section Tensor

variable {K F E : Type*} [Field K] [Field F] [Algebra K F] [Field E] [Algebra K E]

private def rDeriv (D : Derivation K F F) : Derivation K (F ⊗[K] E) (F ⊗[K] E) where
  toLinearMap := D.toLinearMap.rTensor E
  map_one_eq_zero' := by simp [Algebra.TensorProduct.one_def]
  leibniz' := by
    intro x y
    induction x with
    | add _ _ hx hy => rw [add_mul,map_add,hx,hy,add_smul,map_add,smul_add]; abel
    | tmul a b =>
      induction y with
      | add _ _ hx hy => rw [mul_add,map_add,hx,hy,map_add,smul_add,add_smul]; abel
      | tmul c d =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, D.leibniz, add_tmul, mul_comm]

private lemma prime_sum [CharZero F]
    (halg : ∀ x : F, IsAlgebraic K x → ∃ c, algebraMap K F c = x)
    {p} (hp : p ∈ minimalPrimes (F ⊗[K] E))
    {ι : Type*} {b : ι → E} (hb : LinearIndependent K b)
    (s : Finset ι) (a : ι → F) (h : ∑ i ∈ s, a i ⊗ₜ[K] b i ∈ p) :
    ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert j s hj ih =>
    by_cases hz : a j = 0
    · rw [Finset.sum_insert hj, hz, zero_tmul, zero_add] at h
      rw [Finset.forall_mem_insert]
      exact ⟨hz,ih a h⟩
    exfalso
    let d i := (a j)⁻¹ * a i
    have dj : d j = 1 := inv_mul_cancel₀ hz
    have hd : ∑ i ∈ insert j s, d i ⊗ₜ[K] b i ∈ p := by
      simpa [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, d]
        using p.mul_mem_left ((a j)⁻¹ ⊗ₜ[K] 1) h
    have he (D : Derivation K F F) : ∀ i ∈ insert j s, D (d i) = 0 := by
      have hw := (rDeriv D).mapsTo_of_minimalPrime hp hd
      rw [map_sum] at hw
      rw [Finset.forall_mem_insert]
      refine ⟨by simp [dj], ih (fun i => D (d i)) ?_⟩
      simpa [Finset.sum_insert hj, rDeriv, dj] using hw
    choose! c hc using fun i (hi : i ∈ insert j s) =>
      halg (d i) (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun D => he D i hi)
    let r := ∑ i ∈ insert j s, c i • b i
    have hr : (1 : F) ⊗ₜ[K] r ∈ p := by
      convert hd using 1
      rw [tmul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hc i hi, ← smul_tmul, Algebra.smul_def, mul_one]
    have rz : r = 0 := by
      by_contra hr'
      apply hp.1.1.ne_top
      exact p.eq_top_of_isUnit_mem hr ((isUnit_iff_ne_zero.mpr hr').map
        Algebra.TensorProduct.includeRight)
    have hj' := Finset.mem_insert_self j s
    have hz := linearIndependent_iff'.mp hb _ _ rz j hj'
    rw [← hc j hj', hz, map_zero] at dj
    exact zero_ne_one dj

public lemma tensor_domain_of_regular [CharZero F]
    (halg : ∀ x : F, IsAlgebraic K x → ∃ c, algebraMap K F c = x) :
    IsDomain (F ⊗[K] E) := by
  obtain ⟨⟨p,hp⟩⟩ : Nonempty (minimalPrimes (F ⊗[K] E)) := Ideal.nonempty_minimalPrimes bot_ne_top
  suffices p = ⊥ by
    subst p
    exact @IsDomain.of_bot_isPrime _ _ hp.1.1
  refine le_bot_iff.mp fun x hx => ?_
  let b := Module.Free.chooseBasis K E
  let B := b.baseChange F
  let a := B.repr x
  have e : ∑ i ∈ a.support, a i ⊗ₜ[K] b i = x := by
    calc
      _ = ∑ i ∈ a.support, a i • B i := Finset.sum_congr rfl (fun i _ => by
        simp [B, smul_tmul'])
      _ = x := B.linearCombination_repr x
  have hz := prime_sum halg hp b.linearIndependent a.support a (e.symm ▸ hx)
  rw [← e, Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_tmul]]
  exact zero_mem _

end Tensor

section Amalgam

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [IsIntegrallyClosed A]

private lemma closed_fractions (R : Subalgebra ℂ A)
    (h : ∀ a : A, IsIntegral R a → a ∈ R)
    (K F : Type) [Field K] [Field F]
    [Algebra R K] [IsFractionRing R K] [Algebra A F] [IsFractionRing A F]
    [Algebra K F] [IsScalarTower R K F] (x : F)
    (hx : IsAlgebraic K x) :
    ∃ c : K, algebraMap K F c = x := by
  rw [← IsFractionRing.isAlgebraic_iff R, IsAlgebraic.iff_exists_smul_integral] at hx
  obtain ⟨r,hr,hi⟩ := hx
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hi.tower_top (A := A))
  let b : R := ⟨a, h a (isIntegral_algebraMap_iff.mp (ha.symm ▸ hi))⟩
  have hb : algebraMap R F b = algebraMap R F r * x := by
    rw [IsScalarTower.algebraMap_apply R A F b, ← Algebra.smul_def]
    exact ha
  have hr' : algebraMap R F r ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K F]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)
  refine ⟨(algebraMap R K r)⁻¹ * algebraMap R K b, ?_⟩
  rw [map_mul, map_inv₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    hb, inv_mul_cancel_left₀ hr']

private def Amalgam (R : Subalgebra ℂ A) : Prop :=
  ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℂ T) (_ : IsDomain T)
    (i j : A →ₐ[ℂ] T), (∀ a ∈ R, i a = j a) ∧
    ∀ {E : Type} [Field E] [Algebra ℂ E] (f g : A →ₐ[ℂ] E),
      Injective f → Injective g → (∀ a ∈ R, f a = g a) →
      ∃ u : T →ₐ[ℂ] E, u.comp i = f ∧ u.comp j = g

open Algebra.TensorProduct in
private lemma amalgam_of_fraction_field (R : Subalgebra ℂ A)
    (h : ∀ a : A, IsIntegral R a → a ∈ R)
    (K F : Type) [Field K] [Field F] [Algebra ℂ K] [Algebra ℂ F]
    [Algebra R K] [IsFractionRing R K] [Algebra A F] [IsFractionRing A F]
    [IsScalarTower ℂ A F] [Algebra K F] [IsScalarTower ℂ K F] [IsScalarTower R K F] :
    Amalgam R := by
  let T := F ⊗[K] F
  let i : F →ₐ[K] T := includeLeft
  let j : F →ₐ[K] T := includeRight
  let c := IsScalarTower.toAlgHom ℂ A F
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  refine ⟨T, inferInstance, inferInstance, tensor_domain_of_regular (closed_fractions R h K F),
    (i.restrictScalars ℂ).comp c, (j.restrictScalars ℂ).comp c, ?_, ?_⟩
  · intro a ha
    change i (algebraMap R F ⟨a,ha⟩) = j (algebraMap R F ⟨a,ha⟩)
    rw [IsScalarTower.algebraMap_apply R K F, i.commutes, j.commutes]
  intro E _ _ f g hf hg he
  let p : F →ₐ[ℂ] E := IsFractionRing.liftAlgHom hf
  let q : F →ₐ[ℂ] E := IsFractionRing.liftAlgHom hg
  have pf (a) : p (c a) = f a := IsFractionRing.lift_algebraMap hf a
  have qg (a) : q (c a) = g a := IsFractionRing.lift_algebraMap hg a
  let u := IsScalarTower.toAlgHom ℂ K F
  let := (p.comp u).toAlgebra
  have eqn : q.comp u = p.comp u := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    refine RingHom.ext fun a => ?_
    change q (algebraMap K F (algebraMap R K a)) = p (algebraMap K F (algebraMap R K a))
    rw [← IsScalarTower.algebraMap_apply]
    exact (qg a.val).trans ((he a.val a.property).symm.trans (pf a.val).symm)
  let l : F →ₐ[K] E := ⟨p.toRingHom, fun _ => rfl⟩
  let r : F →ₐ[K] E := ⟨q.toRingHom,DFunLike.congr_fun eqn⟩
  refine ⟨(Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)).restrictScalars ℂ,
    AlgHom.ext fun a => ?_, AlgHom.ext fun a => ?_⟩
  · refine (Algebra.TensorProduct.lift_tmul l r (fun _ _ => Commute.all _ _) (c a) 1).trans ?_
    rw [map_one,mul_one]
    exact pf a
  · refine (Algebra.TensorProduct.lift_tmul l r (fun _ _ => Commute.all _ _) 1 (c a)).trans ?_
    rw [map_one,one_mul]
    exact qg a

private lemma amalgam (R : Subalgebra ℂ A)
    (h : ∀ a : A, IsIntegral R a → a ∈ R) : Amalgam R := by
  let := FractionRing.liftAlgebra R (FractionRing A)
  exact amalgam_of_fraction_field R h (FractionRing R) (FractionRing A)

end Amalgam

variable {X Y : Type} [Preaffine X] [Preaffine Y] {f : X → Y}

open TestPoint in
private lemma incidence_witness [Affine X] [ZSeparated Y] [IsIntegrallyClosed (coords X)]
    (hf : Regular f) (hx : ZIrreducible (univ : Set X))
    (h : ∀ a : coords X, IsIntegral hf.pull.range a → a ∈ hf.pull.range) :
    ∃ s ⊆ {z : X × X | f z.1 = f z.2}, ZIrreducible s ∧
    ∀ t ⊆ {z : X × X | f z.1 = f z.2}, ZIrreducible t →
      zClosure (Prod.fst '' t) = univ → zClosure (Prod.snd '' t) = univ → t ⊆ s := by
  have := zIrreducible_univ_iff_isDomain.mp hx
  obtain ⟨T,_,_,_,i,j,he,hu⟩ := amalgam hf.pull.range h
  let p := pair (X := X) (Y := X) ⟨i⟩ ⟨j⟩
  refine ⟨zeroLocus (RingHom.ker p.hom), ?_, zIrreducible_zeroLocus (RingHom.ker_isPrime _), ?_⟩
  · intro z hz
    refine eq_of_coords (fun b => ?_)
    let a := hf.pull b
    apply sub_eq_zero.mp
    refine mem_zeroLocus.mp hz (regular_fst.pull a - regular_snd.pull a) ?_
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    change (TestPoint.map regular_fst p).hom a = (TestPoint.map regular_snd p).hom a
    rw [fst_pair, snd_pair]
    exact he a ⟨b,rfl⟩
  intro t ht hir hd hd'
  have := hir.isDomain
  let E := FractionRing (coords t)
  let c := IsScalarTower.toAlgHom ℂ (coords t) E
  have hc : Injective c := IsFractionRing.injective _ _
  let q : TestPoint (X × X) E := ⟨c.comp (coordsRestrict t)⟩
  have hi {r : X × X → X} (hr : Regular r) (hd : zClosure (r '' t) = univ) :
      Injective (TestPoint.map hr q).hom := by
    let hs : Regular (r ∘ (Subtype.val : t → _)) := hr.comp regular_subtype_val
    exact hc.comp (hs.injective_pull_iff.mpr (by simpa [range_comp]))
  obtain ⟨u,hu,hu'⟩ := hu _ _ (hi regular_fst hd) (hi regular_snd hd') (by
    rintro _ ⟨b,rfl⟩
    refine congrArg c (Subtype.ext (funext fun z => ?_))
    exact congrArg b.val (ht z.property))
  have e : post u p = q := by
    rw [post_pair]
    apply prod_ext
    · rw [fst_pair]; exact TestPoint.ext hu
    · rw [snd_pair]; exact TestPoint.ext hu'
  intro z hz
  refine mem_zeroLocus.mpr fun a ha => ?_
  have h : q.hom a = 0 := by
    rw [← e]
    change u (p.hom a) = 0
    rw [RingHom.mem_ker.mp ha,map_zero]
  have h' : coordsRestrict t a = 0 := (map_eq_zero_iff c hc).mp h
  exact congrArg (point (⟨z,hz⟩ : t)) h'

private lemma exists_avoid [Affine X] (hx : ZIrreducible (univ : Set X))
    (s : Set (X × X)) (r : X × X → X) :
    ∃ u, ZOpen u ∧ u.Nonempty ∧
      ∀ t ∈ zComponents s, ∀ z ∈ t, r z ∈ u → zClosure (r '' t) = univ := by
  let I := {t ∈ zComponents s | zClosure (r '' t) ≠ univ}
  have hfin : I.Finite := finite_zComponents.subset fun _ h => h.1
  let := hfin.fintype
  let B (i : I) := zClosure (r '' i.val)
  have hc (i : I) : ZClosed (B i) := zClosed_zClosure
  refine ⟨(⋃ i, B i)ᶜ,(zClosed_iUnion hc).compl, ?_, ?_⟩
  · rw [nonempty_compl]
    intro h
    obtain ⟨i,hi⟩ := hx.subset_iUnion hc h.ge
    exact i.property.2 (eq_univ_of_univ_subset hi)
  · intro t ht z hz hm
    by_contra h
    exact hm (mem_iUnion.mpr ⟨⟨t,ht,h⟩,subset_zClosure ⟨z,hz,rfl⟩⟩)

@[expose] public def fiberSquare (f : X → Y) (u : Set X) : Set (X × X) :=
  {z | f z.1 = f z.2} ∩ (u ×ˢ u)

public lemma Regular.exists_irreducible_fiberSquare
    [Affine X] [ZSeparated Y] [IsIntegrallyClosed (coords X)]
    (hf : Regular f) (hx : ZIrreducible (univ : Set X))
    (h : ∀ a : coords X, IsIntegral hf.pull.range a → a ∈ hf.pull.range) :
    ∃ u, ZOpen u ∧ u.Nonempty ∧ ZIrreducible (fiberSquare f u) := by
  obtain ⟨s,hs,hi,h⟩ := incidence_witness hf hx h
  let t := {z : X × X | f z.1 = f z.2}
  obtain ⟨u,hu,hun,hu'⟩ := exists_avoid hx t Prod.fst
  obtain ⟨v,hv,hvn,hv'⟩ := exists_avoid hx t Prod.snd
  obtain ⟨x,-,hm⟩ := hx.nonempty_inter hu hv (by simpa) (by simpa)
  refine ⟨u ∩ v, hu.inter hv, ⟨x,hm⟩, ?_⟩
  have e : fiberSquare f (u ∩ v) = s ∩ ((u ∩ v) ×ˢ (u ∩ v)) := by
    refine Subset.antisymm ?_ (inter_subset_inter_left _ hs)
    rintro z ⟨hz,hp⟩
    obtain ⟨c,hc,hcz⟩ := (sUnion_zComponents (s := t)).ge hz
    exact ⟨h c hc.subset hc.irreducible (hu' c hc z hcz hp.1.1)
      (hv' c hc z hcz hp.2.2) hcz,hp⟩
  rw [e]
  exact hi.inter ((hu.inter hv).prod (hu.inter hv)) (by rw [← e]; exact ⟨(x,x), rfl,hm,hm⟩)

@[expose] public section

variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
  [Algebra ℂ R] [Algebra ℂ B] [Algebra ℂ C]

/-- Relative integral closure, as a complex algebra. -/
def envelope (f : R →ₐ[ℂ] B) : Subalgebra ℂ B :=
  letI := f.toAlgebra
  (integralClosure R B).restrictScalars ℂ

end

end AbcDConjecture.Transcendence.Groups
