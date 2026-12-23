/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Roots
import Mathlib.FieldTheory.Normal.Closure
import all AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct

/-!
# Galois action on ultraproducts

For an indexed family N of Galois number fields over base fields B, of bounded relative degree,
there's a finite group acting on the ultraproduct such that:

* every element acts by a sequence of conjugations;
* invariants come from the ultraproduct of base fields;
* likewise for intermediate invariants (fixed field of those g
  acting trivially on a given ultraproduct of intermediate fields).

The group is the image of the product of the component Galois groups. The fixed field of the
subgroup fixing an ultraproduct of intermediate fields is just that ultraproduct. `test_fixing`
detects failure of membership with a single compatible automorphism.

A uniform bound on the degrees of the original fields gives a uniform bound on the degrees of their
normal closures.
-/

namespace AbcDConjecture.Vojta.Unbounded.Transfer

open Filter Module AbcDConjecture.Vojta.Geometry

section Closure

open IntermediateField

variable (B F : Type) [Field B] [NumberField B] [Field F] [NumberField F] [Algebra B F]
local notation "Ω" => AlgebraicClosure B

private lemma bound_closure :
    finrank B (normalClosure B F Ω) ≤ finrank B F ^ finrank B F := by
  have hr (σ : F →ₐ[B] Ω) : finrank B σ.fieldRange = finrank B F :=
    (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq.symm
  have hi : normalClosure B F Ω =
      ⨆ σ ∈ Finset.univ, (σ : F →ₐ[B] Ω).fieldRange := by
    simp [normalClosure]
  rw [hi]
  simpa only [hr, Finset.prod_const, Finset.card_univ, AlgHom.card] using
    AbcDConjecture.Transcendence.Arith.finrank_iSup_le Finset.univ
      (fun σ : F →ₐ[B] Ω => σ.fieldRange)

/-- A Galois extension containing the given number field, with a uniform relative degree bound. -/
public structure Closure where
  N : Type
  [field : Field N]
  [nf : NumberField N]
  [alg : Algebra B N]
  [galois : IsGalois B N]
  emb : F →ₐ[B] N
  bound : finrank B N ≤ finrank B F ^ finrank B F

attribute [instance] Closure.field Closure.nf Closure.alg Closure.galois

/-- A normal closure gives such a bounded Galois extension. -/
public lemma exists_closure : Nonempty (Closure B F) := by
  let N := normalClosure B F Ω
  let σ : F →ₐ[B] Ω := IsAlgClosed.lift
  have : IsNormalClosure B F N :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hn : Normal B N := IsNormalClosure.normal (K := F)
  have := NumberField.of_module_finite B (↥N)
  exact ⟨{
    N := N
    galois := { to_normal := hn }
    emb :=
      (σ.codRestrict N.toSubalgebra (fun x => σ.fieldRange_le_normalClosure ⟨x, rfl⟩))
    bound := bound_closure B F
  }⟩

end Closure

variable {ι : Type} (u : Ultrafilter ι) (B N : ι → Type)
  [∀ i, Field (B i)] [∀ i, NumberField (B i)]
  [∀ i, Field (N i)] [∀ i, NumberField (N i)] [∀ i, Algebra (B i) (N i)]
local notation "U" => Ultrafield u N

/-- A finite group of componentwise conjugations on the ultraproduct. The fixed points of the
subgroup fixing an intermediate ultraproduct lie in that intermediate ultraproduct. -/
public structure Symmetry where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  [act : MulSemiringAction G U]
  rep : G → ∀ i, N i →ₐ[B i] N i
  smul_mk (g : G) (x) : g • (Ultrafield.mk x : U) = Ultrafield.mk (fun i => rep g i (x i))
  inv {F : ι → Type} [∀ i, Field (F i)] [∀ i, Algebra (B i) (F i)]
    (e : ∀ i, F i →ₐ[B i] N i)
    (x : U) :
    (∀ g : G, (∀ a : Ultrafield u F, g • Ultrafield.map (fun i => (e i).toRingHom) a =
        Ultrafield.map (fun i => (e i).toRingHom) a) → g • x = x) →
    x ∈ Set.range (Ultrafield.map (fun i => (e i).toRingHom))

attribute [instance] Symmetry.group Symmetry.fin Symmetry.act

noncomputable section

private abbrev galPi := ∀ i, N i ≃ₐ[B i] N i
local notation "P" => galPi B N

private def restrict : P →* ArithmeticJacobian.galPi N where
  toFun f i := (f i).restrictScalars ℚ
  map_one' := rfl
  map_mul' _ _ := rfl

private def hom : P →* (U ≃+* U) :=
  (ArithmeticJacobian.hom u N).comp (restrict B N)

private lemma hom_apply (f : P) (x) :
    hom u B N f (Ultrafield.mk x) = Ultrafield.mk (fun i => f i (x i)) :=
  ArithmeticJacobian.hom_apply u N (restrict B N f) x

local notation "Raw" => MonoidHom.range (hom u B N)

private lemma hom_congr {f g : P} (h : ∀ᶠ i in u, f i = g i) :
    hom u B N f = hom u B N g :=
  ArithmeticJacobian.hom_congr u N (h.mono fun _ => congrArg (AlgEquiv.restrictScalars ℚ))

variable [∀ i, IsGalois (B i) (N i)]

private lemma finite_range {r : ℕ} (hr : ∀ i, finrank (B i) (N i) ≤ r) : Finite Raw := by
  -- Representatives of `r + 1` distinct classes are pairwise distinct eventually
  -- along the stage ultrafilter.
  by_contra! h
  let a (k : Fin (r + 1)) : Raw := Infinite.natEmbedding _ k
  choose f hf using fun k => (a k).property
  have : ∀ᶠ i in u, Function.Injective (fun k => f k i) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases he : k = l
    · exact .of_forall fun _ _ => he
    have hn : ¬ ∀ᶠ i in u, f k i = f l i := by
      intro h
      have hm := hom_congr u B N h
      rw [hf, hf] at hm
      exact he (Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext hm)))
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hn
    exact hn.mono fun _ h e => False.elim (h e)
  obtain ⟨i, hi⟩ := this.exists
  have h := Nat.card_le_card_of_injective _ hi
  rw [IsGalois.card_aut_eq_finrank, Nat.card_fin] at h
  exact (Nat.not_succ_le_self _ (h.trans (hr i)))

private lemma test_fixing {b K F : Type} [Field b] [NumberField b] [Field K] [NumberField K]
    [Algebra b K] [IsGalois b K] [Field F] [Algebra b F] (e : F →ₐ[b] K) (x : K) :
    ∃ σ : K ≃ₐ[b] K, ∃ y, (∀ z, σ (e z) = e z) ∧ (σ x = x → e y = x) := by
  let T := e.fieldRange
  by_cases hx : x ∈ T
  · obtain ⟨y, hy⟩ := hx
    exact ⟨1, y, fun _ => rfl, fun _ => hy⟩
  rw [← IsGalois.fixedField_fixingSubgroup T] at hx
  change ¬ ∀ σ : T.fixingSubgroup, σ.val x = x at hx
  obtain ⟨σ, hσ⟩ := not_forall.mp hx
  exact ⟨σ, 0, fun z => (T.mem_fixingSubgroup_iff _).mp σ.property _ ⟨z, rfl⟩,
    fun h => False.elim (hσ h)⟩

/-- Bounded relative Galois degrees give a finite symmetry group on the ultraproduct. -/
public lemma exists_symmetry {r : ℕ} (hr : ∀ i, finrank (B i) (N i) ≤ r) :
    Nonempty (Symmetry u B N) := by
  have := finite_range u B N hr
  choose f hf using fun g : Raw => g.property
  refine ⟨{
    G := Raw
    fin := Fintype.ofFinite _
    rep := fun g i => (f g i).toAlgHom
    smul_mk := ?_
    inv := ?_
  }⟩
  · intro g x
    change g.val _ = _
    rw [← hf, hom_apply]
    rfl
  · intro F _ _ e x h
    obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
    choose σ y hσ hy using fun i => test_fixing (e i) (x i)
    have hx : hom u B N σ (Ultrafield.mk x) = Ultrafield.mk x := by
      refine h ⟨hom u B N σ, σ, rfl⟩ (fun a => ?_)
      change hom u B N σ _ = _
      obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective a
      rw [Ultrafield.map_mk, hom_apply]
      exact congrArg _ (funext fun i => hσ i (a i))
    rw [hom_apply, Ultrafield.mk_eq_mk] at hx
    refine ⟨Ultrafield.mk y, ?_⟩
    rw [Ultrafield.map_mk, Ultrafield.mk_eq_mk]
    exact hx.mono hy

end

end AbcDConjecture.Vojta.Unbounded.Transfer
