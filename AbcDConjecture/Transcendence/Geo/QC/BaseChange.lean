/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Semilinear scalar extension

`IsBC σ f` means that `f` exhibits base change along the ring homomorphism `σ`. It does not require
a separate algebra structure or a prescribed smaller-ring module structure on the target.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open TensorProduct

universe u v w

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

/-- The function `f` exhibits base change along the ring hom `σ`. -/
structure IsBC (σ : R →+* S) (f : M → N) : Prop where
  exists_equiv : ∀ [Algebra R S], algebraMap R S = σ →
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ x, e (1 ⊗ₜ[R] x) = f x

namespace IsBC

variable {σ : R →+* S} {f : M → N}

section Algebra
variable [alg : Algebra R S]

theorem of_equiv (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ x, e (1 ⊗ₜ[R] x) = f x) :
    IsBC (algebraMap R S) f where
  exists_equiv := by
    intro alg' ha
    have : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
    subst alg'
    exact ⟨e, he⟩

variable [Module R N] [IsScalarTower R S N]

/-- Over a compatible scalar tower, a map semilinear along `algebraMap R S` is `R`-linear. -/
def restrictScalars (g : M →ₛₗ[algebraMap R S] N) : M →ₗ[R] N where
  toAddHom := g.toAddHom
  map_smul' r x := (g.map_smulₛₗ r x).trans (IsScalarTower.algebraMap_smul S r (g x))

@[simp] theorem restrictScalars_apply (g : M →ₛₗ[algebraMap R S] N) (x : M) :
    restrictScalars g x = g x := rfl

theorem isBaseChange {f : M →ₗ[R] N} (h : IsBC (algebraMap R S) f) :
    IsBaseChange S f := by
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  exact IsBaseChange.of_equiv e he

theorem of_isBaseChange {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    IsBC (algebraMap R S) f :=
  of_equiv h.equiv (fun x => (h.equiv_tmul _ _).trans (one_smul S (f x)))

theorem iff_isBaseChange (f : M →ₗ[R] N) :
    IsBC (algebraMap R S) f ↔ IsBaseChange S f :=
  ⟨isBaseChange, of_isBaseChange⟩

end Algebra

protected theorem map_add (h : IsBC σ f) (x y : M) : f (x + y) = f x + f y := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, ← he y, tmul_add, map_add]

protected theorem map_smul (h : IsBC σ f) (r : R) (x : M) :
    f (r • x) = σ r • f x := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul]
  rfl

/-- `f` as a semilinear map. -/
def linearMap (h : IsBC σ f) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul

@[simp] theorem linearMap_apply (h : IsBC σ f) (x : M) : h.linearMap x = f x := rfl

section Algebra
variable [Algebra R S]

/-- The canonical tensor-product equivalence for base change. -/
def equiv (h : IsBC (algebraMap R S) f) : S ⊗[R] M ≃ₗ[S] N :=
  letI := Module.compHom N (algebraMap R S)
  letI := IsScalarTower.of_compHom R S N
  (h.isBaseChange (f := restrictScalars h.linearMap)).equiv

@[simp] theorem equiv_tmul (h : IsBC (algebraMap R S) f) (s : S) (x : M) :
    h.equiv (s ⊗ₜ[R] x) = s • f x := rfl

theorem equiv_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv (1 ⊗ₜ[R] x) = f x := by simp

end Algebra

/-- Induct on elements of the target, writing them as sums of `S`-multiples of `f x`. -/
@[elab_as_elim]
theorem induction (h : IsBC σ f) (motive : N → Prop)
    (smul : ∀ (s : S) x, motive (s • f x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (y : N) : motive y := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := IsScalarTower.of_compHom R S N
  exact IsTensorProduct.inductionOn (h.isBaseChange (f := restrictScalars h.linearMap)) y smul add

theorem span_range (h : IsBC σ f) :
    Submodule.span S (Set.range f) = ⊤ := by
  refine top_unique (fun y hy => ?_)
  clear hy
  induction y using h.induction with
  | smul s x => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add _ _ hu hv => exact Submodule.add_mem _ hu hv

theorem ext {P : Type*} [AddCommMonoid P] [Module T P]
    {τ : S →+* T} (h : IsBC σ f) {u v : N →ₛₗ[τ] P}
    (hEq : ∀ x, u (f x) = v (f x)) : u = v := by
  ext y
  induction y using h.induction with
  | smul => rw [u.map_smulₛₗ, v.map_smulₛₗ, hEq]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh]

section Lift
variable {P : Type*} [AddCommMonoid P] [Module S P]

/-- Universal property: extend a semilinear map to a linear one. -/
def lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  letI := Module.compHom P σ
  letI := IsScalarTower.of_compHom R S N
  letI := IsScalarTower.of_compHom R S P
  (h.isBaseChange (f := restrictScalars h.linearMap)).lift (restrictScalars g)

@[simp] theorem lift_apply (h : IsBC σ f) (g : M →ₛₗ[σ] P) (x : M) :
    h.lift g (f x) = g x := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := Module.compHom P σ
  let := IsScalarTower.of_compHom R S N
  let := IsScalarTower.of_compHom R S P
  exact (h.isBaseChange (f := restrictScalars h.linearMap)).lift_eq (restrictScalars g) x

theorem exists_lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    ∃ u : N →ₗ[S] P, ∀ x, u (f x) = g x :=
  ⟨h.lift g, h.lift_apply g⟩

end Lift

section LiftSemi
variable {P : Type*} [AddCommMonoid P] [Module T P]

/-- Universal property for semilinear lifts, allowing a module over a third ring. -/
def liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) : N →ₛₗ[τ] P :=
  letI := Module.compHom P τ
  let g' : M →ₛₗ[σ] P := ⟨g.toAddHom, g.map_smulₛₗ⟩
  let u := h.lift g'
  ⟨u.toAddHom, u.map_smulₛₗ⟩

@[simp] theorem liftₛₗ_apply (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) (x : M) :
    h.liftₛₗ τ g (f x) = g x := by
  let := Module.compHom P τ
  exact h.lift_apply (⟨g.toAddHom, g.map_smulₛₗ⟩ : M →ₛₗ[σ] P) x

theorem exists_liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) :
    ∃ u : N →ₛₗ[τ] P, ∀ x, u (f x) = g x :=
  ⟨h.liftₛₗ τ g, h.liftₛₗ_apply τ g⟩

end LiftSemi

/-- Check base change by the universal property against all S-modules in
a sufficiently large universe. -/
theorem of_lift_unique {S : Type u} [CommSemiring S] {σ : R →+* S}
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module S N] (f : M →ₛₗ[σ] N)
    (h : ∀ (P : Type (max u v w)) [AddCommMonoid P] [Module S P] (g : M →ₛₗ[σ] P),
      ∃! u : N →ₗ[S] P, ∀ x, u (f x) = g x) :
    IsBC σ f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  change IsBC (algebraMap R S) (restrictScalars f)
  apply of_isBaseChange
  apply IsBaseChange.of_lift_unique
  intro P _ _ _ _ g
  let g' : M →ₛₗ[σ] P := ⟨g.toAddHom, fun r x =>
    (g.map_smul r x).trans (IsScalarTower.algebraMap_smul S _ _).symm⟩
  obtain ⟨u, hu, huniq⟩ := h P g'
  exact ⟨u, LinearMap.ext hu, fun _ e => huniq _ (DFunLike.congr_fun e)⟩

theorem congr {g : M → N} {τ : R →+* S} (h : IsBC σ f) (e : σ = τ)
    (he : ∀ x, f x = g x) : IsBC τ g := by
  rw [← e, ← funext he]
  exact h

section Comp
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {τ : S →+* T}

theorem comp_iff (hf : IsBC σ f) (g : N →ₛₗ[τ] P) :
    IsBC (τ.comp σ) (fun x => g (f x)) ↔ IsBC τ g := by
  let := σ.toAlgebra
  let := τ.toAlgebra
  let := (τ.comp σ).toAlgebra
  let := Module.compHom N σ
  let := Module.compHom P τ
  let := Module.compHom P (τ.comp σ)
  let := IsScalarTower.of_compHom R S N
  let := IsScalarTower.of_compHom S T P
  let := IsScalarTower.of_compHom R T P
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f' := restrictScalars hf.linearMap
  let g' := restrictScalars g
  exact (iff_isBaseChange ((g'.restrictScalars R).comp f')).trans
    ((IsBaseChange.comp_iff (hf.isBaseChange (f := f'))).trans (iff_isBaseChange g').symm)

theorem comp {g : N → P} (hg : IsBC τ g) (hf : IsBC σ f) :
    IsBC (τ.comp σ) (fun x => g (f x)) :=
  (hf.comp_iff hg.linearMap).mpr hg

theorem of_comp (hf : IsBC σ f) (g : N →ₛₗ[τ] P)
    (h : IsBC (τ.comp σ) (fun x => g (f x))) : IsBC τ g :=
  (hf.comp_iff g).mp h

end Comp

theorem ringHom (σ : R →+* S) : IsBC σ σ := by
  let := σ.toAlgebra
  exact of_isBaseChange (IsBaseChange.linearMap R S)

theorem tensor (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] :
    IsBC (algebraMap R S) (TensorProduct.mk R S M 1) :=
  of_isBaseChange (TensorProduct.isBaseChange R M S)

theorem surjective (h : IsBC σ f) (hσ : Function.Surjective σ) :
    Function.Surjective f := by
  intro y
  induction y using h.induction with
  | smul s x => obtain ⟨r, rfl⟩ := hσ s; exact ⟨_, h.map_smul r x⟩
  | add _ _ ih jh =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨y, rfl⟩ := jh
    exact ⟨_, h.map_add x y⟩

theorem bijective (h : IsBC σ f) (hσ : Function.Bijective σ) :
    Function.Bijective f := by
  let e := RingEquiv.ofBijective σ hσ
  let τ := e.symm.toRingHom
  let g : M →ₛₗ[τ.comp σ] M := ⟨⟨id, fun _ _ => rfl⟩, fun r x =>
    congrArg (· • x) (e.symm_apply_apply r).symm⟩
  obtain ⟨u, hu⟩ := h.exists_liftₛₗ τ g
  have hu' : Function.LeftInverse u f := hu
  exact ⟨hu'.injective, h.surjective hσ.2⟩

theorem of_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Surjective σ)
    (hf : Function.Bijective f) : IsBC σ f := by
  apply of_lift_unique
  intro P _ _ g
  let e := Equiv.ofBijective f hf
  let u : N → P := fun y => g (e.symm y)
  have hu (x : M) : u (f x) = g x := congrArg g (e.symm_apply_apply x)
  let U : N →ₗ[S] P := {
    toFun := u
    map_add' := by
      rintro x y
      obtain ⟨x, rfl⟩ := hf.2 x
      obtain ⟨y, rfl⟩ := hf.2 y
      rw [← map_add, hu, hu, hu, map_add]
    map_smul' := by
      intro s y
      obtain ⟨r, rfl⟩ := hσ s
      obtain ⟨x, rfl⟩ := hf.2 y
      change u (σ r • f x) = σ r • u (f x)
      rw [← f.map_smulₛₗ, hu, hu, g.map_smulₛₗ]
  }
  refine ⟨U, hu, fun v hv => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact (hv x).trans (hu x).symm

theorem iff_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Bijective σ) :
    IsBC σ f ↔ Function.Bijective f :=
  ⟨fun h => h.bijective hσ, of_bijective f hσ.2⟩

theorem iff_bijective_id {P : Type*} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P) :
    IsBC (RingHom.id R) f ↔ Function.Bijective f :=
  iff_bijective _ Function.bijective_id

protected theorem id :
    IsBC (RingHom.id R) (fun x : M => x) :=
  (iff_bijective_id LinearMap.id).mpr Function.bijective_id

theorem of_linearEquiv {P : Type*} [AddCommMonoid P] [Module R P] (e : M ≃ₗ[R] P) :
    IsBC (RingHom.id R) e :=
  of_isBaseChange (IsBaseChange.ofEquiv e)

/-- Base change can be shown by comparison with another map exhibiting base change. -/
theorem iff_lift_bijective {P : Type*} [AddCommMonoid P] [Module S P]
    (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    IsBC σ g ↔ Function.Bijective (h.lift g) := by
  rw [← iff_bijective_id, ← h.comp_iff]
  simp

section LiftEquiv
variable {P : Type*} [AddCommMonoid P] [Module S P] {g : M → P}

/-- Two base changes along the same `σ` are canonically isomorphic. -/
def liftEquiv (h : IsBC σ f) (h' : IsBC σ g) : N ≃ₗ[S] P :=
  LinearEquiv.ofBijective _ ((h.iff_lift_bijective h'.linearMap).mp h')

@[simp] theorem liftEquiv_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    h.liftEquiv h' (f x) = g x :=
  h.lift_apply _ _

@[simp] theorem liftEquiv_symm_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    (h.liftEquiv h').symm (g x) = f x := by
  rw [← h.liftEquiv_apply h' x, LinearEquiv.symm_apply_apply]

end LiftEquiv

end IsBC

end AbcDConjecture.Transcendence
