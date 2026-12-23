/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Additional operations on exterior powers

The exterior power `⋀[R]^n M` is the degree-`n` piece of the exterior algebra. The universal wedge
of `n` vectors is `exteriorPower.ιMulti R n`.

Wedges of elements of a spanning family span the exterior power. Alternating maps lift uniquely to
linear maps out of it. Exterior powers are functorial in linear maps; degree zero is the
coefficient ring, degree one the original module, and the wedge product adds degrees.

These properties also give semilinear lifts and maps and transport by linear equivalences.
Multiplication with prescribed output degree `n` uses `a + b = n`.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence.Wedge

open exteriorPower (ιMulti)

variable {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {S : Type*} [CommRing S] {σ : R →+* S}
  {P : Type*} [AddCommGroup P] [Module S P]
  {Q : Type*} [AddCommGroup Q] [Module S Q]
  {a b n : ℕ}

/-- Semilinear maps out of an exterior power are determined by their values on generators. -/
lemma ext {f g : (⋀[R]^n M) →ₛₗ[σ] P}
    (h : ∀ v, f (ιMulti R n v) = g (ιMulti R n v)) : f = g :=
  LinearMap.ext_on_range (exteriorPower.ιMulti_span R n M) h

/-- The equivalence on exterior powers induced by a linear equivalence of modules. -/
def congr (n : ℕ) (e : M ≃ₗ[R] N) : (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

/-- The inverse equivalence on exterior powers is induced by the inverse module equivalence. -/
@[simp] lemma congr_symm (e : M ≃ₗ[R] N) : (congr n e).symm = congr n e.symm := rfl

/-- The linear map underlying the induced equivalence is `exteriorPower.map`. -/
@[simp] lemma congr_toLinearMap (e : M ≃ₗ[R] N) :
    (congr n e).toLinearMap = exteriorPower.map n e.toLinearMap := rfl

/-- The induced equivalence acts entrywise on generators. -/
@[simp] lemma congr_wedge (e : M ≃ₗ[R] N) (v : Fin n → M) :
    congr n e (ιMulti R n v) = ιMulti R n (e ∘ v) :=
  exteriorPower.map_apply_ιMulti _ _

/-- Lift an alternating map after precomposing each input with a semilinear map. -/
def liftComp (f : M →ₛₗ[σ] P) (g : P [⋀^Fin n]→ₗ[S] Q) : (⋀[R]^n M) →ₛₗ[σ] Q := by
  letI : Module R Q := Module.compHom Q σ
  let h : M [⋀^Fin n]→ₗ[R] Q :=
    { toFun v := g (f ∘ v)
      map_update_add' := by intros; simp [Function.comp_update, AlternatingMap.map_update_add]
      map_update_smul' := by
        intros
        rw [Function.comp_update, Function.comp_update, LinearMap.map_smulₛₗ,
          AlternatingMap.map_update_smul]
        rfl
      map_eq_zero_of_eq' v _ _ e ne := g.map_eq_zero_of_eq (f ∘ v) (congrArg f e) ne }
  let l := exteriorPower.alternatingMapLinearEquiv h
  exact { toFun := l, map_add' := l.map_add, map_smul' := l.map_smul }

/-- The semilinear lift evaluates on a generator by applying the alternating map to its images. -/
@[simp] lemma liftComp_wedge (f : M →ₛₗ[σ] P) (g : P [⋀^Fin n]→ₗ[S] Q) (v : Fin n → M) :
    liftComp f g (ιMulti R n v) = g (f ∘ v) := by
  let : Module R Q := Module.compHom Q σ
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- The semilinear map induced on exterior powers over the respective scalar rings. -/
def mapₛₗ (n : ℕ) (f : M →ₛₗ[σ] P) : (⋀[R]^n M) →ₛₗ[σ] (⋀[S]^n P) :=
  liftComp f (ιMulti S n)

/-- The induced semilinear map acts entrywise on generators. -/
@[simp] lemma mapₛₗ_wedge (f : M →ₛₗ[σ] P) (v : Fin n → M) :
    mapₛₗ n f (ιMulti R n v) = ιMulti S n (f ∘ v) :=
  liftComp_wedge ..

/-- Multiply in the exterior algebra and take the result in the specified degree. -/
def mul (h : a + b = n) : (⋀[R]^a M) →ₗ[R] (⋀[R]^b M) →ₗ[R] (⋀[R]^n M) :=
  h ▸ exteriorPower.wedge R M a b

/-- The product in prescribed degrees is the restriction of multiplication in the exterior algebra.
-/
@[simp] lemma coe_mul (h : a + b = n) (x : ⋀[R]^a M) (y : ⋀[R]^b M) :
    (mul h x y : ExteriorAlgebra R M) = (x : ExteriorAlgebra R M) * (y : ExteriorAlgebra R M) := by
  subst n
  rfl

/-- The product of generators is the generator for the concatenated tuple. -/
@[simp] lemma mul_wedge (h : a + b = n) (v : Fin a → M) (w : Fin b → M) :
    mul h (ιMulti R a v) (ιMulti R b w) = ιMulti R n (Fin.append v w ∘ Fin.cast h.symm) := by
  subst n
  apply Subtype.ext
  simpa using ExteriorAlgebra.ιMulti_mul_ιMulti (R := R) v w

/-- The degree-one element associated to a vector coerces to its image in the exterior algebra. -/
@[simp] lemma coe_oneEquiv_symm (x : M) :
    ((exteriorPower.oneEquiv R M).symm x : ExteriorAlgebra R M) = ExteriorAlgebra.ι R x := by
  rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.ιMulti_apply_coe]
  simp

end AbcDConjecture.Transcendence.Wedge
