/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Image
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length

/-!
# Local lengths and the degree of a zero divisor

The vanishing multiplicity of a raw stalk assignment is the length of the quotient by its value.
With finite lengths and finite support, a nonunit at any stalk forces the total zero count to be
positive.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open AlgebraicGeometry
open scoped ENat

open IsLocalRing in
/-- Over an algebraically closed field, a finite local algebra has length equal to its dimension. -/
theorem length_eq_local (k R : Type) [Field k] [IsAlgClosed k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Module.Finite k R] :
    Module.length R R = Module.finrank k R := by
  have : Module.Finite k (ResidueField R) := Module.Finite.trans R _
  have e : Module.length (ResidueField k) (ResidueField R) = 1 := by
    rw [← Module.length_eq_of_surjective (residue_surjective (R := k)),
      Module.length_eq_of_surjective (R := ResidueField R)
        IsAlgClosed.algebraMap_bijective_of_isIntegral.2,
      Module.length_eq_one]
  rw [← Module.length_eq_finrank, length_restrictScalars k R R, e, mul_one]

variable {X : Scheme.{0}}

/-- The order of vanishing at a stalk, measured by the quotient by the assigned element. -/
def vanishing (s : (x : X) → X.presheaf.stalk x) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) ((X.presheaf.stalk x : Type) ⧸ Ideal.span {s x})

/-- Total zero multiplicity; for a nonzero regular section on an integral projective curve,
this sums the finite stalk lengths over the finitely many zeros. -/
def zeros (s : (x : X) → X.presheaf.stalk x) : ℕ :=
  ∑ᶠ x, (vanishing s x).toNat

/-- The vanishing multiplicities are finite and supported on finitely many closed points. -/
structure FiniteZeros (s : (x : X) → X.presheaf.stalk x) : Prop where
  length (x : X) : vanishing s x < ⊤
  finite : (Function.support (vanishing s)).Finite
  closed (x : X) (hx : vanishing s x ≠ 0) : IsClosed {x}

variable {s : (x : X) → X.presheaf.stalk x}

theorem vanishing_eq_zero (x : X) : vanishing s x = 0 ↔ IsUnit (s x) := by
  rw [vanishing, ← nonpos_iff_eq_zero, ← not_lt, Module.length_pos_iff,
    Ideal.Quotient.nontrivial_iff, not_ne_iff, Ideal.span_singleton_eq_top]

theorem zeros_one : zeros (1 : (x : X) → X.presheaf.stalk x) = 0 := by
  have (x : X) : (vanishing 1 x).toNat = 0 := by
    rw [(vanishing_eq_zero x).mpr isUnit_one]
    rfl
  exact (finsum_congr this).trans (by simp)

theorem support_toNat :
    Function.support (fun x => (vanishing s x).toNat) ⊆ Function.support (vanishing s) :=
  fun _ hx hv => hx (congrArg ENat.toNat hv)

theorem FiniteZeros.pos (h : FiniteZeros s) (x : X) (hx : ¬ IsUnit (s x)) :
    0 < zeros s := by
  change 0 < ∑ᶠ x, (vanishing s x).toNat
  exact finsum_pos (fun _ => Nat.zero_le _)
    ⟨x, ENat.toNat_pos (mt (vanishing_eq_zero x).mp hx) (h.length x).ne⟩
    (h.finite.subset support_toNat)

/-- A stalk frame identifies the raw vanishing order with the multiplicity of the section. -/
theorem vanishing_eq_mult_of_frame {L : X.Modules} (t : Γ(L, ⊤))
    (e : Vojta.StalkCoordinates L) (x : X) (he : e x (L.presheaf.germ ⊤ x trivial t) = s x) :
    vanishing s x = Vojta.mult L t x := by
  let : Module (X.presheaf.stalk x) (L.presheaf.stalk x : Type) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) (M := L.val) x
  let R := X.presheaf.stalk x
  let P := Submodule.span (X.presheaf.stalk x) {L.presheaf.germ ⊤ x trivial t}
  let Q : Submodule R R := Ideal.span {s x}
  have hm : P.map (e x).toLinearMap = Q := by
    dsimp only [P]
    rw [LinearMap.map_span, Set.image_singleton]
    change Submodule.span R {e x (L.presheaf.germ ⊤ x trivial t)} = _
    rw [he, Ideal.submodule_span_eq]
  exact (Submodule.Quotient.equiv P Q (e x) hm).length_eq.symm

/-- The zero counts agree when the raw assignment gives the section in chosen stalk frames. -/
theorem zeros_eq_vojta_zeros_of_frames {L : X.Modules} (t : Γ(L, ⊤)) (e : Vojta.StalkCoordinates L)
    (he : ∀ x, e x (L.presheaf.germ ⊤ x trivial t) = s x) : zeros s = Vojta.zeros L t :=
  finsum_congr fun x => congrArg ENat.toNat (vanishing_eq_mult_of_frame t e x (he x))

end AbcDConjecture.Vojta.Geometry.Numerical
