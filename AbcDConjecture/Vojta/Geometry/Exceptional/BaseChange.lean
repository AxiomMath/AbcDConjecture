/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Sober
import Mathlib.Algebra.Algebra.Defs
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Generic points under algebraic base change

Incomparability for integral ring extensions implies that an integral scheme morphism cannot
identify distinct comparable points. In particular, the projection from the algebraic-closure
base change of a geometrically integral scheme has a singleton fibre over the generic point.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta

/-- Incomparability for an integral morphism: two points in the same fibre that are related by
specialization are equal. -/
theorem eq_of_specializes_of_isIntegralHom {X Y : Scheme} (f : Y ⟶ X) [IsIntegralHom f]
    {y z : Y} (hyz : y ⤳ z) (h : f y = f z) : y = z := by
  have hzTop : f z ∈ (⊤ : X.Opens) := trivial
  obtain ⟨U, hUa, hz, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    X.isBasis_affineOpens hzTop
  have hU : IsAffineOpen U := hUa
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have hzV : z ∈ V := hz
  have hyV : y ∈ V := hyz.mem_open V.isOpen hzV
  let p := hV.primeIdealOf ⟨y, hyV⟩
  let q := hV.primeIdealOf ⟨z, hzV⟩
  have hpq : p ≤ q := (PrimeSpectrum.le_iff_specializes p q).mpr <|
    hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp (by
      simpa only [p, q, hV.fromSpec_primeIdealOf] using hyz)
  let r := (f.app U).hom
  let : Algebra Γ(X, U) Γ(Y, V) := r.toAlgebra
  let : Algebra.IsIntegral Γ(X, U) Γ(Y, V) :=
    algebraMap_isIntegral_iff.mp (f.isIntegral_app U hU)
  have hcomap (x : Y) (hx : x ∈ V) :
      (hV.primeIdealOf ⟨x, hx⟩).comap r = hU.primeIdealOf ⟨f x, hx⟩ := by
    simpa only [r, V, Scheme.Hom.appLE_eq_app] using
      hU.comap_primeIdealOf_appLE U V hV le_rfl hx
  have heq : p.comap r = q.comap r := by
    rw [hcomap y hyV, hcomap z hzV]
    exact congrArg hU.primeIdealOf (Subtype.ext h)
  have hpq' : p = q := by
    by_contra hne
    have hlt := Ideal.IsIntegral.under_lt_under (R := Γ(X, U))
      ((PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr (lt_of_le_of_ne hpq hne))
    exact hlt.ne (congrArg PrimeSpectrum.asIdeal heq)
  simpa only [p, q, hV.fromSpec_primeIdealOf] using congrArg hV.fromSpec hpq'

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))

/-- The projection from the algebraic-closure base change is surjective. -/
theorem surjective_algebraicClosure_fst :
    Surjective (pullback.fst π (Spec.algebraMap k (AlgebraicClosure k))) := by
  let : Surjective (Spec.algebraMap k (AlgebraicClosure k)) :=
    (surjective_iff _).mpr (Algebra.IsIntegral.comap_surjective k (AlgebraicClosure k))
  infer_instance

end AbcDConjecture.Vojta
