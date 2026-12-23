/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Descent.BigDifference
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Geometry.LineBundle.BaseChange
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Numerical.CurveDegree
import AbcDConjecture.Vojta.Geometry.Numerical.PositiveFunctionals
import AbcDConjecture.Vojta.Geometry.Numerical.RationalEffectivity
import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Closure
import Mathlib.Topology.Order.LeftRight

/-! # A rational effective margin on one geometric test -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

namespace AbcDConjecture.Vojta.Geometry.Descent

/-- Bigness at a real coefficient gives a strictly larger rational coefficient with an
actual effective multiple on the same variety, over the original field. -/
public theorem exists_qEff_margin {k : Type} [Field k]
    [CharZero k] {V : Scheme.{0}} (π : V ⟶ Spec (.of k)) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] {L A : Line V} (hA : Big A) {c : ℝ} (hc : 0 < c)
    (hbig : BigDifference π L A c) :
    ∃ a b : ℕ, 0 < b ∧ c < (a : ℝ) / b ∧ QEff (L ^ b / A ^ a) := by
  let α := Spec.algebraMap k (AlgebraicClosure k)
  let X := pullback π α
  let p : X ⟶ V := pullback.fst π α
  let q : X ⟶ Spec (.of (AlgebraicClosure k)) := pullback.snd π α
  let L' := lineMap p L
  let A' := lineMap p A
  let f (t : ℝ) := Numerical.lineClass L' - t • Numerical.lineClass A'
  let C : Set (numericalSpace X) := {x | x.val ∈ pseudoeff X}
  have hf : Continuous f := continuous_const.sub (continuous_id.smul continuous_const)
  have hopen : IsOpen (f ⁻¹' interior C) := isOpen_interior.preimage hf
  have hmem : c ∈ f ⁻¹' interior C := hbig
  obtain ⟨s, hcs, hs⟩ := Filter.Eventually.exists_gt
    (p := fun t => t ∈ f ⁻¹' interior C) (hopen.mem_nhds hmem)
  have hsC : f s ∈ C := interior_subset hs
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hcs
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr (show 0 ≤ r by
    exact_mod_cast (hc.trans hr).le))
  rw [Rat.cast_def, ha, Int.cast_natCast] at hr hr'
  let b := r.den
  have hb : 0 < b := r.den_pos
  refine ⟨a, b, hb, hr, ?_⟩
  have : IsProper π := IsProjective.isProper π
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated π
  have bc : IsPullback p q π α := IsPullback.of_hasPullback π α
  apply (qEff_baseChange_iff (σ := algebraMap k (AlgebraicClosure k)) _ bc).mp
  rw [map_div, map_pow, map_pow]
  change QEff (L' ^ b / A' ^ a)
  apply Big.qEff
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton q
  rcases subsingleton_or_nontrivial (↥X) with hX | hX
  · exact big_of_subsingleton _
  · have : IsProjective q := inferInstanceAs (IsProjective (pullback.snd π α))
    have : Smooth q := inferInstanceAs (Smooth (pullback.snd π α))
    by_contra hM
    obtain ⟨F, hone, hbad, hnn⟩ := Numerical.separator q (hA.baseChange bc) hM
    have hsF := hnn (f s) hsC
    change 0 ≤ F (Numerical.lineClass L' - s • Numerical.lineClass A') at hsF
    rw [map_sub, map_smul, hone, smul_eq_mul, mul_one, sub_nonneg] at hsF
    have heq : Numerical.lineClass (L' ^ b / A' ^ a) =
        (b : ℝ) • Numerical.lineClass L' - (a : ℝ) • Numerical.lineClass A' := by
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_smul, Numerical.coe_lineClass,
        Numerical.numClass_div q, Numerical.numClass_pow q, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [heq, map_sub, map_smul, map_smul, hone, smul_eq_mul, smul_eq_mul, mul_one, sub_nonpos,
      mul_comm] at hbad
    exact hr'.not_ge (hsF.trans ((le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr hbad))

end AbcDConjecture.Vojta.Geometry.Descent
