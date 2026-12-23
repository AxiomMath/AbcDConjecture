/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.Numerical.PositiveFunctionals
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Transcendence.Geo.Proj.Ample
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
import AbcDConjecture.Vojta.Geometry.LineBundle.RationalFunctions
import AbcDConjecture.Vojta.Geometry.Numerical.ChernClasses
import AbcDConjecture.Vojta.Geometry.Numerical.ConeSeparation
import AbcDConjecture.Vojta.Geometry.Numerical.CurveDegree
import AbcDConjecture.Vojta.Geometry.Numerical.EffectiveSlopes
import AbcDConjecture.Vojta.Geometry.Numerical.MorseEstimate
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.Basic

/-!
# Rational effectivity below the pseudoeffective threshold

A non-big bundle and a big reference bundle admit a separator in the group of framed line bundles
ordered by rational effectivity. The separator vanishes on numerically trivial bundles, so it gives
a linear bound on the pseudoeffective slope set.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Additive
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)

namespace AbcDConjecture.Vojta.Geometry.Numerical

open Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
variable {H M : Line X}

/-- Separation in the group of line bundles, prior to passage to numerical classes. -/
private theorem additive_separator [Nontrivial X] (π : X ⟶ Spec (.of k)) [IsProper π]
    (hu : Big H) (hM : ¬ Big M) :
    ∃ d : Additive (Line X) →+ ℝ, d (ofMul H) = 1 ∧ d (ofMul M) ≤ 0 ∧
      ∀ L : Line X, QEff L → 0 ≤ d (ofMul L) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated π
  exact Separation.separate (fun a : Additive (Line X) => QEff a.toMul)
    qEff_one (fun h h' => h.mul h') (ofMul H) (ofMul M)
    (by
      intro a
      obtain ⟨n, he, _⟩ := (hu.eventually_eff_big a.toMul).exists
      refine ⟨-(n : ℤ), show QEff (a.toMul / H ^ (-(n : ℤ))) from ?_⟩
      rw [zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]
      exact he.qEff)
    (by
      intro z hz n h
      change QEff (M ^ n / H ^ z) at h
      rw [← Int.toNat_of_nonneg hz.le, zpow_natCast] at h
      have hb := (hu.pow (show 0 < z.toNat by omega)).mul_qEff h
      have hh : Big (M ^ n) := by simpa using hb
      cases n with
      | zero => exact not_big_one π (by simpa using hh)
      | succ n => exact hM (hh.of_pow (Nat.succ_pos n)))

omit [IsIntegral X] in
/-- A normalized functional that is nonnegative on the pseudoeffective cone bounds the slopes. -/
private theorem upper {L : Line X} (F : Vojta.numericalSpace X →ₗ[ℝ] ℝ)
    (hone : F (lineClass H) = 1)
    (hnonneg : ∀ x : Vojta.numericalSpace X,
      (x : Vojta.Curve X → ℝ) ∈ Vojta.pseudoeff X → 0 ≤ F x) :
    F (lineClass L) ∈ upperBounds (Vojta.slopes (sheaf L) (sheaf H)) := by
  intro t ht
  have hm : ((lineClass L - t • lineClass H : Vojta.numericalSpace X) : Vojta.Curve X → ℝ) ∈
      Vojta.pseudoeff X := by
    simpa only [Submodule.coe_sub, Submodule.coe_smul, coe_lineClass] using ht.2
  have h := hnonneg _ hm
  rwa [map_sub, map_smul, hone, smul_eq_mul, mul_one, sub_nonneg] at h

variable [IsAlgClosed k]
variable (π : X ⟶ Spec (.of k)) [IsProjective π] [Smooth π]
include π

/-- Twisting a very ample line by arbitrary integral powers of a numerically trivial line
bounds the functional uniformly on the cyclic group it generates. -/
private theorem zero_of_null (d : Additive (Line X) →+ ℝ)
    (hd : ∀ M : Line X, QEff M → 0 ≤ d (ofMul M))
    (L : Line X) (h : Vojta.numClass (sheaf L) = 0) : d (ofMul L) = 0 := by
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  have bound (z : ℤ) : z • d (ofMul L) ≤ d (ofMul A) := by
    rw [← map_zsmul, ← sub_nonneg, ← map_sub]
    exact hd (A / L ^ z) (qEff_of_numerical ha _ (by
      rw [numClass_div π, numClass_zpow π, h, smul_zero, sub_zero]))
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.mpr hneg) (d (ofMul A))
    apply hn.not_ge
    rw [smul_neg]
    simpa only [neg_zsmul, natCast_zsmul] using bound (-(n : ℤ))
  · obtain ⟨n, hn⟩ := exists_lt_nsmul hpos (d (ofMul A))
    exact hn.not_ge (by simpa only [natCast_zsmul] using bound (n : ℤ))

variable [CharZero k] [Nontrivial X]

/-- A non-big line bundle has a separating real linear functional on the native numerical
space, normalized at the big reference bundle and nonnegative on the pseudoeffective cone. -/
theorem separator (hu : Big H) (hM : ¬ Big M) :
    ∃ F : Vojta.numericalSpace X →ₗ[ℝ] ℝ, F (lineClass H) = 1 ∧ F (lineClass M) ≤ 0 ∧
      ∀ x : Vojta.numericalSpace X, (x : Vojta.Curve X → ℝ) ∈ Vojta.pseudoeff X → 0 ≤ F x := by
  have := IsProjective.isProper π
  have := NumericalDimension.finite_numericalSpace π
  obtain ⟨d, du, dm, hd⟩ := additive_separator π hu hM
  obtain ⟨F, hf⟩ := extends_linear (numClass_mul π) d (zero_of_null π d hd)
  refine ⟨F, by rwa [hf], by rwa [hf], fun _ hx => ?_⟩
  exact nonneg_of_pseudoeffective (fun L he => by rw [hf]; exact hd L he.qEff) hx

/-- With a big reference and one rationally effective slope, the native slope set has a
real supremum and every nonnegative rational strictly below it is rationally effective. -/
theorem goodThreshold {L : Line X} (hu : Big H) {a₀ b₀ : ℕ}
    (hb₀ : 0 < b₀) (h : QEff (L ^ b₀ / H ^ a₀)) :
    IsLUB (Vojta.slopes (sheaf L) (sheaf H)) (sSup (Vojta.slopes (sheaf L) (sheaf H))) ∧
    ∀ a b : ℕ, 0 < b → (a : ℝ) / b < sSup (Vojta.slopes (sheaf L) (sheaf H)) →
      QEff (L ^ b / H ^ a) := by
  have := IsProjective.isProper π
  have hlub : IsLUB (Vojta.slopes (sheaf L) (sheaf H))
      (sSup (Vojta.slopes (sheaf L) (sheaf H))) := by
    obtain ⟨F, hone, _, hnn⟩ := separator π hu (not_big_one π)
    exact isLUB_csSup ⟨_, mem_slopes π hb₀ h⟩ ⟨_, upper F hone hnn⟩
  refine ⟨hlub, fun a b hb ht => Big.qEff ?_⟩
  by_contra hM
  obtain ⟨F, hone, hbad, hnn⟩ := separator π hu hM
  have heq : lineClass (L ^ b / H ^ a) = (b : ℝ) • lineClass L - (a : ℝ) • lineClass H := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul, coe_lineClass, numClass_div π,
      numClass_pow π, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [heq, map_sub, map_smul, map_smul, hone, smul_eq_mul, smul_eq_mul, mul_one, sub_nonpos,
    mul_comm] at hbad
  exact ht.not_ge ((hlub.2 (upper F hone hnn)).trans ((le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr hbad))

end AbcDConjecture.Vojta.Geometry.Numerical
