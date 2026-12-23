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
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic

/-!
# Bounds for the geometric slope threshold

An effective Cartier representative of a positive power of the tensor quotient gives a rational
member of the slope set. Normalized functionals nonnegative on effective Cartier classes give upper
bounds. Knowing the rational effective ratios suffices to compare the extrema.
-/

open AlgebraicGeometry CategoryTheory Topology
open scoped NNReal

namespace AbcDConjecture.Vojta.Geometry.Numerical

variable {X : Scheme.{0}} {L H : X.Modules}

/-- Clearing denominators in `L - (a/b)H`: a positive multiple of `bL - aH`
is represented by the line bundle of an effective Cartier divisor. -/
public def SectionRatio (L H : X.Modules) (a b : ℕ) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (D : X.IdealSheafData) (E : X.Modules),
    IsEffectiveCartier D ∧ LineOf D E ∧
    Nonempty (tensor (tensorPow H (n * a)) E ≅ tensorPow L (n * b))

/-- Every nonempty interval strictly above a nonnegative real contains a ratio of naturals. -/
private theorem exists_nat_div_between {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∃ a b : ℕ, 0 < b ∧ r < (a : ℝ) / b ∧ (a : ℝ) / b < s := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hrs
  have hq₀ : (0 : ℝ) ≤ q := hr.trans hq.le
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq₀)
  have eq : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg hn]
  exact ⟨q.num.toNat, q.den, q.den_pos, eq ▸ hq, eq ▸ hq'⟩

/-- At a positive supremum, rational section witnesses at all smaller ratios are cofinal. -/
public theorem exists_sectionRatio_between {r : ℝ} (hr : r < sSup (slopes L H))
    (hpos : 0 < sSup (slopes L H))
    (hbelow : ∀ a b : ℕ, 0 < b → (a : ℝ) / b < sSup (slopes L H) → SectionRatio L H a b) :
    ∃ a b : ℕ, 0 < b ∧ SectionRatio L H a b ∧ r < (a : ℝ) / b ∧
      (a : ℝ) / b < sSup (slopes L H) := by
  obtain ⟨a, b, hb, hlo, hhi⟩ :=
    exists_nat_div_between (le_max_left 0 r) (max_lt hpos hr)
  exact ⟨a, b, hb, hbelow a b hb hhi, (le_max_right 0 r).trans_lt hlo, hhi⟩

section Samples

variable {k : Type} [Field k] {π : X ⟶ Spec (.of k)} {D : Set X}

/-- For a positive-dimensional integral pair of log general type, its own resolution
provides a sample as soon as the exceptional union is proper. -/
public theorem samples_nonempty_of_generalType [IsIntegral X] (hdim : 0 < topologicalKrullDim X)
    (hproper : exceptionalUnion π D ≠ Set.univ) (h : GeneralType π D) :
    (samples π D H).Nonempty := by
  obtain ⟨V, f, hf, _⟩ := h
  have hi : Tested π D (𝟙 X) := ⟨⟨inferInstance, inferInstance, hdim⟩, by simpa using hproper⟩
  have hf' : Resolution (𝟙 X ≫ π) ((𝟙 X) ⁻¹' D) f := by simpa using hf
  exact ⟨_, X, 𝟙 X, hi, V, f, hf', rfl⟩

end Samples

end AbcDConjecture.Vojta.Geometry.Numerical
