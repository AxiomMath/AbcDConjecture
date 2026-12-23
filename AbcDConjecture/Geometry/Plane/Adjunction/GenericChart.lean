/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Adjunction.ChartRatios
public import AbcDConjecture.Geometry.Plane.Adjunction.ChartStalk
public import AbcDConjecture.Geometry.Plane.Adjunction.Transition
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Derivation.Basic
import AbcDConjecture.Geometry.Plane.ChartDefs
import AbcDConjecture.Geometry.Plane.ChartPoints
import AbcDConjecture.Geometry.Plane.Surface
import AbcDConjecture.Geometry.Plane.SurfaceCharts
import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-! # Generic coordinate ratios on the signed hypersurface -/

public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open AbcDConjecture.Vojta.Geometry (spFn spFn_eq toFn_spOs)
open scoped BigOperators

namespace AbcDConjecture.Plane.Adjunction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] [CharZero K] (n : ℕ) (a : Fin 4 → Kˣ)

local notation "S" => signedSurface n a
local notation "π" => signedSurfaceToSpec n a

/-- All four standard charts meet: over the algebraic closure, the equation has a solution
with all four coordinates nonzero. -/
theorem chartOpens_common_point (hn : 0 < n) : ∃ p : S, ∀ i, p ∈ chartOpen n a i := by
  let L := AlgebraicClosure K
  let c (j : Fin 4) : L := if j = 3 then -3 else 1
  let b (j : Fin 4) : L := algebraMap K L (a j : K)
  have hb (j : Fin 4) : b j ≠ 0 := (map_ne_zero (algebraMap K L)).mpr (a j).ne_zero
  have hc (j : Fin 4) : c j ≠ 0 := by
    dsimp only [c]
    split_ifs <;> norm_num
  choose v hv using fun j => IsAlgClosed.exists_pow_nat_eq (c j / b j) hn
  have hvj (j : Fin 4) : v j ≠ 0 := by
    intro hj
    apply div_ne_zero (hc j) (hb j)
    rw [← hv j, hj, zero_pow hn.ne']
  have hv0 : v ≠ 0 := fun h => hvj 0 (congrFun h 0)
  have hs : ∑ j, b j * v j ^ n = 0 := by
    have ht (j : Fin 4) : b j * v j ^ n = c j := by
      rw [hv, mul_div_cancel₀ _ (hb j)]
    simp only [ht, Fin.sum_univ_four, c]
    norm_num
  obtain ⟨e, he⟩ := surface_charts_points (L := L) (canonicalChart n a)
    (canonicalChart_toSpec n a)
  let Q : Vojta.Pt π L := e.symm ⟨Projectivization.mk L v hv0, v, hv0, rfl, hs⟩
  have hrep : Projectivization.mk L v hv0 = (e Q).val := by simp [Q]
  let x : Spec (.of L) := IsLocalRing.closedPoint L
  refine ⟨Q.val x, fun i ↦ ?_⟩
  obtain ⟨f, _, hf⟩ := (he Q v hv0 hrep).2 i (hvj i)
  change Q.val x ∈ (↑(chartOpen n a i) : Set S)
  rw [← Scheme.Opens.range_ι]
  refine ⟨(chartSpecIso n a i).inv (Spec.map (CommRingCat.ofHom f.toRingHom) x), ?_⟩
  rw [hf, ← chartSpecIso_inv_comp n a i, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]

/-- Each standard chart of the signed hypersurface is nonempty. -/
theorem chartOpen_nonempty (hn : 0 < n) (i : Fin 4) : Nonempty (chartOpen n a i) := by
  obtain ⟨p, hp⟩ := chartOpens_common_point n a hn
  exact ⟨⟨p, hp i⟩⟩

variable [Fact (0 < n)] [IsIntegral (signedSurface n a)]

local notation "F" => Scheme.functionField (signedSurface n a)

local instance (i : Fin 4) : Nonempty (chartOpen n a i) :=
  chartOpen_nonempty n a (Fact.out : 0 < n) i

/-- The generic point belongs to every standard chart. -/
theorem genericPoint_mem_chartOpen (i : Fin 4) : genericPoint S ∈ chartOpen n a i := by
  exact ((genericPoint_spec S).mem_open_set_iff (chartOpen n a i).isOpen).mpr
    (by simpa using (chartOpen_nonempty n a (Fact.out : 0 < n) i))

/-- The generic germ of `Xⱼ/Xᵢ` on the `i`th standard chart. -/
@[expose] def genericCoordinate (i j : Fin 4) : F :=
  (S).germToFunctionField (chartOpen n a i) (chartCoordinate n a i j)

/-- At any point of the chart, passing the germ of the ratio to the function field gives
that same generic ratio. -/
theorem algebraMap_germ_chartCoordinate (i j : Fin 4) (p : S) (hp : p ∈ chartOpen n a i) :
    algebraMap ((S).presheaf.stalk p) F
        ((S).presheaf.germ (chartOpen n a i) p hp (chartCoordinate n a i j)) =
      genericCoordinate n a i j :=
  (S).algebraMap_germ_eq_germToFunctionField hp _

/-- The normalized coordinate in its own chart is one. -/
@[simp] theorem genericCoordinate_self (i : Fin 4) : genericCoordinate n a i i = 1 := by
  simp only [genericCoordinate, chartCoordinate_self, map_one]

/-- Multiplicative form of the transition between two generic coordinate tuples. -/
theorem genericCoordinate_mul (i h j : Fin 4) :
    genericCoordinate n a i j = genericCoordinate n a i h * genericCoordinate n a h j := by
  let U := chartOpen n a i
  let W := chartOpen n a h
  have hη : genericPoint S ∈ U ⊓ W :=
    ⟨genericPoint_mem_chartOpen n a i, genericPoint_mem_chartOpen n a h⟩
  have e := congrArg ((S).presheaf.germ (U ⊓ W) (genericPoint S) hη)
    (chartCoordinate_overlap n a i h j)
  dsimp only at e
  rw [map_mul, (S).presheaf.germ_res_apply, (S).presheaf.germ_res_apply,
    (S).presheaf.germ_res_apply] at e
  exact e

/-- No generic coordinate of the signed surface vanishes. -/
theorem genericCoordinate_ne_zero (i h : Fin 4) : genericCoordinate n a i h ≠ 0 := by
  have e := genericCoordinate_mul n a h i h
  rw [genericCoordinate_self] at e
  exact fun hz => one_ne_zero (by simpa only [hz, mul_zero] using e)

/-- Renormalizing at `h` divides every generic `i`-coordinate by the `h`-coordinate. -/
theorem genericCoordinate_transition (i h j : Fin 4) :
    genericCoordinate n a h j = genericCoordinate n a i j / genericCoordinate n a i h :=
  (eq_div_iff (genericCoordinate_ne_zero n a i h)).mpr
    ((mul_comm _ _).trans (genericCoordinate_mul n a i h j).symm)

/-- The local tuple from `ChartStalk` maps to the generic tuple at every point of the chart. -/
theorem algebraMap_chartCoordinateGerm (i : Fin 4) (p : S) (hp : p ∈ chartOpen n a i)
    (j : Fin 4) :
    algebraMap ((S).presheaf.stalk p) F (chartCoordinateGerm n a i p hp j) =
      genericCoordinate n a i j :=
  algebraMap_germ_chartCoordinate n a i j p hp

/-- The normalized generic coordinates satisfy the signed equation over the scalar map induced
by the structure morphism of the signed surface. -/
theorem genericCoordinate_equation (i : Fin 4) :
    letI := (spFn π).toAlgebra
    ∑ j, algebraMap K F (a j : K) * genericCoordinate n a i j ^ n = 0 := by
  let := (spFn π).toAlgebra
  obtain ⟨⟨p, hp⟩⟩ := chartOpen_nonempty n a (Fact.out : 0 < n) i
  have he := congrArg (algebraMap ((S).presheaf.stalk p) F)
    (chartCoordinateGerm_equation n a i p hp)
  simp only [map_sum, map_mul, map_pow, map_zero] at he
  rw [← he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toFn_spOs, algebraMap_chartCoordinateGerm]
  rfl

/-- The adjunction residues of the generic tuples have the degree-`n-4` transition. -/
theorem residueEval_genericCoordinate_transition (hn : 4 ≤ n) (i h : Fin 4) :
    letI := (spFn π).toAlgebra
    ∀ D E : Derivation K F F,
      residueEval n a h (genericCoordinate n a h) D E =
        genericCoordinate n a i h ^ (n - 4) * residueEval n a i (genericCoordinate n a i) D E := by
  let := (spFn π).toAlgebra
  intro D E
  have ht : genericCoordinate n a h = fun j ↦ genericCoordinate n a i j /
      genericCoordinate n a i h := funext (genericCoordinate_transition n a i h)
  rw [ht]
  exact residueEval_transition n hn a (genericCoordinate n a i) i h
    (genericCoordinate_self n a i) (genericCoordinate_ne_zero n a i h)
    (genericCoordinate_equation n a i) D E

end

end AbcDConjecture.Plane.Adjunction
