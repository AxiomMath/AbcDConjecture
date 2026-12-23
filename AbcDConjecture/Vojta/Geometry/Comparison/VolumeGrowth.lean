/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Comparison.VolumeCriterion
public import AbcDConjecture.Vojta.Geometry.LineBundle.Volume
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Volume growth of sections of the realized line

Evaluation at the generic point identifies global sections with rational sections regular
everywhere. Comparing dimensions at each tensor power identifies the framed and sheaf notions of
bigness.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter
open AbcDConjecture.AlgebraicGeometry.Scheme (Line atGen)

namespace AbcDConjecture.Vojta.Geometry

open Bridge (sheaf trivialization)
open Comparison (sectionToRaw sectionsOver stalkOver)

variable {k : Type} [Field k] {X : Scheme.{0}}
variable (π : X ⟶ Spec (.of k)) (L : Line X)

/-- The powers of the framed line and its realized sheaf have the same section dimensions. -/
theorem h0_pow (n : ℕ) :
    h0 π (L ^ n) = Vojta.dimensionOfSections π (Vojta.tensorPow (sheaf L) n) :=
  Comparison.dimensionOfSections_iso π ((Comparison.represents_sheaf L).pow n).some.symm

variable [IsIntegral X]

/-- The generic value of a section in the frame of the realized line, as a linear map. -/
private def genericSectionLinear :
    letI := sectionsOver π (sheaf L)
    letI := (spFn π).toAlgebra
    Γ(sheaf L, ⊤) →ₗ[k] X.functionField := by
  letI := sectionsOver π (sheaf L)
  letI := (spFn π).toAlgebra
  let g := sectionToRaw π (trivialization L)
  have he (s : Γ(sheaf L, ⊤)) :
      atGen X (Line.sections L s).val = g s (genericPoint X) :=
    Line.sections_apply L s (genericPoint X)
  refine { toFun := fun s => atGen X (Line.sections L s).val
           map_add' := fun s t => ?_
           map_smul' := fun a s => ?_ }
  · simp only [he]
    let := stalkOver π
    exact congrFun (g.map_add s t) (genericPoint X)
  · simp only [he]
    change g (a • s) (genericPoint X) = spFn π a * g s (genericPoint X)
    rw [spFn, spOs_eq]
    let := stalkOver π
    exact congrFun (g.map_smul a s) (genericPoint X)

private lemma eqv :
    letI := sectionsOver π (sheaf L)
    letI := (spFn π).toAlgebra
    Nonempty (Γ(sheaf L, ⊤) ≃ₗ[k] Volume.sections π L) := by
  let := sectionsOver π (sheaf L)
  let := (spFn π).toAlgebra
  let f := Line.sections L
  let g := (genericSectionLinear π L).codRestrict (Volume.sections π L)
    (fun s => ⟨(f s).val, (f s).property, rfl⟩)
  refine ⟨LinearEquiv.ofBijective g ⟨fun {s t} e =>
    f.injective (Subtype.ext ((f s).property.eq_of_atGen_eq (f t).property
      (congrArg Subtype.val e))), ?_⟩⟩
  rintro ⟨_, u, hu, rfl⟩
  obtain ⟨s, e⟩ := f.surjective ⟨u, hu⟩
  refine ⟨s, Subtype.ext ?_⟩
  change atGen X (f s).val = atGen X u
  exact congrArg (atGen X) (congrArg Subtype.val e)

/-- Generic evaluation preserves the dimension of global sections. -/
theorem h0_eq_volume_h0 : h0 π L = Volume.h0 π L :=
  letI := sectionsOver π (sheaf L)
  letI := (spFn π).toAlgebra
  (eqv π L).some.finrank_eq

/-- The framed volume criterion, proved for the global sections of the realized sheaf. -/
theorem volumeSpec : VolumeSpec := by
  intro k _ _ X _ π _ L
  constructor
  · let := sectionsOver π (sheaf L)
    let := (spFn π).toAlgebra
    have := Volume.finite_sections π L
    exact Module.Finite.equiv (eqv π L).some.symm
  · rw [h0_eq_volume_h0, Volume.eff_iff π L]
  · refine ⟨_, Volume.coe_dim π, ?_, ?_⟩
    · simpa only [h0_eq_volume_h0] using Volume.big_iff_volume π L
    · simpa only [h0_eq_volume_h0] using Volume.volume_of_big π L

/-- A framed line is big if and only if its realized module sheaf is big. -/
theorem big_iff_big_sheaf [CharZero k] [IsProper π] : Big L ↔ Vojta.Big π (sheaf L) := by
  obtain ⟨d, hd, hg, _⟩ := (volumeSpec π L).growth
  refine hg.trans ?_
  simp only [h0_pow]
  constructor
  · exact fun h => ⟨d, hd.symm, h⟩
  · rintro ⟨d', hd', h⟩
    have e : d' = d := by exact_mod_cast hd'.symm.trans hd.symm
    simpa only [e] using h

end AbcDConjecture.Vojta.Geometry
