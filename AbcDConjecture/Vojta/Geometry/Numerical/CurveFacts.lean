/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Statements
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Numerical.CurveCutLengths
import AbcDConjecture.Vojta.Geometry.Numerical.CurveDegree
import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree

/-!
# Degree facts for module sheaves

A framed presentation identifies the vanishing multiplicities of a sheaf section with the local
lengths of its scalar coordinates and identifies the degree and numerical classes of the framed and
unframed lines.
-/

public section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open Comparison (isLine_iff_exists_representation raw coord raw_coord raw_reg raw_ne_zero)

variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
variable (π : X ⟶ Sp k) [IsProjective π]
include π

/-- The native degree rules on an integral projective curve. -/
theorem curveFacts [IsIntegral X] (hdim : topologicalKrullDim X = 1) : Vojta.CurveFacts X where
  finite M h s hs := by
    obtain ⟨_, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
    have he : vanishing (raw e s) = Vojta.mult M s :=
      funext fun x => vanishing_eq_mult_of_frame s (coord e) x (raw_coord e s x trivial)
    rw [← he]
    have hfin := finiteZeros π hdim.le (raw_reg e s) ((raw_ne_zero e s).mpr hs)
    exact ⟨hfin.length, hfin.finite, hfin.closed⟩
  degree_iff _ h d := by
    obtain ⟨_, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
    rw [Comparison.isDegree_iso e d, Comparison.degree_iso e]
    exact isDegree_iff π hdim
  section_deg _ h s hs := by
    obtain ⟨_, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
    rw [Comparison.degree_iso e, degree_eq_zeros π hdim (raw_reg e s) ((raw_ne_zero e s).mpr hs)]
    exact congrArg Int.ofNat (zeros_eq_vojta_zeros_of_frames s (coord e)
      fun x => raw_coord e s x trivial)
  tensor_deg _ _ h h' := by
    obtain ⟨L, r⟩ := isLine_iff_exists_representation.mp h
    obtain ⟨B, r'⟩ := isLine_iff_exists_representation.mp h'
    obtain ⟨i⟩ := r.mul r'
    obtain ⟨e⟩ := r
    obtain ⟨f⟩ := r'
    rw [Comparison.degree_iso i, Comparison.degree_iso e, Comparison.degree_iso f]
    exact degree_mul π hdim L B
  iso _ _ _ e := Comparison.degree_iso e

/-- Numerical classes of native line bundles add under tensor product. -/
theorem num (L M : X.Modules) (hL : Vojta.IsLine L) (hM : Vojta.IsLine M) :
    Vojta.numClass (Vojta.tensor L M) = Vojta.numClass L + Vojta.numClass M := by
  obtain ⟨A, r⟩ := isLine_iff_exists_representation.mp hL
  obtain ⟨B, r'⟩ := isLine_iff_exists_representation.mp hM
  obtain ⟨i⟩ := r.mul r'
  obtain ⟨e⟩ := r
  obtain ⟨f⟩ := r'
  rw [Comparison.numClass_iso i, Comparison.numClass_iso e, Comparison.numClass_iso f]
  exact numClass_mul π A B

end AbcDConjecture.Vojta.Geometry.Numerical
