/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Data.Nat.Choose.Basic
import all AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Geometry.LogDet.SectionFrames
import AbcDConjecture.Geometry.LogDet.Divide
import AbcDConjecture.Geometry.LogDet.FieldCoordinates
import AbcDConjecture.Geometry.LogDet.LogAdjugate
import AbcDConjecture.Geometry.LogDet.RatioBasis
import AbcDConjecture.Geometry.LogDet.Weight
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The logarithmic determinant theorem -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators

namespace AbcDConjecture

local instance {V : Scheme.{0}} (L : V.Modules) (p : V) :
    Module (V.presheaf.stalk p) (L.presheaf.stalk p : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := V.presheaf) (M := L.val) p

private theorem subsum_iff_of_relations_eq {k J M N : Type*} [Field k] [Fintype J]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N] (x : J → M) (y : J → N)
    (h : LogDet.relations k x = LogDet.relations k y) (I : Finset J) :
    (∑ i ∈ I, x i) = 0 ↔ (∑ i ∈ I, y i) = 0 := by
  classical
  let c : J → k := fun i ↦ if i ∈ I then 1 else 0
  have eq : c ∈ LogDet.relations k x ↔ c ∈ LogDet.relations k y := by rw [h]
  simpa only [LogDet.relations, LinearMap.mem_ker, Fintype.linearCombination_apply,
    c, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem_eq] using eq

/-- Proposition 3.1.
A base-point-free zero sum of sections with generically finite coordinate map provides
an effective twist of a bounded positive power of the logarithmic canonical line. -/
theorem logarithmic_determinant {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k] {V : Scheme.{0}} [IsIntegral V] (π : V ⟶ Spec (.of k)) [Smooth π]
    (hp : Vojta.Projective π) (d : ℕ) (hd : 1 ≤ d) (hdim : topologicalKrullDim V = d)
    (Δ : V.IdealSheafData) (hΔ : Vojta.HasSimpleNormalCrossings Δ)
    (L : V.Modules) (hL : Vojta.IsLine L) (n : ℕ) (hn : 2 ≤ n)
    (s : Fin (n + 1) → Γ(L, ⊤)) (hne : ∀ i, s i ≠ 0) (hs : ∑ i, s i = 0)
    (hbase : ∀ p : V, ∃ i, Vojta.Generates L (s i) p trivial)
    (hboundary : ∀ (i : Fin (n + 1)) (p : V), p ∉ Δ.support → Vojta.Generates L (s i) p trivial)
    (hfield : letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
      letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
      ∃ r : Fin (n + 1) → V.functionField,
        (∀ i, L.presheaf.germ ⊤ (genericPoint V) trivial (s i) =
          r i • L.presheaf.germ ⊤ (genericPoint V) trivial (s 0)) ∧
        Algebra.trdeg k (IntermediateField.adjoin k (Set.range r)) = d)
    (hsub : NoVanishingSubsum Finset.univ s) :
    letI := Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
    let q := Module.finrank k (Submodule.span k (Set.range s))
    2 ≤ q ∧ q ≤ n ∧ ∃ T : ℕ, 1 ≤ T ∧ T ≤ q.choose 2 ∧
      ∃ Li : V.Modules, Vojta.IsLine Li ∧
        Nonempty (Vojta.tensor L Li ≅ SheafOfModules.unit V.ringCatSheaf) ∧
        ∃ t : Γ(Vojta.tensor (Vojta.tensorPow (Vojta.logCanonicalBundle π Δ) T) Li, ⊤), t ≠ 0 := by
  classical
  let i₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_two.trans_le (hn.trans (Nat.le_succ n))⟩
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let := LogDet.fieldScalars π
  let := LogDet.sectionScalars π L
  obtain ⟨r, hrg, htr⟩ := hfield
  obtain ⟨hql, hqu, hrank, hgen, I, hI⟩ :=
    LogDet.ratio_basis π hd hdim L hL s hne hs r hrg htr
  have hrne (i) : r i ≠ 0 := by
    intro e
    exact hgen i (by simpa only [e, zero_smul] using hrg i)
  obtain ⟨hrel, hdimr⟩ := hrank _ r (hgen i₀) hrg
  have hsum : ∑ i, r i = 0 := (subsum_iff_of_relations_eq r s hrel _).mpr hs
  have hsubr : NoVanishingSubsum Finset.univ r := fun J hJ hJ' h ↦
    hsub J hJ hJ' ((subsum_iff_of_relations_eq r s hrel _).mp h)
  obtain ⟨b, hb, hconst⟩ := LogDet.field_coordinates (r ∘ I) hI (fun i ↦ hrne (I i))
  let D (j : Fin d) := (b.coord j).compDer (KaehlerDifferential.D k V.functionField)
  obtain ⟨c, w, hc, hi, hf, hTl, hTu, _⟩ := LogDet.exists_adapted_rows r hrne hsum hsubr D
    (fun z h ↦ hconst z h) (hdimr.ge.trans' hql)
  refine ⟨hql, hqu, _, hTl, hTu.trans_eq (congrArg (fun q ↦ q.choose 2) hdimr), ?_⟩
  have : AlgebraicGeometry.IsProjective π := ⟨hp⟩
  have : IsProper π := AlgebraicGeometry.IsProjective.isProper π
  let m (p : V) := algebraMap (V.presheaf.stalk p) V.functionField
  have frameInfo (p : V) (e : LogDet.frameCoord L p) (i : Fin (n + 1)) :
      let z := e (L.presheaf.germ ⊤ p trivial (s i))
      LogDet.unitOff Δ p z ∧ z ≠ 0 ∧
      LogDet.genericValue L (s i) = m p z • LogDet.genericOfStalk L p (e.symm 1) := by
    dsimp only
    have eq := LogDet.generic_frame_smul p e (L.presheaf.germ ⊤ p trivial (s i))
    rw [LogDet.genericOfStalk_global_germ] at eq
    refine ⟨LogDet.unitOff_frameCoord hL (hboundary i) p e, ?_, eq⟩
    intro he
    exact hgen i (by simpa only [he, map_zero, zero_smul] using eq)
  have frameExists (p : V) : Nonempty (LogDet.frameCoord L p) := LogDet.exists_frameCoord hL p
  have ratios (i : Fin d) (p : V) : ∃ z w : V.presheaf.stalk p,
      LogDet.unitOff Δ p z ∧ LogDet.unitOff Δ p w ∧ z ≠ 0 ∧ w ≠ 0 ∧
      (r ∘ I) i = m p z / m p w := by
    let e := (frameExists p).some
    obtain ⟨hz, hzn, ez⟩ := frameInfo p e (I i)
    obtain ⟨hw, hwn, ew⟩ := frameInfo p e 0
    refine ⟨_, _, hz, hw, hzn, hwn, (eq_div_iff ?_).mpr ?_⟩
    · intro he
      exact hwn ((IsFractionRing.injective (V.presheaf.stalk p) V.functionField)
        (he.trans (map_zero _).symm))
    · have en : LogDet.genericOfStalk L p (e.symm 1) ≠ 0 := by
        intro he
        exact hgen 0 (by simpa only [he, smul_zero] using ew)
      exact (smul_left_injective V.functionField en) (by
        simpa only [Function.comp_apply, mul_smul, ← ew, ← ez] using (hrg (I i)).symm)
  obtain ⟨hA, _, θ, _, hθ, hloc⟩ := LogDet.log_adjugate π Δ hΔ (r ∘ I) b hI
    (fun i ↦ hrne (I i)) hb ratios
  apply LogDet.exists_section_of_minor π L _ hL hA s hne hbase _ hθ D r hrg _ c w hc hi hf
  intro p a e h he
  obtain ⟨_, _, hD⟩ := hloc p a
  have eh : m p (a ((Vojta.logCanonicalBundle π Δ).presheaf.germ ⊤ p trivial θ)) = h := by
    have eq := LogDet.generic_frame_smul p a ((Vojta.logCanonicalBundle π Δ).presheaf.germ ⊤ p
      trivial θ)
    rw [LogDet.genericOfStalk_global_germ] at eq
    exact smul_left_injective V.functionField (LogDet.generic_frame_ne_zero hA p a)
      (eq.symm.trans he)
  dsimp only
  intro j
  have hdj := hD j
  dsimp only at hdj
  rw [← eh]
  exact ⟨hdj.1, fun i z hz ↦ hdj.2 _ _ (frameInfo p e i).1 hz⟩

end AbcDConjecture
