/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Effective.AlgebraicCodeSpecification
public import AbcDConjecture.Transcendence.Eff.Core
public import AbcDConjecture.Transcendence.Eff.ExternalDefs
public import AbcDConjecture.Transcendence.Eff.GaloisSpec
public import AbcDConjecture.Vojta.Unbounded.Four.Algorithm.Computability
public import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Transcendence.Eff.External
import AbcDConjecture.Transcendence.Eff.ListOps
import AbcDConjecture.Transcendence.Eff.Search
import AbcDConjecture.Transcendence.Eff.Tactic
import AbcDConjecture.Transcendence.Effective.StandardCode

/-!
# Encoding the exceptional locus

A decision procedure for whether a finite list exhausts the exceptional curves gives a computable
complete list without a height bound.
-/

noncomputable section
namespace AbcDConjecture.Vojta.Unbounded.Four.Algorithm

open MvPolynomial AbcDConjecture.Transcendence AbcDConjecture.Transcendence.Effective

/-! ## Typed output predicates -/

local notation "PQ" => MvPolynomial (Fin 2) ℚ
local notation "PK" => MvPolynomial (Fin 2) qbar

private def valid (z : ComplexCode) : Prop :=
  (∀ y, z.1.describes y ↔ y = (decodeAlg z.1 : ℝ)) ∧
  (∀ y, z.2.describes y ↔ y = (decodeAlg z.2 : ℝ))

private lemma encode_complex (norm : AlgNormalization) :
    Can (INPUT x : qbar, FIND z, decodeComplex z = x ∧ valid z) := by
  obtain ⟨f, cf, hf⟩ := norm.normalize
  have : Eff f := eff_iff_computable.mpr cf
  eff_intro (x, hx)
  eff_obtain z hz := hx
  eff_use (f z.1, f z.2)
  · eff
  constructor
  · simp only [decodeComplex, (hf _).1]
    exact Subtype.ext hz
  · simp [valid, (hf _).1, (hf _).2]

private lemma encode_list (norm : AlgNormalization) :
    Can (INPUT ps : List PK, FIND ls : List (PolyCode ComplexCode),
      ls.map (decodePoly decodeComplex 2) = ps ∧
      ∀ l ∈ ls, ∀ t ∈ l, valid t.2 ∧ ∀ i ∈ t.1, i < 2) := by
  eff_intro ps
  let R (p : PK) (l : PolyCode ComplexCode) :=
    decodePoly decodeComplex 2 l = p ∧ ∀ t ∈ l, valid t.2 ∧ ∀ i ∈ t.1, i < 2
  eff_obtain ls h := can_list_choose PK (PolyCode ComplexCode) R ps
  · eff
  · eff_intro p _
    eff_apply can_encodePoly_good _ _ decodeComplex valid
    · eff_apply (encode_complex norm)
    · eff
  eff_use ls
  · eff
  constructor
  · symm
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]
    exact h.imp (fun _ _ r => r.1.symm)
  · intro l hl
    obtain ⟨p, _, hp⟩ := (match_of_forall₂ h).2 l hl
    exact hp.2

/-! ## Search -/

/-- The list contains exactly the exceptional equations at `c`. -/
@[expose] public def Exhausts (bad : ℝ → Set PK) (c : ℚ) (ps : List PK) : Prop :=
  ∀ p, p ∈ ps ↔ p ∈ bad c

private abbrev Accept (bad : ℝ → Set PK) (c : ℚ) (pair : PQ × List PK) : Prop :=
  map (algebraMap ℚ qbar) pair.1 = pair.2.prod ∧ Exhausts bad c pair.2 ∧ pair.2.Nodup

variable (bad : ℝ → Set PK)
variable (fin : ∀ c, 1 < c → (bad c).Finite)
variable (rat : ∀ c, 1 < c → ∃ q : PQ, map (algebraMap ℚ qbar) q = ∏ᶠ p ∈ bad c, p)

include fin rat

private lemma exists_pair (c : ℚ) (hc : 1 < c) : ∃ pair, Accept bad c pair := by
  have h : 1 < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨q, hq⟩ := rat c h
  let s := (fin c h).toFinset
  refine ⟨(q, s.toList), ?_, ?_, s.nodup_toList⟩
  · rw [hq, finprod_mem_eq_finite_toFinset_prod _ (fin c h)]
    exact (Finset.prod_toList s).symm
  · intro p
    exact Finset.mem_toList.trans (Set.Finite.mem_toFinset _)

private abbrev Output := PolyCode RatCode × List (PolyCode ComplexCode)

private def Good (bad : ℝ → Set PK) (c : RatCode) (out : Output) : Prop :=
  1 < decodeRat c →
  let q := decodePoly decodeRat 2 out.1
  let ps := out.2.map (decodePoly decodeComplex 2)
  map (algebraMap ℚ qbar) q = ps.prod ∧ Exhausts bad (decodeRat c) ps ∧ ps.Nodup ∧
  (∀ t ∈ out.1, ∀ i ∈ t.1, i < 2) ∧
  (∀ l ∈ out.2, ∀ t ∈ l, valid t.2 ∧ ∀ i ∈ t.1, i < 2)

/-- Search over lists using a checker for admissible inputs and uniqueness of the output codes. -/
public theorem canCompute_of_check [EnumQbar] (norm : AlgNormalization)
    (check : Can (INPUT c : ℚ, ALL _ : 1 < c, INPUT ps, getE (Exhausts bad c ps))) :
    CanCompute (AlgEquiv.refl : qbar ≃ₐ[ℚ] qbar) bad := by
  apply (can_iff_computable (Spec := Good bad)).mp
  eff_intro c
  eff_cases hc : 1 < decodeRat c
  · eff
  · eff_obtain pair h : FIND pair, Accept bad (decodeRat c) pair
    · eff_search
      · exact exists_pair bad fin rat _ hc
      · eff
      · eff_intro pair
        eff_apply can_semi_of_decide
        eff_have := check (decodeRat c) hc pair.2
        · eff
        · eff
        unfold Accept
        eff
    eff_obtain q hq := can_encodePoly_good RatCode ℚ decodeRat (fun _ => True) 2 pair.1
    · eff_intro r
      eff_use encodeRat r
      · eff
      · exact ⟨decodeRat_encodeRat r, trivial⟩
    · eff
    eff_obtain ls hls := (encode_list norm) pair.2
    · eff
    eff_use (q, ls)
    · eff
    intro _
    dsimp only
    rw [hq.1, hls.1]
    exact ⟨h.1, h.2.1, h.2.2, fun t ht => (hq.2 t ht).2, hls.2⟩
  · eff_use ([], [])
    · eff
    · intro h
      exact (hc h).elim

end AbcDConjecture.Vojta.Unbounded.Four.Algorithm
