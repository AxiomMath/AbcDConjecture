/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.Arithmetic

/-!
# Partial recursive functions and representations

For natural numbers, integers, lists, products and related types with explicit encodings, effective
solvability is equivalent to a computable function realizing the required input-output relation, or
a partial recursive function when a domain promise is present.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Effective

open Encodable

universe u v

/-- Compatibility of representations with natural-number encodings: encoding is effective and valid
codes are enumerable. -/
class StandardCode (α : Type u) [Primcodable α] [ERep α] : Prop where
  eff_encode : Eff (@encode α _)
  can_enum : Can (enumerate α)

namespace StandardCode

attribute [local effect low] eff_encode can_enum
variable {α : Type u} {β : Type v} [Primcodable α] [Primcodable β]
  [ERep α] [ERep β] [StandardCode α] [StandardCode β]

instance stdNat : StandardCode ℕ where
  eff_encode := by eff_intro x; eff_change getE x; eff
  can_enum := by eff

instance stdProd : StandardCode (α × β) where
  eff_encode := by
    eff_intro x
    eff_change getE (Nat.pair (encode x.1) (encode x.2))
    eff
  can_enum := by eff

instance stdOption : StandardCode (Option α) where
  eff_encode := by
    eff_intro x
    eff_via x.elim 0 (fun a => encode a + 1)
    · eff
    · cases x <;> rfl
  can_enum := by eff

instance stdBool : StandardCode Bool where
  eff_encode := by
    eff_intro x
    eff_via x.toNat
    · eff
    · cases x <;> rfl
  can_enum := by eff

instance stdFin (n : ℕ) : StandardCode (Fin n) where
  eff_encode := by
    eff_intro x
    eff_change getE x.val
    eff
  can_enum := by eff

instance stdPUnit : StandardCode PUnit.{u+1} where
  eff_encode := by
    eff_intro _
    eff_change getE (0 : ℕ)
    eff
  can_enum := by eff

instance stdSum : StandardCode (α ⊕ β) where
  eff_encode := by
    eff_intro x
    eff_via x.elim (fun a => 2 * encode a) (fun b => 2 * encode b + 1)
    · eff
    · cases x <;> rfl
  can_enum := by eff

instance stdList : StandardCode (List α) where
  eff_encode := by
    eff_intro x
    eff_via x.foldr (fun a t => Nat.pair (encode a) t + 1) 0
    · eff
    · clear * - x
      induction x <;> simp_all
  can_enum := by eff

instance stdInt : StandardCode ℤ where
  eff_encode := by
    eff_intro x
    eff_via if x < 0 then 2 * ((-x).toNat - 1) + 1 else 2 * x.toNat
    · eff
    · cases x with
      | ofNat n =>
        rw [ite_eq_right (by change ¬ (n : ℤ) < 0; omega)]
        rfl
      | negSucc n =>
        rw [ite_eq_left (by omega)]
        rfl
  can_enum := by eff

/-- Decode for an input promised to be canonical. -/
theorem can_at_encode : Can (ALL x : α, getE (encode x) ⟶ₑ getE x) := by
  eff_intro x _
  eff_search_eq fun y => encode y = encode x
  · simp
  · eff
  · eff

end StandardCode

open StandardCode

variable {α : Type u} {β : Type v} [Primcodable α] [Primcodable β]
  [ERep α] [ERep β] [StandardCode α] [StandardCode β]

theorem can_input_iff (task : α → ETask) :
    Can (INPUT x, task x) ↔ ∃ f : α → Part ℕ, Partrec f ∧ ∀ x, Solves (task x) (f x) := by
  let problem := fun n : ℕ => ALL (x : α) (_ : encode x = n), task x
  constructor
  · intro h
    have hc : Can (INPUT n, problem n) := by
      eff_intro n x he
      eff_apply h x
      eff_apply can_at_encode x
      rw [he]; eff
    obtain ⟨f, hf, hs⟩ := can_nat_iff.mp hc
    exact ⟨_, hf.comp Computable.encode, fun x => hs _ x rfl⟩
  · rintro ⟨f, hf, hs⟩
    have hc : Can (INPUT n, problem n) := by
      apply can_nat_iff.mpr
      refine ⟨_, Partrec.nat_iff.mpr hf, ?_⟩
      rintro _ x rfl
      simpa [show @encode ℕ _ = id from rfl, Part.map_id'] using hs x
    eff_intro x
    eff_apply hc (encode x) x rfl
    eff [eff_encode]

universe w

/-- Promised domain, also allowing hidden parameters. -/
theorem can_param_iff_partrec (P : α → Sort w) (Spec : (x : α) → P x → β → Prop) :
    Can (INPUT x, ALL h, FIND y, Spec x h y) ↔
      ∃ f : α → Part β, Partrec f ∧ ∀ x h, ∃ y ∈ f x, Spec x h y := by
  let problem := INPUT x, ALL h, SOME y, ensureE (Spec x h y) (getE (encode y))
  constructor
  · intro hc
    have he : Can problem := by
      eff_intro x h
      eff_obtain y hy := hc x h
      · eff
      eff_use y
      eff_split
      · eff [eff_encode]
      · exact hy
    obtain ⟨f, hf, hs⟩ := (can_input_iff _).mp he
    refine ⟨fun x => (f x).bind fun n => @decode β _ n, hf.bind ?_, ?_⟩
    · exact (Computable.ofOption (Computable.decode.comp Computable.snd)).to₂
    · intro x h
      obtain ⟨y, hs', hy : f x = Part.some (encode y)⟩ := hs x h
      exact ⟨y, by simp [hy], hs'⟩
  · rintro ⟨f, hf, hs⟩
    have he : Can problem := by
      apply (can_input_iff _).mpr
      refine ⟨_, Partrec.map_encode_iff.mpr hf, fun x h => ?_⟩
      obtain ⟨y, hy, hs'⟩ := hs x h
      rw [Part.eq_some_iff.mpr hy]
      exact ⟨y, hs', rfl⟩
    eff_intro x h
    eff_obtain y hy := he x h
    · eff
    eff_use y
    · eff_apply can_at_encode y; eff
    · exact hy

theorem can_iff_partrec {Good : α → Prop} {Spec : α → β → Prop} :
    Can (INPUT x, ALL _ : Good x, FIND y, Spec x y) ↔
      ∃ f : α → Part β, Partrec f ∧ ∀ x, Good x → ∃ y ∈ f x, Spec x y :=
  can_param_iff_partrec Good fun x _ y => Spec x y

theorem can_iff_computable {Spec : α → β → Prop} :
    Can (INPUT x, FIND y, Spec x y) ↔ ∃ f, Computable f ∧ ∀ x, Spec x (f x) := by
  let t := INPUT x, ALL _ : True, FIND y, Spec x y
  constructor
  · intro h
    have hc : Can t := by
      eff_intro x _
      eff_apply h x
      eff
    obtain ⟨f, hf, hs⟩ := can_iff_partrec.mp hc
    choose g hg hs using fun x => hs x trivial
    exact ⟨g, hf.of_eq (fun x => Part.eq_some_iff.mpr (hg x)), hs⟩
  · rintro ⟨f, hf, hs⟩
    have hc : Can t := can_iff_partrec.mpr
      ⟨_, hf.partrec, fun x _ => ⟨f x, Part.mem_some _, hs x⟩⟩
    eff_intro x
    eff_apply hc x trivial
    eff

theorem eff_iff_computable {f : α → β} : Eff f ↔ Computable f := by
  let t := INPUT x, FIND y, y = f x
  constructor
  · intro h
    have hc : Can t := by
      eff_intro x
      eff_use f x
      · eff
      · rfl
    obtain ⟨g, hg, hs⟩ := can_iff_computable.mp hc
    rwa [← funext hs]
  · intro h
    have hc : Can t := can_iff_computable.mpr ⟨f, h, fun _ => rfl⟩
    eff_intro x
    eff_obtain y hy := hc x
    · eff
    rw [← hy]
    eff

end AbcDConjecture.Transcendence.Effective
