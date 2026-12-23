/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.Search

/-!
# Enumerating types by surjections and relations

An effectively enumerable type supplies enumerations of targets of effective surjections and of
effective correspondences surjective on both sides.
-/

public section

namespace AbcDConjecture.Transcendence.Effective

namespace Tactic.IntroPrime

open Lean Meta
meta section

inductive Step where
  | explicitArg (arg : IntroArg)
  | nextArg (arg : IntroArg)
  | arr (binder : Binder)
  | stop

syntax introStep := &"eff_stop" <|> ("@" introName) <|> ("+" binderIdent) <|> introName

def readStep (x : TSyntax ``introStep) : Step :=
  match x with
  | `(introStep|eff_stop) => .stop
  | `(introStep|@$x:introName) => .nextArg (readIntro x)
  | `(introStep|+$x:binderIdent) => .arr (readBinder x)
  | _ => .explicitArg (readIntro ⟨x.raw[0]⟩)

partial def trailingView (A : Expr) : MetaM Form := do
  let A ← normalize A
  let f ← form A
  if let .atom := f then
    if let some B ← expand? A then withIncRecDepth <| trailingView B
    else return .atom
  else return f

partial def introArgs (A : Expr) (steps : List Step) : MetaM (List IntroArg) :=
  withIncRecDepth do
    if let .stop :: more := steps then
      unless more.isEmpty do throwError "eff_stop must be last"
      return []
    let skip : IntroArg := { binder := {} }
    match ← (if steps.isEmpty then trailingView A else view A) with
    | .arrow _ B =>
      match steps with
      | .arr binder :: more => return { binder } :: (← introArgs B more)
      | .nextArg a :: more => return a :: (← introArgs B more)
      | _ => return skip :: (← introArgs B steps)
    | .all s input =>
      if steps.isEmpty && !s.bi.isInstImplicit then return []
      let (arg, more) := match steps with
        | .explicitArg a :: more => if s.bi.isInstImplicit then (skip, steps) else (a, more)
        | .nextArg a :: more => (a, more)
        | _ => (skip, steps)
      withLocalDecl s.name s.bi s.α fun x => do
        let B := s.atArg x
        let B ← if input then do
            let .arrow _ B ← view B | throwError "expected arrow"
            pure B
          else pure B
        return arg :: (← introArgs B more)
    | _ =>
      if steps.isEmpty then return []
      throwError "expected ALL, INPUT or arrow; got{indentExpr A}"

elab &"eff_intro'" xs:(ppSpace colGt introStep)* : tactic =>
  holeTactic fun hole => do
    let args ← introArgs hole.task (xs.toList.map readStep)
    if args.isEmpty then throwError "eff_intro': no binders to introduce"
    return [(← intros hole args).goal]

end
end Tactic.IntroPrime

universe u v

/-- Enumerate via a relation surjective on both sides. For each left input
one must compute the right element uniformly in that element. -/
theorem can_enum_rel :
    Can (ALL (α : Sort u) (β : Sort v) [ERep α] [ERep β] (r : α → β → Prop)
        (_ : ∀ a, ∃ b, r a b) (_ : ∀ b, ∃ a, r a b),
      enumerate α ⟶ₑ
      (INPUT a, ALL (b : β) (_ : r a b), getE b) ⟶ₑ
      enumerate β) := by
  eff_intro' α β r l q +en +alg
  eff_obtain s hs (gen) := en
  eff_use fun n b => ∃ a, s n a ∧ r a b
  eff_split
  · eff_split
    · eff_intro n
      eff_via ∃ a, s n a
      · eff_apply gen eff_fst n
        eff
      · apply propext
        exact ⟨fun ⟨a,h⟩ => by
          obtain ⟨b,k⟩ := l a
          exact ⟨b,a,h,k⟩, fun ⟨_,a,h,_⟩ => ⟨a,h⟩⟩
    · eff_intro n b hb
      obtain ⟨a,h,k⟩ := hb
      eff_apply alg a b k
      eff_apply gen eff_snd n a h
      eff
  · intro b
    obtain ⟨a,k⟩ := q b
    obtain ⟨n,h⟩ := hs a
    exact ⟨n,a,h,k⟩

/-- An effective surjection from an enumerable domain gives an enumeration of its codomain. -/
macro &"eff_enum " f:term : tactic =>
  `(tactic| eff_apply can_enum_surj _ _ ($f) _ eff_arrow eff_arrow eff_stop)

/-- A relation surjective on both sides gives an enumeration if the domain is enumerable and
outputs can be computed from the relation. -/
macro &"eff_enum_rel " r:term : tactic =>
  `(tactic| eff_apply can_enum_rel _ _ ($r) _ _ eff_arrow eff_arrow eff_stop)

/-! ## Examples -/

example : Can (enumerate {n : ℕ // 0 < n}) := by
  eff_enum fun n : ℕ => ⟨n+1, by omega⟩
  · rintro ⟨_|n, h⟩
    · omega
    exact ⟨n, rfl⟩
  · eff
  · eff

example :
    Can (ALL (α : Type) [ERep α], enumerate α ⟶ₑ enumerate (α × Unit)) := by
  eff_intro' α
  eff_enum_rel fun x : α => fun p => p.1 = x
  · exact fun x => ⟨(x, ()), rfl⟩
  · exact fun p => ⟨_, rfl⟩
  · eff
  · eff_intro' x p h
    eff_via (x, ())
    · eff
    · exact Prod.ext h.symm rfl

end AbcDConjecture.Transcendence.Effective
