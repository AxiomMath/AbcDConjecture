/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.Rules
public meta import Lean.ScopedEnvExtension

/-! # Inference rules for effective realizability -/

public meta section

namespace AbcDConjecture.Transcendence.Effective.Tactic

open Lean Meta

initialize
  registerTraceClass `Eff
  registerTraceClass `EffMatch

initialize ruleExt : SimpleScopedEnvExtension Entry RuleTree ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := addRules
  }

def getRules : MetaM RuleTree :=
  return ruleExt.getState (← getEnv)

private def compileDecl (name : Name) (localAttr : Bool) (priority : Nat) : MetaM Entry := do
  let info ← getAsyncConstInfo name
  let sig := info.sig.get
  let rules ← compileRules
    { origin := .attributeRule name localAttr, priority, levels := sig.levelParams }
    sig.type (mkConst name (sig.levelParams.map Level.param))
  if rules.isEmpty then
    throwError "no indexable eff conclusions"
  return rules

private def addEffect (name : Name) (stx : Syntax) (kind : AttributeKind) : AttrM Unit := do
  let localAttr := kind == .local
  if !localAttr && ((← getEnv).getModuleIdxFor? name).isSome then
    throwAttrDeclInImportedModule `effect name
  ensureAttrDeclIsPublic `effect name kind
  let prio ← Attribute.Builtin.getPrio stx
  let exporting := !localAttr || (← getEnv).isExporting
  let rules ← withExporting (isExporting := exporting) <|
    (compileDecl name localAttr prio).run'
  ruleExt.add rules kind

initialize
  registerBuiltinAttribute {
    name := `effect
    descr := "Rule for eff"
    applicationTime := .afterCompilation
    add := addEffect
  }

end AbcDConjecture.Transcendence.Effective.Tactic
