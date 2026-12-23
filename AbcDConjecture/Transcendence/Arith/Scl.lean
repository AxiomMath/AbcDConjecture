/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Scl.Cuts
public import AbcDConjecture.Transcendence.Shared.GenericPoint

/-!
# Scale inequalities by log-linear programming

Introduce variables for real quantities and their iterated logarithms. Products of positive
quantities give linear relations on logarithms, and monotonicity translates inequalities between
positive quantities into inequalities between their logarithms. Linear consequences together with
case splits on guards can rule out the negation of a proposed bound.

## Examples of scale separation

If `2 ≤ d`, `1 ≤ B ≤ d`, and `d^100 ≤ N`, then `exp (N/2) * B^d ≤ exp (2*N/3)`. For natural numbers
`b,n` with `exp 1000 ≤ b`, `b^100 ≤ log n` and `0 < n`, one has `n^b * b^50000 * b^10 ≤ n^(b^5)`.

For fixed `k ≥ 1` and sufficiently large `C`, the inequality `n^k * log m ≤ m` holds uniformly for
`n ≥ 2` and `m ≥ n^C`. If `a < b`, then `x^a = o(x^b)` as `x` tends to infinity.

For all sufficiently large natural `k` and then all sufficiently large natural `t`, set
`n = (2^t)^k` and `q = ⌈n / 2^(t/10)⌉`. Then `q * log₂ n * t^k ≤ n/t`.

If `x` tends to infinity then `y = log (log x)` eventually satisfies `100 ≤ y` and `y^3 ≤ log x`.
Thus a predicate `P x y` implied by these bounds has an eventual witness.

-/

/-!
# Bounds at generic points of filters

Any finite family of eventual hypotheses holds simultaneously on a filter set.

A quantity tending to infinity eventually exceeds any finite family of fixed bounds, even after
taking a fixed finite number of iterated logarithms. At nested generic points the threshold for
each point is determined by the preceding parameters.
-/

public meta section
namespace AbcDConjecture.Transcendence.Arith.Scl.Input
open Lean Meta Shared.GenericPoint

structure Reduction where
  zetaDelta : Bool := false
  unfoldNames : NameSet := {}
  unfolds : FVarId → Bool := fun _ => false

def clean (c : Reduction) (x : Expr) : Bool :=
  !c.zetaDelta && (x.find? fun e => match e with
    | .letE .. | .mdata .. => true
    | .app f _ => f.isLambda
    | .const n _ => c.unfoldNames.contains n
    | .fvar f => c.unfolds f
    | _ => false).isNone

def Reduction.run (c : Reduction) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if clean c e then return e
  Core.transform e (post := fun x => do
    if x.isHeadBetaTarget then return .visit x.headBeta
    if x.isMData then return .done x.consumeMData
    if let .letE _ _ v b _ := x then return .visit (b.instantiate1 v)
    if let .const n _ := x then
      if c.unfoldNames.contains n then
        let some y ← unfoldDefinition? x (ignoreTransparency := true)
          | throwError "scl: cannot delta-reduce '{n}'"
        return .visit y
    if let .fvar f := x then
      if c.zetaDelta || c.unfolds f then
        if let some v := (← f.getDecl).value? then
          return .visit (← instantiateMVars v)
    return .done x)

structure Hyp where
  type : Expr
  pf : Expr

structure Point where
  g : Generic
  outer : LocalContext
  envelope : Expr
  normFilter : Expr

structure Setup where
  points : Array Point
  envRank : Std.HashMap FVarId Nat := ∅
  depth : Nat
  factor : Nat := 65536
  deriving Inhabited

def withPoints {α} [Inhabited α] (red : Reduction) (gs : Array Generic)
    (depth factor : Nat) (k : Setup → MetaM α) : MetaM α :=
  withLocalDeclsD (gs.map fun _ => (`threshold, fun _ => pure (mkConst ``Real))) fun ts => do
    let mut rank : Std.HashMap FVarId Nat := ∅
    let mut ps := #[]
    for g in gs, t in ts do
      rank := rank.insert t.fvarId! (ps.size + 1)
      ps := ps.push {g, envelope := t, outer := ← g.outerLCtx, normFilter := ← red.run g.filter}
    k {points := ps, envRank := rank, depth, factor}

def outer (s : Setup) (i : Nat) (p : Point) (x : Expr) : Bool :=
  !x.hasExprMVar && (x.findExt? fun e =>
    if !e.hasFVar then .done else
    if let .fvar f := e then
      if p.outer.contains f || (s.envRank.getD f (i + 1)) ≤ i then .done else .found
    else .visit).isNone

def rank (s : Setup) (h : Hyp) : Nat := Id.run do
  for p in s.points, i in [:s.points.size] do
    if outer s i p h.type && outer s i p h.pf then return i
  return s.points.size

structure Request where
  id : FVarId
  idx : Nat
  pred : Expr
  proof : Expr

structure Bound where
  id : FVarId
  idx : Nat
  cost : Expr
  deriving Inhabited

structure Pending where
  requests : Array Request := #[]
  bounds : Array Bound := #[]
  deriving Inhabited

abbrev M := StateRefT Pending Gen.M

/-- Recognized number types. -/
inductive Kind
  | real | nat | int
  deriving Inhabited, BEq

def kind? (α : Expr) : Option Kind :=
  if α.isConstOf ``Real then some .real else
  if α.isConstOf ``Nat then some .nat else
  if α.isConstOf ``Int then some .int else none

inductive Target
  | top (k : Kind)
  | bot (k : Kind)
  | nhds (x : Expr)

def target? (t : Expr) : Option Target :=
  match_expr t with
  | Filter.atTop α _ => (kind? α).map Target.top
  | Filter.atBot α _ => (kind? α).map Target.bot
  | nhds α _ x => if α.isConstOf ``Real then some (.nhds x) else none
  | _ => none

structure Spec where
  head : Expr
  args : Array Expr
  envelope : Bool := false

inductive Parsed
  | split (a b : Expr)
  | neg (a : Expr)
  | cmp (k : Kind) (r : Rel) (a b : Expr)
  | event (l pred : Expr)
  | limit (l : Expr) (spec : Spec)
  | wide (b t : Expr) (n : Nat) (x : Expr)
  | false_
  | retry (q : Expr)
  | skip
  deriving Inhabited

def tendsto (α : Expr) (u : Level) (f l t : Expr) : Parsed :=
  let spec (n : Name) (xs : Array Expr := #[]) : Parsed :=
    .limit l {head := mkConst n [u], args := #[α, l, f] ++ xs, envelope := true}
  match target? t with
  | some (.top .real) => spec ``Asym.realTop
  | some (.top .nat) => spec ``Asym.natTop
  | some (.top .int) => spec ``Asym.intTop
  | some (.bot .real) => spec ``Asym.realBot
  | some (.bot .nat) => .limit l {head := mkConst ``Asym.natBot [u], args := #[α, l, f]}
  | some (.bot .int) => spec ``Asym.intBot
  | some (.nhds x) => spec ``Asym.realNhds #[x]
  | _ => .skip

def openable (n : Name) : Bool :=
  n == ``Asymptotics.IsTheta || n == ``Asymptotics.IsBigOWith ||
  n == ``Filter.EventuallyEq || n == ``Filter.EventuallyLE

def open? (t : Expr) : MetaM (Option Expr) := do
  let some n := t.getAppFn.constName? | return none
  if openable n then unfoldDefinition? t (ignoreTransparency := true)
  else return none

def parse (t : Expr) : MetaM Parsed := do
  let t := t.cleanupAnnotations
  let us : Unit → List Level := fun _ => t.getAppFn.constLevels!
  let cmp α r a b :=
    match kind? α with
    | some k => Parsed.cmp k r a b
    | none => .skip
  match_expr (meta := false) t with
  | And a b => return .split a b
  | Not a => return .neg a
  | Ne α a b => return .neg (mkApp3 (mkConst ``Eq (us ())) α a b)
  | Eq α a b => return cmp α .eq a b
  | LE.le α _ a b => return cmp α .le a b
  | GE.ge α _ a b => return cmp α .le b a
  | LT.lt α _ a b => return cmp α .lt a b
  | GT.gt α _ a b => return cmp α .lt b a
  | Filter.Eventually _ p l => return .event l p
  | Filter.Tendsto α _ f l k => return tendsto α (us ()).head! f l k
  | Asymptotics.IsLittleO _ _ _ _ _ l _ _ =>
    return .limit l {head := mkConst ``Asym.little (us ()), args := t.getAppArgs, envelope := true}
  | Asymptotics.IsBigO _ _ _ _ _ l _ _ =>
    return .limit l {head := mkConst ``Asym.big (us ()), args := t.getAppArgs}
  | Asym.Wide b threshold n x =>
    if let some n := Gen.numeral? n then return .wide b threshold n x
    return .skip
  | False => return .false_
  | _ =>
    if let some q ← open? t then
      return .retry (← Reduction.run {} q)
    return .skip

def comparison (k : Kind) (r : Rel) (a b pf : Expr) (neg : Bool) : Gen.M Unit := do
  if !neg && k == .real then
    Gen.add { result := ⟨r, ← Gen.sideVar a, ← Gen.sideVar b⟩, pf := .pure pf }
  else
    let lem := match k, r with
      | .real, .le => ``Asym.realNLe
      | .real, .lt => ``Asym.realNLt
      | .real, .eq => ``Asym.realNEq
      | .nat, .le => if neg then ``Asym.natNLe else ``Asym.natLe
      | .nat, .lt => if neg then ``Asym.natNLt else ``Asym.natLt
      | .nat, .eq => if neg then ``Asym.natNEq else ``Asym.natEq
      | .int, .le => if neg then ``Asym.intNLe else ``Asym.intLe
      | .int, .lt => if neg then ``Asym.intNLt else ``Asym.intLt
      | .int, .eq => if neg then ``Asym.intNEq else ``Asym.intEq
    Gen.lemmaAt lem #[a, b, pf]
    if k == .real && neg && r == .eq then
      if Gen.numeral? b == some 0 then Gen.lemmaAt ``Asym.neR' #[a, pf]
      else if Gen.numeral? a == some 0 then Gen.lemmaAt ``Asym.neL' #[b, pf]

def wide (b t : Expr) (n : Nat) (x pf : Expr) : Gen.M Unit := do
  Gen.lemmaAt ``Asym.wideHead #[b, t, mkRawNatLit n, x, pf]
  match n with
  | 0 => return
  | n + 1 =>
    wide b t n (mkApp2 (mkConst ``Rules.L) b x)
      (mkApp5 (mkConst ``Asym.wideTail) b t (mkRawNatLit n) x pf)

def Spec.toEvent (s : Setup) (sp : Spec) (p : Point) (pf : Expr) : Gen.M (Expr × Expr) := do
  let head ← if !sp.envelope then pure sp.head else do
    let b := Gen.cfgBin (← readThe Gen.Cfg)
    pure (mkApp3 sp.head b p.envelope (mkRawNatLit s.depth))
  let f := mkAppN head sp.args
  let ty := (← inferType f).bindingBody!
  unless ty.isAppOfArity ``Filter.Eventually 3 && !ty.hasLooseBVars do
    throwError "scl: internal error getting event"
  return (ty.getArg! 1, mkApp f pf)

def request (idx : Nat) (pred proof : Expr) : M Expr := do
  let id ← mkFreshFVarId
  if (← get).requests.size >= 512 then throwError "scl: too many events"
  modify fun st => {st with requests := st.requests.push {id, idx, pred, proof}}
  return .fvar id

structure Antecedent where
  lhs : Expr
  rhs : Expr
  rel : Rel
  placeholder : Expr

abbrev Ante := List Antecedent

def antecedent (acc : Ante) (k : Kind) (r : Rel) (a b : Expr) (neg : Bool) :
    MetaM (Expr × Ante) := do
  if k == .real && !neg && r != .eq then
    let h := Expr.fvar (← mkFreshFVarId)
    return (h, ⟨a, b, r, h⟩ :: acc)
  let count := if r == .eq && !neg then 2 else 1
  let f := mkConst (match k, r with
    | .real, .le => ``Asym.notLe
    | .real, .lt => ``Asym.notLt
    | .real, .eq => if neg then ``Asym.ne else ``RealTerm.antisymm
    | .nat, .le => if neg then ``Asym.Nat.notLe else ``Asym.Nat.le
    | .nat, .lt => if neg then ``Asym.Nat.notLt else ``Asym.Nat.lt
    | .nat, .eq => if neg then ``Asym.Nat.ne else ``Asym.Nat.eq
    | .int, .le => if neg then ``Asym.Int.notLe else ``Asym.Int.le
    | .int, .lt => if neg then ``Asym.Int.notLt else ``Asym.Int.lt
    | .int, .eq => if neg then ``Asym.Int.ne else ``Asym.Int.eq)
  let mut pf := mkApp2 f a b
  if k == .real && neg && r == .eq then
    if Gen.numeral? b == some 0 then pf := mkApp (mkConst ``Asym.neR) a
    else if Gen.numeral? a == some 0 then pf := mkApp (mkConst ``Asym.neL) b
  let mut ty ← inferType pf
  let mut acc := acc
  for _ in [:count] do
    let g := ty.bindingDomain!
    let h := Expr.fvar (← mkFreshFVarId)
    pf := mkApp pf h
    acc := ⟨g.appFn!.appArg!, g.appArg!, if g.isAppOf ``LT.lt then .lt else .le, h⟩ :: acc
    ty := ty.bindingBody!
  return (pf, acc)

partial def condition (acc : Ante) (t : Expr) (neg := false) :
    MetaM (Option (Expr × Ante)) := do
  checkSystem "scl condition"
  if acc.length > 32 then return none
  match ← parse t with
  | .split a b =>
    if neg then return none
    let some (x, acc) ← condition acc a | return none
    let some (y, acc) ← condition acc b | return none
    return some (mkApp4 (mkConst ``And.intro) a b x y, acc)
  | .cmp k rel a b => return some (← antecedent acc k rel a b neg)
  | .neg a =>
    if neg then
      let some (x, acc) ← condition acc a | return none
      return some (mkApp2 (mkConst ``Asym.doubleNeg) a x, acc)
    condition acc a true
  | .retry q => condition acc q neg
  | _ => return none

private def prefixRule (xs : Array Expr) (gs : List Lit) (ps : Array Expr) (r : Rule) : Rule :=
  {r with guards := gs ++ r.guards
          pf := r.pf.map fun e =>
            gs.foldr (fun g t => .lam `h (g.real xs) t .default) (e.abstract ps)}

def guarded (acc : Ante) (atom : Gen.M Unit) : M Unit :=
  if acc.isEmpty then liftM atom
  else liftM (m:=Gen.M) do
    let gs ← acc.reverse.mapM fun a => do
      return (⟨a.rel, ← Gen.sideVar a.lhs, ← Gen.sideVar a.rhs⟩ : Lit)
    let ps := (acc.reverse.map (·.placeholder)).toArray
    let start := (← get).rules.size
    atom
    modify fun s => Id.run do
      let mut rs := s.rules
      for i in [start:s.rules.size] do rs := rs.modify i (prefixRule s.xs gs ps)
      return {s with rules := rs}

partial def ingest (s : Setup) (r : Nat) (acc : Ante) (t pf : Expr) (neg : Bool := false) :
    M Unit := do
  checkSystem "scl ingest"
  match ← parse t with
  | .split a b =>
    if !neg then
      ingest s r acc a (.proj ``And 0 pf)
      ingest s r acc b (.proj ``And 1 pf)
  | .neg a =>
    if neg then ingest s r acc a (mkApp2 (mkConst ``Classical.byContradiction) a pf)
    else ingest s r acc a pf true
  | .cmp k rel a b => guarded acc (comparison k rel a b pf neg)
  | .wide b threshold n x =>
    if !neg && n ≤ 64 then guarded acc (wide b threshold n x pf)
  | .false_ =>
    if !neg then guarded acc (Gen.lemmaAt ``Asym.elimFalse #[pf])
  | .event l pred =>
    if !neg && acc.isEmpty then points l (fun _ => pure (pred, pf))
  | .limit l sp =>
    if !neg && acc.isEmpty then points l (fun p => liftM (sp.toEvent s p pf))
  | .retry q => ingest s r acc q pf neg
  | .skip =>
    if !neg then
      if let .forallE _ d b _ := t then
        if !b.hasLooseBVars then
          if let some (h, m) ← condition acc d then
            ingest s r m b (mkApp pf h)
where
  points (l : Expr) (getEvent : Point → M (Expr × Expr)) : M Unit := do
    for p in s.points, i in [:s.points.size] do
      if i < r then continue
      if l != p.normFilter && !(← withReducible <| isDefEq l p.normFilter) then continue
      let (pred, proof) ← getEvent p
      let localPf ← request i pred proof
      ingest s (i + 1) [] (← Reduction.run {} (mkApp pred p.g.i)) localPf

def inputs (s : Setup) (hyps : Array Hyp) : M Unit := do
  for h in hyps do ingest s (rank s h) [] h.type h.pf
  for p in s.points, i in [:s.points.size] do
    let α := p.g.α
    let u := p.g.universeLevel
    let l := p.normFilter
    let .limit _ sp := tendsto α u (.lam `x α (.bvar 0) .default) l l | continue
    let pf := mkApp2 (mkConst ``Asym.idTendsto [u]) α l
    let (pred, proof) ← liftM (sp.toEvent s p pf)
    let localPf ← request i pred proof
    ingest s (i + 1) [] (← Reduction.run {} (mkApp pred p.g.i)) localPf

def addBounds (s : Setup) : M Unit := do
  if s.points.isEmpty then return
  let k := mkRawNatLit s.factor
  let xs := (← getThe Gen.State).xs
  let mut seen := 0
  for p in s.points, i in [:s.points.size] do
    let some t := (← getThe Gen.State).ids[p.envelope]? | continue
    for x in xs, j in [:xs.size] do
      if !seen.testBit j && outer s i p x then
        let id ← mkFreshFVarId
        let cost := mkApp2 (mkConst ``Asym.costOf) k x
        modify fun st => {st with bounds := st.bounds.push {id, idx := i, cost}}
        let both := mkApp4 (mkConst ``Asym.costSpecs) p.envelope k x (.fvar id)
        liftM <| Gen.add {
          result := .le (.scale s.factor (.var j)) (.var t)
          pf := .pure (.proj ``And 0 both : Expr)
          rank := 10 }
        liftM <| Gen.add {
          result := .le (.scale s.factor (.neg (.var j))) (.var t)
          pf := .pure (.proj ``And 1 both : Expr)
          rank := 10 }
        seen := seen ||| (1 <<< j)

abbrev Subst := Std.HashMap FVarId Expr

def replace (σ : Subst) (x : Expr) : Expr :=
  x.replace fun e => if !e.hasFVar then some e else
    if let .fvar f := e then σ[f]? else none

private structure Box where
  cost : Expr
  extend : Expr → Expr → Subst → Subst

private def Box.join (x y : Box) : Box where
  cost := mkApp2 (mkConst ``Asym.envelope) x.cost y.cost
  extend := fun t pf σ =>
    let a := mkApp4 (mkConst ``Asym.envelopeLeft) t x.cost y.cost pf
    let b := mkApp4 (mkConst ``Asym.envelopeRight) t x.cost y.cost pf
    y.extend t b (x.extend t a σ)

private structure Bundle where
  pred : Expr
  pf : Expr
  extend : Expr → Subst → Subst

private def Bundle.join (g : Generic) (x y : Bundle) : Bundle where
  pred := .lam `i g.α (mkApp2 (mkConst ``And)
    (mkApp x.pred (.bvar 0)) (mkApp y.pred (.bvar 0))) .default
  pf := mkApp6 (mkConst ``Asym.andEvent [g.universeLevel]) g.α g.filter x.pred y.pred x.pf y.pf
  extend := fun pf σ =>
    y.extend (.proj ``And 1 pf) (x.extend (.proj ``And 0 pf) σ)

private partial def tree {α} (xs : Array α) (join : α → α → α) : Option α :=
  go 0 xs.size
where
  go i j :=
    if j ≤ i + 1 then xs[i]?
    else do
      let k := (i + j) / 2
      return join (← go i k) (← go k j)

def usedFVars (pending : Pending) (pf : Expr) : CollectFVars.State :=
  pending.requests.foldr (fun r st =>
    if st.fvarSet.contains r.id then collectFVars (collectFVars st r.pred) r.proof
    else st) (collectFVars {} pf)

def instantiateEnvelopes (s : Setup) (pending : Pending) (used : CollectFVars.State) :
    Subst := Id.run do
  let mut σ : Subst := ∅
  for p in s.points, i in [:s.points.size] do
    let e := p.envelope.fvarId!
    let mut bs : Array Box := #[]
    for b in pending.bounds do
      if b.idx == i && used.fvarSet.contains b.id then
        bs := bs.push {cost := replace σ b.cost, extend := fun _ pf σ => σ.insert b.id pf}
    if let some b := tree bs Box.join then
      let t := b.cost
      σ := σ.insert e t
      σ := b.extend t (mkApp (mkConst ``RealTerm.reflex) t) σ
    else σ := σ.insert e (mkConst ``RealTerm.one)
  return σ

def fulfill (s : Setup) (pending : Pending) (pf : Expr) : MetaM Expr := do
  if s.points.isEmpty then return pf
  let used := usedFVars pending pf
  let mut σ := instantiateEnvelopes s pending used
  for p in s.points, i in [:s.points.size] do
    let mut bs : Array Bundle := #[]
    for r in pending.requests do
      if r.idx == i && used.fvarSet.contains r.id then
        bs := bs.push {
          pred := replace σ r.pred
          pf := replace σ r.proof
          extend := fun proof σ => σ.insert r.id proof
        }
    if let some b := tree bs (Bundle.join p.g) then
      σ := b.extend (← p.g.takeEvent b.pf) σ
  return replace σ pf

end AbcDConjecture.Transcendence.Arith.Scl.Input
end

/-!
# Parameters for scale inequalities
-/

public meta section
namespace AbcDConjecture.Transcendence.Arith.Scl
open Lean Meta Shared.GenericPoint

structure Config where
  /-- Perspective cuts (linear algebra to capture the effect of a common multiplier). -/
  project : Bool := true
  /-- Distributivity: degree hint (up to 6); 0 disables `Expand`. -/
  products : Nat := 2
  /-- Add layers of logarithms (beyond those already part of generated rules).
  The first layer is selective; 2 can give better coverage. -/
  deepen : Nat := 1
  /-- Asymptotics: how many times to apply the log for "infinitely large". -/
  wide : Nat := 3
  fuel : Nat := 12000
  /-- Branching budget: number of splits. -/
  splits : Nat := 12
  /-- Asymptotics: threshold will beat this factor times outer terms. -/
  factor : Nat := 1048576
  /-- Choice of binary or natural logarithm. -/
  binary : Option Bool := none
  /-- More eager absolute-value reasoning (e.g., nonzeroness). -/
  abs : Bool := false
  canon : Bool := true
  zetaDelta : Bool := false
  /-- Asymptotics and generic-point support. -/
  generic : Bool := true
  deriving Inhabited

namespace Front
open Input

def useBinary (cfg : Config) (hyps : Array Hyp) : Bool :=
  cfg.binary.getD <| !hyps.any (fun h =>
    (h.type.find? (fun e => e.isConstOf ``Real.exp || e.isConstOf ``Real.log)).isSome)

def setup (cfg : Config) (s : Setup) (hyps : Array Hyp) : Input.M (Gen.Problem × Log.More) := do
  let two ← liftM Gen.seed
  inputs s hyps
  let first := (← getThe Gen.State).rules.size
  liftM Gen.close
  if cfg.products > 0 then
    liftM (Expand.run {degree := cfg.products} first (fun x =>
      !x.fvarId?.any s.envRank.contains &&
        s.points.back?.any fun p => outer s (s.points.size - 1) p x))
  for i in [:cfg.deepen] do
    liftM (Gen.deepen (i == 0) fun x =>
      (x.fvarId?.any fun f => s.envRank.contains f))
  addBounds s
  return (← liftM (Gen.problem two), ← liftM (Project.setup cfg.project))

private def approx (unit : Option Simplex.Row) (r : Simplex.Row) : String :=
  if r.value == 0 then "0" else
  let p := r.value.natAbs * unit.elim 1 (·.d)
  let q := r.d * unit.elim 1 (·.value.natAbs)
  let e := (p.log2 : Int) - q.log2
  let k := if -12 ≤ e && e ≤ 40 then 0 else e
  let m := p <<< (-k).toNat
  let n := q <<< k.toNat
  let d := if m%n == 0 then "" else
    let t := m * 100000
    "." ++ ((toString (100000 + (t/n)%100000)).drop 1).toString ++ if t%n == 0 then "" else "…"
  (if r.value < 0 then "-" else "") ++ toString (m/n) ++ d ++ if k == 0 then "" else s!" × 2^{k}"

def traceModel (p : Gen.Problem) (s : Search.State) : MetaM Unit := do
  if ← isTracingEnabledFor `scl.model then
    let unit := (s.lp.t.rows[s.g.one]?).filter (fun r => r.value > 0)
    trace[scl.model] "LP snapshot (approximate) after {s.lp.t.pivots} pivots"
    for x in p.xs, r in s.lp.t.rows do
      trace[scl.model] "{x} := {approx unit r}"

abbrev Backend := Config → Setup → Array Hyp → Input.M Expr

def backend : Backend := fun cfg s hyps => do
  if cfg.wide > 32 || cfg.factor.log2 > 4096 then throwError "scl: config wide or factor too large"
  if cfg.deepen > 32 then throwError "scl: deepen too large"
  let (p, more) ← setup cfg s hyps
  trace[scl] "problem size: {p.size}"
  let ctx : Search.Cfg := {splits := cfg.splits, fuel := cfg.fuel}
  let (res, spent) ← liftM (m := MetaM) <| (Search.solve ctx (Log.plugin more)
    (.init p.xs p.edges p.rules)).run.run 0
  trace[scl] "search fuel spent: {spent}"
  match res with
  | .ok (pf, splits) =>
    trace[scl] "solved ({splits} splits)"
    if pf.height > Farkas.heightLimit then throwError "scl: proof too large or deep"
    return pf.get
  | .error (.stuck msg st) =>
    traceModel p st
    throwError "scl did not solve ({msg})"
  | .error _ => throwError "scl: internal error"

abbrev Refuter := Config → Reduction → Array Hyp → MetaM Expr

def refute (b : Backend) : Refuter := fun cfg red hyps => do
  let gs ← if cfg.generic then getGenericPoints else pure #[]
  let binary := useBinary cfg hyps
  trace[scl] "using {if binary then "binary" else "natural"} log, {gs.size} generic point(s)"
  let (s, pf, pending) ←
    withNewMCtxDepth <| withPoints red gs cfg.wide cfg.factor fun s => do
      let res ← Gen.run ((b cfg s hyps).run {}) {binary, abs := cfg.abs, canon := cfg.canon}
      return (s, res)
  fulfill s pending pf

def introLemma? (t : Expr) : Option Expr :=
  let full (n : Name) := mkAppN (mkConst n t.getAppFn.constLevels!) t.getAppArgs
  if t.isAppOfArity ``Asymptotics.IsBigO 8 then some (full ``Asym.bigIntro)
  else if t.isAppOfArity ``Asymptotics.IsLittleO 8 then some (full ``Asym.littleIntro)
  else
    match_expr t with
    | Filter.Tendsto α _ f l k =>
      let base (n : Name) := mkApp3 (mkConst n [t.getAppFn.constLevels!.head!]) α l f
      match target? k with
      | none => none
      | some (.top .real) => some (base ``Asym.realTopIntro)
      | some (.top .nat) => some (base ``Asym.natTopIntro)
      | some (.top .int) => some (base ``Asym.intTopIntro)
      | some (.bot .real) => some (base ``Asym.realBotIntro)
      | some (.bot .nat) => some (base ``Asym.natBotIntro)
      | some (.bot .int) => some (base ``Asym.intBotIntro)
      | some (.nhds x) => some (mkApp (base ``Asym.realNhdsIntro) x)
    | _ => none

def assign (g : MVarId) (proof : Expr) : MetaM Unit := do
  unless ← g.isAssignable do throwError "scl: cannot assign in this scope"
  if ← g.isAssignedOrDelayedAssigned then throwError "scl: goal already assigned"
  unless ← g.checkedAssign proof do throwError "scl: invalid assignment"

partial def prove (k : Refuter) (cfg : Config) (red : Reduction) (hyps : Array Hyp) (t : Expr) :
    MetaM Expr := do
  checkSystem "scl prove"
  let t := t.cleanupAnnotations
  if t.isForall then
    return ← forallTelescope t fun xs body => do
      let mut hs := hyps
      for x in xs do
        let d ← inferType x
        if ← isProp d then hs := hs.push ⟨d, x⟩
      mkLambdaFVars xs (← prove k cfg red hs body)
  if t.isAppOfArity ``And 2 then
    let a := t.getArg! 0
    let b := t.getArg! 1
    return mkApp4 (mkConst ``And.intro) a b (← prove k cfg red hyps a) (← prove k cfg red hyps b)
  if cfg.generic && t.isAppOfArity ``Filter.Eventually 3 then
    let m ← mkFreshExprSyntheticOpaqueMVar t
    let (_, g, done) ← startGeneric m.mvarId! `i 16
    g.withContext do
      assign g (← prove k cfg red hyps (← g.getType))
    done
    return ← instantiateMVars m
  if let some q ← open? t then return ← prove k cfg red hyps (← Reduction.run {} q)
  if cfg.generic then
    if let some f := introLemma? t then
      return mkApp f (← prove k cfg red hyps (← Reduction.run {} (← inferType f).bindingDomain!))
  if t.isConstOf ``False then return ← k cfg red hyps
  let nt := mkApp (mkConst ``Not) t
  withLocalDeclD `h nt fun h => do
    let pf ← k cfg red (hyps.push ⟨nt, h⟩)
    return mkApp2 (mkConst ``Classical.byContradiction) t (← mkLambdaFVars #[h] pf)

def prep (red : Reduction) (strict : Bool) (e : Expr) : MetaM (Option Hyp) := do
  let e ← instantiateMVars e
  let t ← instantiateMVars (← inferType e)
  unless ← isProp t do
    if strict then throwError "scl: expected proof, got {e}"
    return none
  let t ← red.run t
  if e.hasExprMVar || t.hasExprMVar then
    if strict then throwError "scl: unresolved metavariables in input {e} : {t}"
    return none
  return some ⟨t, e⟩

def runWith (k : Refuter) (g : MVarId) (cfg : Config) (red : Reduction) (onlyMode : Bool)
    (facts : Array Expr) : MetaM Unit := commitIfNoEx <| g.withContext do
  let t ← red.run (← g.getType)
  if t.hasExprMVar then throwError "scl: unresolved metavariables in goal"
  unless ← isProp t do throwError "scl: expected proposition"
  let mut hs := #[]
  if !onlyMode then
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if let some h ← prep red false decl.toExpr then hs := hs.push h
  for f in facts do
    if let some h ← prep red true f then hs := hs.push h
  let pf ← prove k cfg red hs t
  if ← isTracingEnabledFor `scl then
    let used := collectFVars {} pf
    let fs := hs.filterMap fun h =>
      if h.pf.fvarId?.any used.fvarSet.contains then some h.pf else none
    trace[scl] "occurring local hypotheses: {fs}"
  assign g pf

def run := runWith (refute backend)

end Front

open Elab Tactic

declare_config_elab elabConfig Config

syntax (name := tacticScl)
  &"scl" (Lean.Parser.Tactic.optConfig)
  (colGt &" unfold " "[" ident,* "]")?
  (colGt &" only")?
  (colGt " [" term,* "]")? : tactic

def elabReduction (cfg : Config) (ids : Array Ident) : TacticM Input.Reduction := do
  let mut unfoldNames := {}
  let mut locals := #[]
  for id in ids do
    if let some d := (← getLCtx).findFromUserName? id.getId then
      if d.value?.isNone then throwErrorAt id "not a local definition"
      Term.addLocalVarInfo id d.toExpr
      locals := locals.push d.fvarId
    else
      unfoldNames := unfoldNames.insert (← realizeGlobalConstNoOverloadWithInfo id)
  return {unfoldNames, zetaDelta := cfg.zetaDelta, unfolds := locals.contains}

@[tactic tacticScl] def evalScl : Tactic := fun stx => withMainContext do
  let `(tactic| scl $config:optConfig $[unfold [$ids,*]]? $[only%$onlyTok]? $[[$ts,*]]?) := stx
    | throwUnsupportedSyntax
  let g ← getMainGoal
  let cfg ← elabConfig config
  let red ← elabReduction cfg ((ids.map (·.getElems)).getD #[])
  let facts ← ((ts.map (·.getElems)).getD #[]).mapM fun t => elabTerm t none
  Front.run g cfg red onlyTok.isSome facts
  replaceMainGoal []

end AbcDConjecture.Transcendence.Arith.Scl
end
