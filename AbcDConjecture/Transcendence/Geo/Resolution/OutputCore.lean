/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Blowup.AmpleUnit
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Resolution.JourneyCore
public import AbcDConjecture.Transcendence.Geo.Resolution.Scene
public import AbcDConjecture.Transcendence.Geo.Resolution.Spec
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.EpiMono
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Decompose
import AbcDConjecture.Transcendence.Geo.Ideal.Dense
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Resolution.SceneBorder
import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
import AbcDConjecture.Transcendence.Geo.Smooth.SNCDefs
import AbcDConjecture.Transcendence.Geo.Smooth.Split
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Image
import Mathlib.Topology.Closure
import Mathlib.Topology.Defs.Basic

/-!
# Reading off a resolution model

A completed journey with horizontal labels yields a model by splitting the remaining
walls into irreducible SNC boundary components. Their Cartier product has dense complement.
The input is the label data actually used from `Journey.Labels`: injectivity, the equations
on the interior, and completeness. Thus this construction needs `Resolution.JourneyCore`
and the SNC splitting and ideal-sheaf APIs, but not the algorithms that establish
`Resolution.Vertical` or add the labels in `Resolution.Horizontal`.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.Resolution

open _root_.CategoryTheory _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective IsQuasiProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (AmpleUnit)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (SNC)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
  (isCartier_prod mem_support_prod mem_support_iff_stalk_ne_top)

variable {k : Type} [Field k] {U B : Scheme.{0}} {f : B ⟶ Sp k} {g : U ⟶ B} {u : U ⟶ Sp k}

/-- A projective map commuting with the given immersion resolves `g` if its preimage of the
image of `g` lies in the model's interior. -/
lemma Model.resolves_of [Mono g] (M : Model u) {p : M.Y ⟶ B}
    [IsProjective p] (hp : p ≫ f = M.π) (hj : M.j ≫ p = g)
    (sub : p ⁻¹' Set.range g ⊆ Set.range M.j) :
    M.Resolves g f p where
  projective := inferInstance
  projective_comp h := hp ▸ IsProjective.comp p f
  over := hp
  comm := hj
  preimage := sub.antisymm (by
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hj]
    exact Set.mem_range_self _)
  isPullback := by
    refine IsPullback.mk' (by rw [hj, Category.id_comp])
      (fun _ _ _ h _ => (cancel_mono M.j).mp h) ?_
    intro Z a b e
    have le : Set.range a ⊆ Set.range M.j := by
      rintro _ ⟨x, rfl⟩
      apply sub
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
      exact Set.mem_range_self _
    refine ⟨_, IsOpenImmersion.lift_fac _ _ le, ?_⟩
    rw [Category.comp_id, ← cancel_mono g, ← e, ← hj,
      ← Category.assoc, IsOpenImmersion.lift_fac]

variable [CharZero k] {X : Scene k} {V : Set B} {ι : Type} {D : ι → U.IdealSheafData}

/-- Read a resolution model from a journey with all horizontal labels assigned. -/
lemma Journey.exists_model [IsQuasiProjective f] [Mono g] [_root_.Finite ι]
    (T : Journey f V g X) (eq : g ≫ f = u) {e : ι → ℕ} (inj : Function.Injective e)
    (label : ∀ i, (X.wall (e i)).comap T.j = D i) (complete : T.Complete (e '' Set.univ)) :
    ∃ (M : Model u) (p : M.Y ⟶ B), M.Resolves g f p ∧ M.Extends D ∧
      (AmpleUnit V → AmpleUnit (Set.range M.j)) := by
  let J := {i // i < X.n ∧ i ∉ e '' Set.univ}
  have : _root_.Finite J :=
    Finite.of_injective (fun i => (⟨i.val, i.property.1⟩ : Fin X.n))
      (fun i j he => Subtype.ext (congrArg Fin.val he))
  let H := X.wall ∘ e
  let A : J → X.X.IdealSheafData := X.wall ∘ Subtype.val
  let w : ι ⊕ J → ℕ := Sum.elim e Subtype.val
  have snc : SNC X.π (Sum.elim H A) := by
    have hw : Function.Injective w := by
      rintro (i | i) (j | j) he
      · exact congrArg Sum.inl (inj he)
      · exact (j.property.2 ⟨i, Set.mem_univ _, he⟩).elim
      · exact (i.property.2 ⟨j, Set.mem_univ _, he.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext he)
    rw [show Sum.elim H A = X.wall ∘ w from funext fun i => by cases i <;> rfl]
    exact X.snc hw
  obtain ⟨n, E, _, snc', ir, split⟩ := snc.split_right
  have vs : SNC X.π E := snc'.restrict Sum.inr_injective
  have range (x) : x ∈ Set.range T.j ↔ ∀ i, x ∉ (E i).support := by
    rw [← split.forall_notMem, ← complete x]
    simp only [mem_support_iff_stalk_ne_top, not_not]
    refine ⟨fun hx i => hx i i.property.2, fun hx i hi => ?_⟩
    rcases lt_or_ge i X.n with lt | le
    · exact hx ⟨i, lt, hi⟩
    · exact X.past x i le
  have dense : DenseRange T.j := by
    refine (isCartier_prod (s := Finset.univ) (fun i _ => vs.isCartier i)).dense_compl.mono ?_
    exact fun x hx => (range x).mpr fun i hi =>
      hx (mem_support_prod.mpr ⟨i, Finset.mem_univ i, hi⟩)
  let M : Model u := {
    Y := X.X, π := X.π, quasiProjective := T.qp
    j := T.j, openImm := T.op, over := T.base.trans eq, dense := dense
    n := n, V := E, snc := vs, irreducible := ir, range := range }
  refine ⟨M, T.p, ?_, ⟨H, label, snc'⟩, T.ample⟩
  have : IsProjective (show M.Y ⟶ B from T.p) := T.proj
  apply M.resolves_of T.over T.comm
  change T.p ⁻¹' Set.range g ⊆ Set.range T.j
  rw [T.interior]
  refine Set.preimage_mono ?_
  rintro _ ⟨x, rfl⟩
  have hx := Set.ext_iff.mp T.interior (T.j x)
  rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, T.comm] at hx
  exact hx.mp (Set.mem_range_self _)

end AbcDConjecture.Transcendence.Resolution
