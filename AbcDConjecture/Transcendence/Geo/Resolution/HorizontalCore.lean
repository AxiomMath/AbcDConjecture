/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.JourneyCore
public import AbcDConjecture.Transcendence.Geo.Resolution.SceneBorder
public import AbcDConjecture.Transcendence.Geo.Smooth.SNCDefs
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Map
import AbcDConjecture.Transcendence.Geo.Resolution.Border
import AbcDConjecture.Transcendence.Geo.Resolution.Filtration
import AbcDConjecture.Transcendence.Geo.Resolution.IdealCongruence
import AbcDConjecture.Transcendence.Geo.Resolution.Place
import AbcDConjecture.Transcendence.Geo.Resolution.RunCore
import AbcDConjecture.Transcendence.Geo.Resolution.Scene
import AbcDConjecture.Transcendence.Geo.Resolution.Spread
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Image
import Mathlib.Logic.Function.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Neighborhoods

/-!
# Horizontal labels on a journey

Track labels across steps and extend the border when the closure of a divisor is transverse.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AbcDConjecture _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry _root_.CategoryTheory
open Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

variable {ι : Type} {D : ι → U.IdealSheafData} {S : Set ι} {e : ι → ℕ} {b : ι}
  {T : Journey f V g X} {I : X.X.IdealSheafData}

namespace Journey

/-- An injective assignment of labels to the chosen divisors, with no other wall meeting the
interior. -/
structure Labels (T : Journey f V g X) (D : ι → U.IdealSheafData)
    (S : Set ι) (e : ι → ℕ) : Prop where
  inj : S.InjOn e
  lt : ∀ i ∈ S, e i < X.n
  label : ∀ i ∈ S, (X.wall (e i)).comap T.j = D i
  complete : T.Complete (e '' S)

/-- A step that avoids the interior preserves the existing labels. -/
lemma Labels.follows (h : T.Labels D S e)
    {s : Step X Y} {T' : Journey f V g Y} (q : T.Follows s T') :
    T'.Labels D S e where
  inj := h.inj
  lt i hi := by rw [s.next]; exact Nat.lt_succ_of_lt (h.lt i hi)
  label i hi := (q.wall _).trans (h.label i hi)
  complete := q.complete h.complete (by rintro ⟨i,hi,eq⟩; exact (h.lt i hi).ne eq)

/-- The next horizontal divisor meets the border transversely at every interior point. -/
lemma Labels.meets (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b) (u : U) :
    Meets (X.border (T.j u)) ∅ (I.stalk (T.j u)) 1 := by
  refine meets_iff.mpr fun L hL _ => ?_
  have free := (h.complete _).mpr (Set.mem_range_self u)
  have ex (l : L) : l.val ∈ e '' S :=
    by_contra fun hn =>
      ((X.border _).mem_active.mp (hL l.property)) (free _ hn)
  choose a ha ea using ex
  let r : Option L → ι
    | none => b
    | some l => a l
  have inj : Function.Injective r := by
    have ne (l) : b ≠ a l := fun h => hb (h.symm ▸ ha l)
    rintro (_|l) (_|m) he
    · rfl
    · exact (ne m he).elim
    · exact (ne l he.symm).elim
    · exact congrArg some (Subtype.ext ((ea l).symm.trans ((congrArg e he).trans (ea m))))
  have := snc.smooth
  have hc := clean_snc (hx := (g ≫ f).smoothAt u) snc inj
  rw [iSup_option, show Nat.card (Option L) = 1 + L.card from by
    simp [Nat.card_eq_fintype_card, add_comm]] at hc
  change CleanAt (X.π.smoothAt (T.j u))
    (I.stalk (T.j u) ⊔ L.sup (fun l => (X.wall l).stalk (T.j u))) _
  apply clean_of_open T.base (hy := (g ≫ f).smoothAt u)
  rw [Ideal.map_sup, ← stalk_comap, eq, Finset.sup_eq_iSup, iSup_subtype', Ideal.map_iSup]
  have he (l : L) :
      ((X.wall l).stalk (T.j u)).map ((T.j.stalkMap u).hom) = (D (a l)).stalk u := by
    rw [← ea l, ← stalk_comap, h.label _ (ha l)]
  rw [iSup_congr he]
  exact hc

lemma Labels.good (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b) (u : U) :
    X.Good True I (T.j u) := by
  have m := h.meets snc hb eq u
  obtain ⟨t,ht⟩ := m.clean.exists_generator
  exact .inr ⟨trivial, t, (Ideal.span_singleton_le_iff_mem _).mp ht.le, ht.symm ▸ m⟩

open Filter Topology

private lemma clean_eq {x : X.X} {J K : Ideals X} {c : ℕ}
    (hJ : Spread x J) (hK : Spread x K)
    (le : J x ≤ K x) (ne : K x ≠ ⊤) (hc : Clean (J x) c)
    (fr : ∃ᶠ y in 𝓝 x, K y ≠ ⊤ ∧ Clean (K y) c) :
    J x = K x := by
  refine le_antisymm le (by_contra fun hn => ?_)
  have le' := (((hc.neat.isPrime (ne_top_of_le_ne_top ne le)).mul_le).mp
    (colon_mul_le (I := J x) (J := K x))).resolve_right hn
  obtain ⟨y,⟨ny,cy⟩,ly,jy,ry⟩ := (fr.and_eventually
    ((hJ.eventually_le hK le).and
      ((hJ.clean hc).and ((hJ.quot hK).eventually_le hJ le')))).exists
  rw [jy.eq_of_le cy ly ny] at ry
  refine ny (top_unique (le_trans ?_ ry))
  exact le_colon_iff.mpr Ideal.mul_le_right

/-- If gentle principalization is finished, the scheme-theoretic closure of the new divisor can
be added to the border. -/
lemma Labels.closure (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b)
    (good : ∀ x, X.Good True I x) :
    X.CanAdd ((D b).map T.j) := by
  let K := (D b).map T.j
  have eq' : K.comap T.j = D b :=
    AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData.comap_map _ _
  have le : I ≤ K := le_map_iff_comap_le.mpr eq.le
  intro x
  change Meets (X.border x) ∅ (K.stalk x) _
  by_cases nx : K.stalk x = ⊤
  · rw [nx]; exact meets_top
  obtain ⟨-,r,mr,meets⟩ := (good x).resolve_left (ne_top_of_le_ne_top nx (stalk_mono le x))
  obtain ⟨t,ht,rfl⟩ := Spread.extend_term r
  have cl : x ∈ _root_.closure (T.j '' ((D b).support : Set U)) := by
    have hx : x ∈ ((D b).map T.j).support := (mem_support_iff_stalk_ne_top K).mpr nx
    rw [support_map] at hx
    exact hx
  have e : Ideal.span {t x} = K.stalk x := by
    apply clean_eq (Spread.principal ht) (Spread.stalk K)
      ((Ideal.span_singleton_le_iff_mem _).mpr (stalk_mono le x mr)) nx meets.clean
    refine (mem_closure_iff_frequently.mp cl).mono ?_
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,(h.meets snc hb eq' u).clean⟩
    have ne' := (mem_support_iff_stalk_ne_top (D b)).mp hu
    rwa [← eq', stalk_comap, Ne, map_top_iff] at ne'
  rw [← e]
  exact meets

lemma free_add {K : X.X.IdealSheafData} (a : X.CanAdd K)
    (H : Set ℕ) (x : X.X) :
    a.scene.Free (insert X.n H) x ↔ X.Free H x := by
  change (∀ l, l ∉ insert X.n H → (X.more K l).stalk x = ⊤) ↔ _
  simp only [Set.mem_insert_iff, not_or]
  constructor
  · intro h l hl
    by_cases he : l = X.n
    · exact X.past x l he.ge
    have := h l ⟨he,hl⟩
    rwa [Scene.more, ite_eq_right he] at this
  · rintro h l ⟨he,hl⟩
    rw [Scene.more, ite_eq_right he, h l hl]

end Journey

/-- A complete journey that realizes the indicated horizontal divisors as labeled walls. -/
def Horizontal (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B)
    (D : ι → U.IdealSheafData) (S : Set ι) : Prop :=
  ∃ (X : Scene k) (T : Journey f V g X) (e : ι → ℕ), T.Labels D S e

namespace Journey.Labels

/-- Append the chosen horizontal divisor using the next free label. -/
lemma add (h : T.Labels D S e) (hb : b ∉ S)
    {K : X.X.IdealSheafData} (a : X.CanAdd K) (eq : K.comap T.j = D b) :
    Horizontal f V g D (insert b S) := by
  classical
  let l := Function.update e b X.n
  have lb : l b = X.n := Function.update_self ..
  have old (i) (hi : i ∈ S) : l i = e i :=
    Function.update_of_ne (fun (he : i = b) => hb (he ▸ hi)) ..
  let R : Journey f V g a.scene := {
    p := T.p, proj := T.proj, over := T.over, j := T.j, op := T.op
    comm := T.comm, interior := T.interior, ample := T.ample }
  refine ⟨_,R,l,?_,?_,?_,?_⟩
  · rw [Set.injOn_insert hb, lb, Set.image_congr old]
    exact ⟨h.inj.congr (fun i hi => (old i hi).symm),
      by rintro ⟨i,hi,eq⟩; exact (h.lt i hi).ne eq⟩
  · rintro i (hi|hi)
    · rw [hi, lb]; exact Nat.lt_succ_self _
    · rw [old i hi]; exact Nat.lt_succ_of_lt (h.lt i hi)
  · intro i hi
    change (X.more K (l i)).comap T.j = D i
    rcases hi with hi|hi
    · rw [hi, lb, Scene.more, ite_eq_left rfl, eq]
    · rw [old i hi, Scene.more, ite_eq_right (h.lt i hi).ne, h.label i hi]
  · rw [Set.image_insert_eq, lb, Set.image_congr old]
    exact fun x => (free_add a _ x).trans (h.complete x)

end Journey.Labels

end AbcDConjecture.Transcendence.Resolution
