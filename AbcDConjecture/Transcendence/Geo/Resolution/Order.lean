/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.Axis
import AbcDConjecture.Transcendence.Geo.Blowup.Basic
import AbcDConjecture.Transcendence.Geo.Blowup.Construction
import AbcDConjecture.Transcendence.Geo.Ideal.Defs
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Ideal.Map
import AbcDConjecture.Transcendence.Geo.Ideal.Point
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Resolution.Border
import AbcDConjecture.Transcendence.Geo.Resolution.Clean
import AbcDConjecture.Transcendence.Geo.Resolution.Geom
import AbcDConjecture.Transcendence.Geo.Resolution.IdealCongruence
import AbcDConjecture.Transcendence.Geo.Resolution.IdealFiltration
import AbcDConjecture.Transcendence.Geo.Resolution.Move
import AbcDConjecture.Transcendence.Geo.Resolution.Place
import AbcDConjecture.Transcendence.Geo.Resolution.Problem
import AbcDConjecture.Transcendence.Geo.Resolution.Probe
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Defs
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Order detected by similarity

Complete the Hironaka trick by providing the probes for
places of schemes.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

open AbcDConjecture _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.AlgebraicGeometry.Scheme
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData

local notation "gen " z:arg => Ideal.span (Set.range z)

variable {k : Type} [Field k] [CharZero k]
variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {f : Y ⟶ X}
  {x : X} {y : Y} {P : Place k}

private lemma extend_ideal (C : Ideal P.A) :
    ∃ I : P.X.IdealSheafData, I.stalk P.x = C := by
  let f := P.X.fromSpecStalk P.x
  have : IsPreimmersion f := inferInstanceAs (IsPreimmersion (P.X.fromSpecStalk P.x))
  have : IsNoetherianRing (P.X.presheaf.stalk P.x) := inferInstanceAs (IsNoetherianRing P.A)
  have : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  let J := Sp.ideal (A := P.X.presheaf.stalk P.x) C
  let I := J.map f
  have hcomap : I.comap f = J := comap_map J f
  refine ⟨I, ?_⟩
  rw [← eval_ptOs I P.x]
  apply Sp.ideal_injective (A := P.X.presheaf.stalk P.x)
  exact (ideal_eval I (P.X.ptOs P.x)).trans hcomap

omit [CharZero k] in
private lemma fg_here (hx : π.SmoothAt x) (I : X.IdealSheafData) :
    FGAt x I.stalk := by
  obtain ⟨U, hxU, h⟩ := hx.nhds
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ π)
  exact (fgAt_comap_iff I U.ι ⟨x, hxU⟩).mp ((I.comap U.ι).fg.fgAt _)

private lemma principal {R : Type} [CommRing R] {H T : Ideal R} (h : Cuts H T) :
    PrincipalCartier ((H ⊔ T).map (Ideal.Quotient.mk H)) := by
  obtain ⟨a, rfl⟩ := h.exists_generator
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton]
  refine ⟨_, mem_nonZeroDivisors_iff_left.mpr ?_, rfl⟩
  intro b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  exact h.cancel_mem rfl

private lemma cuts_bot {R : Type} [CommRing R] {I : Ideal R}
    (h : PrincipalCartier I) : Cuts ⊥ I := by
  obtain ⟨a, ha, rfl⟩ := h
  exact Cuts.of_van (mem_nonZeroDivisors_iff_left.mp ha)

private lemma move_reflects {Q : Place k} (s : Move P Q)
    {H : Ideal P.A} (le : H ≤ s.C)
    (pc : PrincipalCartier (s.C.map (Ideal.Quotient.mk H)))
    (g : Q.A →+* P.A ⧸ H) (e : g.comp s.φ = Ideal.Quotient.mk H) :
    (s.strict H ⊔ s.E).comap s.φ ≤ s.C := by
  have ee : s.E.map g = s.C.map (Ideal.Quotient.mk H) := by
    rw [Move.E, Ideal.map_map, e]
  have eh : (s.strict H).map g = ⊥ := by
    apply (cuts_bot pc).cancel_eq
    rw [← ee, ← Ideal.map_mul, ← s.map_eq le, Ideal.map_map, e, Ideal.map_quotient_self]
    simp
  refine le_trans (Ideal.comap_mono (Ideal.le_comap_map (f := g))) ?_
  rw [Ideal.map_sup, ee, eh, bot_sup_eq, Ideal.comap_comap, e, Ideal.comap_map_mk le]

private lemma support_retract {R : Type} [CommRing R] [IsLocalRing R]
    (q : X.presheaf.stalk x →+* R) [IsLocalHom q]
    (a : Y.pt R) (ea : f.pt a = (X.ptOs x).map q) :
    ∃ h : f a.support = x, a.evalOs.comp (stalkMapAt f _ _ h) = q := by
  have h : f a.support = x := by
    rw [← pt.support_pt, ea, pt.support_map, pt.support_ptOs]
  refine ⟨h, (pt.evalOs'_pt f a _ _ rfl h).symm.trans ?_⟩
  apply ptOs_map_injective x
  erw [pt.ptOs_map_evalOs']
  exact ea

private lemma exists_lift {R : Type} [CommRing R] [IsLocalRing R]
    (q : X.presheaf.stalk x →+* R) [IsLocalHom q] {I : X.IdealSheafData} (b : I.IsBlowup f)
    (pc : PrincipalCartier ((I.stalk x).map q)) :
    ∃ (y : Y) (h : f y = x) (g : Y.presheaf.stalk y →+* R), g.comp (stalkMapAt f _ _ h) = q := by
  have : (I.comap ((X.ptOs x).map q).hom).IsCartier := by
    rw [← ideal_eval, eval_map, eval_ptOs]
    exact Sp.isCartier_ideal _ pc
  let a : Y.pt R := ⟨b.lift _ this⟩
  obtain ⟨h, e⟩ := support_retract q a (f := f) (pt.ext (b.lift_fac _ this))
  exact ⟨_, h, _, e⟩

private lemma watch (hx : π.SmoothAt x) (H C : Ideal (X.presheaf.stalk x)) (le : H ≤ C)
    (hc : Neat (P := site hx) C) (ne : C ≠ ⊤)
    (pc : PrincipalCartier (C.map (Ideal.Quotient.mk H))) :
    ∃ Q, ∃ s : Move (site hx) Q, s.Watch H C := by
  obtain ⟨I, eq⟩ := extend_ideal (P := site hx) C
  change X.IdealSheafData at I
  change I.stalk x = C at eq
  subst C
  obtain ⟨Y, f, b⟩ := I.exists_isBlowup
  obtain ⟨y, e, g, w⟩ : ∃ (y : Y) (h : f y = x)
      (g : Y.presheaf.stalk y →+* X.presheaf.stalk x ⧸ H),
      g.comp (stalkMapAt f _ _ h) = Ideal.Quotient.mk H := by
    have : Nontrivial (X.presheaf.stalk x ⧸ H) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top ne le)
    have : IsLocalRing (X.presheaf.stalk x ⧸ H) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk H) := .of_surjective _ Ideal.Quotient.mk_surjective
    exact exists_lift _ b pc
  subst x
  have fg := fg_here hx I
  have hy := blow_smooth hx b fg hc
  let s := blowMove hx hy rfl b fg hc
  exact ⟨_, s, rfl, move_reflects s le pc g w⟩

private lemma line_of_retract (hx : π.SmoothAt x)
    (h : f y = x) (w : Unit → Y.presheaf.stalk y) (hw : f.Coord y w)
    (g : Y.presheaf.stalk y →+* X.presheaf.stalk x) (e : g.comp (stalkMapAt f _ _ h) = RingHom.id _)
    (gw : ∀ i, g (w i) = 0) :
    ∃ Q, ∃ s : Move (site hx) Q, ∃ T, s.Line T := by
  subst x
  let Q := site (hw.smoothAt.comp hx)
  let s : Move (site hx) Q :=
    { C := ⊤
      neat := neat_top
      φ := (f.stalkMap y).hom
      scalar := site_scalar ..
      passive := fun _ _ _ _ hz => Hom.Coord.precomp hz hw.smoothAt
      isLocal := fun hh => (hh rfl).elim
      changeCoord := fun hh => (hh rfl).elim }
  refine ⟨Q, s, gen w, rfl, ?_, ?_⟩
  · intro H c hc
    by_cases ne : H = ⊤
    · rw [ne, Ideal.map_top, top_sup_eq]; exact clean_top
    obtain ⟨z, hz, rfl⟩ := hc ne
    have hzw : Q.Coord (Sum.elim (s.φ ∘ z) w) := hw.comp hz
    erw [map_gen, ← gen_elim]
    simpa only [Nat.card_sum, Nat.card_fin, Nat.card_unique] using hzw.clean
  · intro H
    change Q.A →+* (site hx).A at g
    change g.comp s.φ = RingHom.id _ at e
    refine le_trans (Ideal.comap_mono (Ideal.le_comap_map (f := g))) ?_
    erw [Ideal.map_sup, Ideal.map_map, Ideal.comap_comap, e,
      Ideal.comap_id, Ideal.map_id, map_gen, sup_le_iff]
    refine ⟨le_rfl, gen_le.mpr fun i => ?_⟩
    have : (g ∘ w) i = 0 := gw i
    exact this.symm ▸ H.zero_mem

private lemma line (hx : π.SmoothAt x) :
    ∃ Q, ∃ s : Move (site hx) Q, ∃ T, s.Line T := by
  obtain ⟨a, e, h⟩ := AffineSpace.exists_pt_raw (X.ptOs x) (fun _ : Unit => 0)
  obtain ⟨he, eq⟩ :=
    support_retract (RingHom.id (X.presheaf.stalk x)) a (e.trans (pt.map_id _).symm)
  exact line_of_retract hx he _ (AffineSpace.chart _).coord _ eq h

lemma has_probes : Probes k where
  line P := line P.smooth
  watch {P H C T} _ e _ cut hc ne := by
    subst C
    exact watch P.smooth H _ le_sup_left hc ne (principal cut)

/-- Orders along accepted centers are intrinsic under similarity. -/
lemma Similar.order_iff {B : Border P} {C : Ideal P.A} {F S : Finset ℕ}
    {c : ℕ} {m : ℕ+} {p q : Problem P m}
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (a : p.Accept C) (n : ℕ) :
    p.I ≤ fil p.H C n ↔ q.I ≤ fil q.H C n :=
  ⟨sim.order_of_probes has_probes hp hq center a,
    sim.symm.order_of_probes has_probes hq hp center ((sim.accept center).mp a)⟩

end AbcDConjecture.Transcendence.Resolution
