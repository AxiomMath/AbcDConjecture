/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.Ordinary
public import AbcDConjecture.Transcendence.Geo.QC.BaseChange

/-!
# Base change of Ω

We formulate base change for theories of differentials via `IsBC`, and
give a general comparison with ordinary differentials:
if ordinary differentials base-change, the prelog map is strict, and no
new constraints of vanishing-on-log-constants arise, then log differentials
base-change. The last condition is empty in most cases; for differentials
relative to some base, it follows from strictness of the map on bases.

This yields in particular invariance under logification.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Diff

open Prelog Function

universe u v w z

variable {A : Type u} {B : Type w} {C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {P : Prelog.{u, v} A} {Q : Prelog.{w, z} B} {R : Prelog C} {f : A →+* B} {g : B →+* C}

structure OmegaBC (D : Diff P) (E : Diff Q) (φ : P.Hom Q f) : Prop where
  allows : D.Allows E φ
  bc : IsBC f allows.omegaMap

variable {D : Diff P} {E : Diff Q} {F : Diff R} {φ : P.Hom Q f} {ψ : Q.Hom R g}

namespace OmegaBC

lemma id (D : Diff P) : D.OmegaBC D (.id _) :=
  ⟨.id D, by rw [Allows.omegaMap_id]; exact .id⟩

lemma comp (k : E.OmegaBC F ψ) (h : D.OmegaBC E φ) :
    D.OmegaBC F (ψ.comp φ) where
  allows := k.allows.comp h.allows
  bc := (k.bc.comp h.bc).congr rfl (fun x => (k.allows.omegaMap_comp h.allows x).symm)

lemma ofEq (h : D.OmegaBC E φ) {f' : A →+* B} {φ' : P.Hom Q f'}
    (e : f = f') (e' : φ.map = φ'.map) : D.OmegaBC E φ' := by
  cases e; cases Prelog.Hom.ext e'; exact h

lemma ext (h : D.OmegaBC E φ) {N : Type*} [AddCommGroup N] [Module C N]
    {u v : E.Omega →ₛₗ[g] N}
    (dx : ∀ x, u (E.dx (f x)) = v (E.dx (f x)))
    (dlog : ∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) : u = v := by
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  have e : u.comp h.allows.omegaMap = v.comp h.allows.omegaMap :=
    omega_ext (by simp only [LinearMap.comp_apply, Allows.omegaMap_dx]; exact dx)
      (by simp only [LinearMap.comp_apply, Allows.omegaMap_dlog]; exact dlog)
  exact h.bc.ext (DFunLike.congr_fun e)

lemma extend (h : D.OmegaBC E φ) {N : Type*} [AddCommGroup N] [Module B N]
    {δ : A → N} {τ : P.M → N} (d : D.IsDeriv f δ τ) :
    ∃ δ' τ', E.IsDeriv (RingHom.id B) δ' τ' ∧ (∀ x, δ' (f x) = δ x) ∧
      (∀ x, τ' (φ.map x) = τ x) := by
  obtain ⟨l, hl⟩ := h.bc.exists_lift d.lift
  refine ⟨_, _, E.isDeriv.map l, fun x => ?_, fun x => ?_⟩
  · rw [← h.allows.omegaMap_dx, hl, d.lift_dx]
  · rw [← h.allows.omegaMap_dlog, hl, d.lift_dlog]

lemma criterion (a : D.Allows E φ)
    (extend : ∀ (N : Type (max u v w z)) [AddCommGroup N] [Module B N]
      (δ : A → N) (τ : P.M → N), D.IsDeriv f δ τ →
      ∃ δ' τ', E.IsDeriv (RingHom.id B) δ' τ' ∧ (∀ x, δ' (f x) = δ x) ∧
        (∀ x, τ' (φ.map x) = τ x))
    (ext : ∀ (N : Type (max u v w z)) [AddCommGroup N] [Module B N]
      (u v : E.Omega →ₗ[B] N),
      (∀ x, u (E.dx (f x)) = v (E.dx (f x))) →
      (∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) → u = v) :
    D.OmegaBC E φ := by
  refine ⟨a, IsBC.of_lift_unique _ ?_⟩
  intro N _ _ u
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup B
  obtain ⟨δ, τ, d, e, t⟩ := extend N _ _ (D.isDeriv.map u)
  have he : d.lift.comp a.omegaMap = u :=
    omega_ext (by simp [e]) (by simp [t])
  have he' : ∀ x, d.lift (a.omegaMap x) = u x := DFunLike.congr_fun he
  refine ⟨_, he', fun v hv => ext N _ _ ?_ ?_⟩
  · intro x
    rw [← a.omegaMap_dx, hv, he']
  · intro x
    rw [← a.omegaMap_dlog, hv, he']

/-- If base change for ordinary differentials, strictness, and
no new log constants constraint, then base change. -/
lemma of_strict
    (b : D.ordinary.OmegaBC E.ordinary (trivHom _ f))
    (s : φ.IsStrict)
    (a : D.Allows E φ)
    (log : ∀ (N : Type (max u v w z)) [AddCommGroup N] [Module B N]
      (δ : B → N) (τ : Q.M → N),
      E.IsOrd (RingHom.id B) δ → LogPart Q (RingHom.id B) δ τ →
      (∀ x, D.logConst x → τ (φ.map x) = 0) → ∀ y, E.logConst y → τ y = 0) :
    D.OmegaBC E φ := by
  apply criterion a
  · intro N _ _ δ τ d
    obtain ⟨δ', _, d', e, _⟩ := b.extend d.isOrd.ordinary
    have h := ordinary_isOrd.mp d'.isOrd
    have l : LogPart P f (fun x => δ' (f x)) τ := by rw [funext e]; exact d.logPart
    obtain ⟨τ', l', e'⟩ := h.exists_logPart s l
    refine ⟨_, _, h.combine l' (log _ _ _ h l' ?_), e, e'⟩
    exact fun x hx => (e' x).trans (d.logConst hx)
  · intro N _ _ u v dx dl
    refine omega_ext_strict s ?_ dl
    have e : u.comp E.ordinary_allows.omegaMap = v.comp E.ordinary_allows.omegaMap :=
      b.ext (by simp [dx]) (by simp)
    intro x
    simpa using DFunLike.congr_fun e (E.ordinary.dx x)

end OmegaBC

section Relative

variable {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀]
variable {i : A₀ →+* A} {j : B₀ →+* B} {g₀ : A₀ →+* B₀}
variable {P₀ : Prelog A₀} {Q₀ : Prelog B₀}

lemma allows_rel_square {a : P₀.Hom P i} {b : Q₀.Hom Q j}
    (φ₀ : P₀.Hom Q₀ g₀) (e : ∀ x, f (i x) = j (g₀ x))
    (h : ∀ x, φ.map (a.map x) = b.map (φ₀.map x)) :
    (rel a).Allows (rel b) φ :=
  allows_rel (by simp [e]) (by simp [h])

lemma OmegaBC.rel
    (hb : (over (triv A) i).OmegaBC (over (triv B) j) (trivHom _ f))
    {a : P₀.Hom P i} {b : Q₀.Hom Q j}
    (φ₀ : P₀.Hom Q₀ g₀) (e : ∀ x, f (i x) = j (g₀ x))
    (h : ∀ x, φ.map (a.map x) = b.map (φ₀.map x))
    (s : φ.IsStrict) (s₀ : φ₀.IsStrict) :
    (rel a).OmegaBC (rel b) φ := by
  refine of_strict hb s (allows_rel_square φ₀ e h) ?_
  intro N _ _ δ τ d l hs
  rintro _ ⟨y, rfl⟩
  have k (x) : τ (b.map (φ₀.map x)) = 0 := by
    rw [← h]; exact hs _ ⟨_, rfl⟩
  exact (l.comp b).zero_of_strict s₀ (fun x => d.const ⟨_, rfl⟩) k y

end Relative

end AbcDConjecture.Transcendence.Diff
