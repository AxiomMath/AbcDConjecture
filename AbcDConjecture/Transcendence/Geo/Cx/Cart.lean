/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Fiber
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Abel

/-!
# Fiber sequences and homotopy cartesian squares

* `FiberSeq f g H` for a sequence X → Y → Z with nullhomotopy H
  and `fiber.lift` a quasi-isomorphism. Long exact sequence.
* `IsCart t l r b` (top, left, right, bottom): strictly commuting
  square which is homotopy cartesian (row-fibers quasi-isomorphic).
  Flipping, pasting, cubes; Mayer–Vietoris sequence.
* `fiber.triple`: long exact sequence of three fibers.
-/

@[expose] public section
noncomputable section

open Function
universe u v w s u' v' w' s'

namespace AbcDConjecture.Transcendence.Cx

variable {A : Cx.{u}} {B : Cx.{v}} {C : Cx.{w}} {D : Cx.{s}}
  {A' : Cx.{u'}} {B' : Cx.{v'}} {C' : Cx.{w'}} {D' : Cx.{s'}}
  {R : Type*} [Ring R] {i j : ℤ}

section
variable {f : A ⟶ₖ B}

lemma Hom.Qiso.acyclic_iff (h : f.Qiso) : A.Acyclic ↔ B.Acyclic :=
  forall_congr' fun i => (Equiv.ofBijective _ (h i)).subsingleton_congr

lemma qiso_iff_square {f' : A' ⟶ₖ B'} {a : A ⟶ₖ A'} {b : B ⟶ₖ B'}
    (sq : f'.comp a = b.comp f) (ha : a.Qiso) (hb : b.Qiso) :
    f.Qiso ↔ f'.Qiso := by
  constructor
  · intro h; apply ha.cancel_right; rw [sq]; exact hb.comp h
  · intro h; apply hb.cancel_left; rw [← sq]; exact h.comp ha

def Hom.Qiso.equiv (hf : f.Qiso) (i : ℤ) : A.H i ≃+ B.H i :=
  AddEquiv.ofBijective _ (hf i)

end

/-! ## Fiber sequences -/

/-- Homotopy fiber sequence. -/
structure FiberSeq (f : A ⟶ₖ B) (g : B ⟶ₖ C) (H : Homotopy (g.comp f) 0) : Prop where
  qiso : (fiber.lift f H).Qiso

section
variable {f : A ⟶ₖ B} {g : B ⟶ₖ C} {H : Homotopy (g.comp f) 0}

namespace FiberSeq

def δ (s : FiberSeq f g H) ⦃i j⦄ (h : i + 1 = j) : C.H i →+ A.H j :=
  (s.qiso.equiv j).symm.toAddMonoidHom.comp (fiber.δ g h)

variable (s : FiberSeq f g H)

lemma lift_δ (h : i + 1 = j) (x : C.H i) :
    (fiber.lift f H).H j (s.δ h x) = fiber.δ g h x :=
  (s.qiso.equiv j).apply_symm_apply _

lemma les : LES f.H g.H s.δ where
  left i j h x := by
    nth_rw 1 [← fiber.π_lift f H, Hom.comp_H, AddMonoidHom.comp_apply, (fiber.les g).left h]
    simp_rw [Set.mem_range, ← s.lift_δ, (s.qiso j).1.eq_iff]
  mid i x := by
    rw [(fiber.les g).mid i, ← fiber.π_lift f H, Hom.comp_H, AddMonoidHom.coe_comp,
      (s.qiso i).2.range_comp]
  right i j h x := by
    rw [← (s.qiso j).1.eq_iff, s.lift_δ, map_zero]
    exact (fiber.les g).right h x

variable {f' : A' ⟶ₖ B'} {g' : B' ⟶ₖ C'} {H' : Homotopy (g'.comp f') 0}
  (s' : FiberSeq f' g' H')
  (a : A ⟶ₖ A') (b : B ⟶ₖ B') (c : C ⟶ₖ C')
  (l : f'.comp a = b.comp f)
  (r : g'.comp b = c.comp g)
  (t : ∀ i x, H'.s i (a.f i x) = c.f _ (H.s i x))
include l r t

lemma lift_naturality :
    (fiber.lift f' H').comp a = (fiber.map b c r).comp (fiber.lift f H) := by
  ext i x
  · exact congrArg (fun u => u.f i x) l
  · exact t i x

lemma naturality (h : i + 1 = j) (x : C.H i) :
    s'.δ h (c.H i x) = a.H j (s.δ h x) := by
  apply (s'.qiso j).1
  rw [s'.lift_δ, fiber.naturality b c r,
    ← AddMonoidHom.comp_apply _ (a.H j), ← Hom.comp_H,
    lift_naturality a b c l r t, Hom.comp_H, AddMonoidHom.comp_apply, s.lift_δ]

end FiberSeq

lemma fiber.fiberSeq (g : B ⟶ₖ C) : FiberSeq (π g) g (homotopy g) :=
  ⟨Hom.qiso_id⟩

lemma fiber.fiberSeq_δ (g : B ⟶ₖ C) (h : i + 1 = j) :
    (fiberSeq g).δ h = fiber.δ g h := by
  ext x
  have := (fiberSeq g).lift_δ h x
  exact (by simpa using show (Hom.id _).H j _ = _ from this)

lemma ShortExact.fiberSeq (m : ShortExact f g) :
    FiberSeq f g (Homotopy.ofEq m.comp_eq_zero) :=
  ⟨m.qiso_toFiber⟩

end

/-! ## Cartesian squares -/

/-- A strictly commuting homotopy cartesian square. -/
structure IsCart (t : A ⟶ₖ B) (l : A ⟶ₖ C) (r : B ⟶ₖ D) (b : C ⟶ₖ D) : Prop where
  comm : r.comp t = b.comp l
  qiso : (fiber.map l r comm.symm).Qiso

variable {t : A ⟶ₖ B} {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D}

namespace fiber
variable (sq : b.comp l = r.comp t)

/-- Swap iterated fibers. -/
def swap (sq : b.comp l = r.comp t) :
    fiber (map l r sq) ⟶ₖ fiber (map t b sq.symm) where
  f _ := {
    toFun := fun x => mk (mk (fst (fst x)) (fst (snd x))) (mk (snd (fst x)) (-snd (snd x)))
    map_zero' := by ext <;> simp
    map_add' := by
      intros
      ext <;> simp only [map_add, neg_add, fst_mk, snd_mk] }
  comm _ _ := by
    ext <;> simp
    abel

@[simp] lemma swap_f_apply (x : (fiber (map l r sq)).E i) :
    (swap sq).f i x =
      mk (mk (fst (fst x)) (fst (snd x))) (mk (snd (fst x)) (-snd (snd x))) := rfl

@[simp] lemma swap_swap : (swap sq.symm).comp (swap sq) = Hom.id _ := by
  ext <;> simp

lemma qiso_swap : (swap sq).Qiso :=
  Hom.qiso_of_bijective _ fun i => by
    have hl : LeftInverse ((swap sq.symm).f i) ((swap sq).f i) :=
      fun x => congrArg (fun u => u.f i x) (swap_swap sq)
    have hr : RightInverse ((swap sq.symm).f i) ((swap sq).f i) :=
      fun x => congrArg (fun u => u.f i x) (swap_swap sq.symm)
    exact ⟨hl.injective, hr.surjective⟩

end fiber

namespace IsCart

lemma flip (m : IsCart t l r b) : IsCart l t b r :=
  ⟨m.comm.symm, fiber.acyclic_iff.mp
    ((fiber.qiso_swap m.comm.symm).acyclic_iff.mp (fiber.acyclic_iff.mpr m.qiso))⟩

end IsCart

/-! ## Mayer–Vietoris -/

namespace MV

def diff (r : B ⟶ₖ D) (b : C ⟶ₖ D) : B.prod C ⟶ₖ D :=
  r.comp (prod.π₁ _ _) - b.comp (prod.π₂ _ _)

@[simp] lemma diff_f (r : B ⟶ₖ D) (b : C ⟶ₖ D) (x : (B.prod C).E i) :
    (diff r b).f i x = r.f i (prod.fst x) - b.f i (prod.snd x) := rfl

lemma diff_lift : (diff r b).comp (prod.lift t l) = r.comp t - b.comp l := rfl

lemma zero (sq : r.comp t = b.comp l) : (diff r b).comp (prod.lift t l) = 0 := by
  rw [diff_lift, sq, sub_self]

open fiber

def map (sq : r.comp t = b.comp l) : A ⟶ₖ fiber (diff r b) :=
  lift _ (Homotopy.ofEq (zero sq))

@[simp] lemma map_f (sq : r.comp t = b.comp l) (x : A.E i) :
    (map sq).f i x = fiber.mk (prod.mk (t.f i x) (l.f i x)) 0 := rfl

private def pivot (sq : r.comp t = b.comp l) :
    fiber (fiber.map l r sq.symm) ⟶ₖ fiber (map sq) where
  f _ := {
    toFun := fun x => fiber.mk (fst (fst x))
      (fiber.mk (prod.mk (snd (fst x)) (fst (snd x))) (-snd (snd x)))
    map_zero' := by ext <;> simp
    map_add' := by
      intros
      ext <;> simp only [map_add, neg_add, fst_mk, snd_mk, prod.fst_mk, prod.snd_mk] }
  comm _ _ := by ext <;> simp; abel

private lemma bijective_pivot (sq : r.comp t = b.comp l) (i : ℤ) :
    Bijective ((pivot sq).f i) := by
  let g (x : (fiber (map sq)).E i) : (fiber (fiber.map l r sq.symm)).E i :=
    fiber.mk (fiber.mk (fst x) (prod.fst (fst (snd x))))
      (fiber.mk (prod.snd (fst (snd x))) (-snd (snd x)))
  have hl : LeftInverse g ((pivot sq).f i) := by intro; ext <;> simp [pivot, g]
  have hr : RightInverse g ((pivot sq).f i) := by intro; ext <;> simp [pivot, g]
  exact ⟨hl.injective, hr.surjective⟩

lemma isCart_iff (sq : r.comp t = b.comp l) :
    IsCart t l r b ↔ (map sq).Qiso := by
  rw [← acyclic_iff, ← (Hom.qiso_of_bijective _ (bijective_pivot sq)).acyclic_iff, acyclic_iff]
  exact ⟨fun m => m.qiso, fun h => ⟨sq, h⟩⟩

end MV

namespace IsCart
open MV

lemma mv (m : IsCart t l r b) :
    FiberSeq (prod.lift t l) (diff r b) (Homotopy.ofEq (zero m.comm)) :=
  ⟨(isCart_iff m.comm).mp m⟩

lemma of_shortExact (s : ShortExact (prod.lift t l) (diff r b)) : IsCart t l r b := by
  have sq := s.comp_eq_zero
  rw [diff_lift, sub_eq_zero] at sq
  exact (isCart_iff sq).mpr s.qiso_toFiber

/-- Mayer–Vietoris boundary (difference map is right minus bottom). -/
def δ (m : IsCart t l r b) ⦃i j⦄ (h : i + 1 = j) : D.H i →+ A.H j := m.mv.δ h

variable (m : IsCart t l r b)

lemma les : LES (prod.lift t l).H (diff r b).H m.δ := m.mv.les

private lemma lift_eq (x : A.H i) :
    prod.HEquiv B C i ((prod.lift t l).H i x) = (t.H i x, l.H i x) := by
  rw [prod.HEquiv_apply, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Hom.comp_H, ← Hom.comp_H, prod.π₁_lift, prod.π₂_lift]

lemma left_exact (h : i + 1 = j) (x : A.H j) :
    t.H j x = 0 ∧ l.H j x = 0 ↔ ∃ z, m.δ h z = x := by
  rw [← Set.mem_range, ← m.les.left h,
    ← (prod.HEquiv B C j).injective.eq_iff (a := (prod.lift t l).H j x),
    lift_eq, map_zero]
  rw [Prod.ext_iff]; rfl

include m in
lemma joint_inj (h : i + 1 = j) (hD : Subsingleton (D.H i)) {x y : A.H j}
    (e : t.H j x = t.H j y) (k : l.H j x = l.H j y) : x = y := by
  obtain ⟨z, hz⟩ := (m.left_exact h (x - y)).mp (by simp [e, k])
  rw [← sub_eq_zero, ← hz, hD.elim z 0, map_zero]

end IsCart

/-! ## Squares in fiber sequences -/

section

variable {f : A ⟶ₖ B} {g : B ⟶ₖ C} {f' : A' ⟶ₖ B'} {g' : B' ⟶ₖ C'}
  (a : A ⟶ₖ A') (u : B ⟶ₖ B') (c : C ⟶ₖ C')
  (L : f'.comp a = u.comp f) (S : g'.comp u = c.comp g)

include L S

lemma FiberSeq.isCart_iff {H : Homotopy (g.comp f) 0} {H' : Homotopy (g'.comp f') 0}
    (s : FiberSeq f g H) (s' : FiberSeq f' g' H')
    (k : ∀ i x, H'.s i (a.f i x) = c.f _ (H.s i x)) :
    IsCart g u c g' ↔ a.Qiso := by
  have e := qiso_iff_square (lift_naturality a u c L S k).symm s.qiso s'.qiso
  exact ⟨fun m => e.mpr m.qiso, fun h => ⟨S.symm, e.mp h⟩⟩

lemma ShortExact.isCart_right_iff (s : ShortExact f g) (s' : ShortExact f' g') :
    IsCart g u c g' ↔ a.Qiso :=
  FiberSeq.isCart_iff a u c L S s.fiberSeq s'.fiberSeq (by simp)

omit L in
lemma fiber.isCart_π_iff :
    IsCart (π g) (map u c S) u (π g') ↔ c.Qiso := by
  rw [ShortExact.isCart_right_iff (c.shift _) _ _ (map_ι u c S).symm (π_map u c S)
    (shortExact g) (shortExact g'), Hom.qiso_shift]

end

/-! ## The long exact sequence of a triple -/

namespace fiber

variable {f : A ⟶ₖ B} {g : B ⟶ₖ C} {p : A ⟶ₖ C}
  (w : g.comp f = p)

namespace Triple

def left (w : g.comp f = p) : fiber f ⟶ₖ fiber p := map (Hom.id _) g (by rw [w]; rfl)
def right (w : g.comp f = p) : fiber p ⟶ₖ fiber g := map f (Hom.id _) (by rw [w]; rfl)

def null (w : g.comp f = p) : Homotopy ((right w).comp (left w)) 0 where
  s _ := {
    toFun := fun x => mk (snd x) 0
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp }
  s_d _ _ := by
    ext <;> simp [right, left]

lemma cart : IsCart (right w) (π p) (π g) f :=
  ((isCart_π_iff f (Hom.id _) (by simpa using w)).mpr Hom.qiso_id).flip

lemma seq : FiberSeq (left w) (right w) (null w) := by
  refine ⟨(cart w).qiso.cancel_left ?_⟩
  exact Hom.qiso_id

lemma δ_eq (h : i + 1 = j) (x : (fiber g).H i) :
    (seq w).δ h x = δ f h ((π g).H i x) := by
  have e := (seq w).naturality (fiberSeq f) (Hom.id _) (π p) (π g)
    rfl (cart w).comm.symm (fun _ _ => rfl) h x
  simpa only [Hom.id_H, AddMonoidHom.id_apply, fiberSeq_δ] using e.symm

end Triple

/-- The fiber triple long exact sequence. -/
lemma triple : LES
    (map (Hom.id _) g (show p.comp _ = g.comp f by rw [w]; rfl)).H
    (map f (Hom.id _) (show g.comp f = (Hom.id _).comp p by rw [w]; rfl)).H
    (fun _ _ h => (δ f h).comp ((π g).H _)) := by
  have eq : (fun ⦃i j⦄ (h : i + 1 = j) => (δ f h).comp ((π g).H _)) =
      (Triple.seq w).δ := by
    funext i j h
    exact AddMonoidHom.ext (fun x => (Triple.δ_eq w h x).symm)
  rw [eq]
  exact (Triple.seq w).les

end fiber
end AbcDConjecture.Transcendence.Cx
