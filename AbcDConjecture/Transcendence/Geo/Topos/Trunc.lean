/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Trunc
public import AbcDConjecture.Transcendence.Geo.Topos.AbArrow
public import AbcDConjecture.Transcendence.Geo.Topos.AbSingle
public import AbcDConjecture.Transcendence.Geo.Topos.Cohomology
public import AbcDConjecture.Transcendence.Geo.Topos.GodExact
public import AbcDConjecture.Transcendence.Geo.Topos.RpushExact
public import AbcDConjecture.Transcendence.Geo.Topos.Subcomplex
import Mathlib.Logic.Function.Basic

/-!
# Truncations for complexes of sheaves

Follows `Cx.Trunc`, by lifting results on stalks.

* `X.truncLE n` clever ≤ n as subcomplex; `X.truncGE n` clever ≥
  as quotient by `X.truncGEKer n`. `truncLE.shortExact`:
  `0 → (X.truncGEKer n).cx → (X.truncLE n).cx → (X.H n).single n → 0`.
  `truncGEKer.qiso_inclusion`: clever ≤ n−1 to that kernel.
* `X.cut n` stupid ≥; quotient the stupid <. `cut.shortExact`
  with `(X.term n).single n`.
* Functorial via `f.restrict (...mapsTo f n)` etc. on arrows; on
  ordinary homs, `...mapsTo'`. All compatible with scalar actions.
-/

@[expose] public section

noncomputable section
open Function

namespace AbcDConjecture.Transcendence

variable {S : Site} {T : Site}

namespace CxSh

variable {X : CxSh S} {X' : CxSh S} {Y : CxSh T}
variable {i j n : ℤ} {K : Type*} [Ring K]

def IsLE (X : CxSh S) (n : ℤ) : Prop := ∀ p, (X.stalk p).IsLE n
def IsHLE (X : CxSh S) (n : ℤ) : Prop := ∀ p, (X.stalk p).IsHLE n
def IsHGE (X : CxSh S) (n : ℤ) : Prop := ∀ p, (X.stalk p).IsHGE n

def BoundedAbove (X : CxSh S) : Prop := ∃ n, X.IsLE n
def Bounded (X : CxSh S) : Prop := X.BoundedBelow ∧ X.BoundedAbove

lemma IsLE.H (h : X.IsLE n) : X.IsHLE n := fun p => (h p).H
lemma IsGE.H (h : X.IsGE n) : X.IsHGE n := fun p => (h p).H

namespace Subcomplex

variable (A : X.Subcomplex)

lemma isLE_cx (h : X.IsLE n) : A.cx.IsLE n :=
  fun p i hi => have := h p i hi; (A.ι_injective p i).subsingleton

end Subcomplex

/-! ## Clever truncations -/

@[implicit_reducible]
def truncLE (X : CxSh S) (n : ℤ) : X.Subcomplex where
  stalk p := (X.stalk p).truncLE n
  isOpen i := by
    rcases lt_trichotomy i n with h | rfl | h
    · simp_rw [Cx.truncLE.obj_of_lt h]
      exact (X.sheets i).open_true
    · simp_rw [Cx.truncLE.obj_eq]
      exact X.cycles_open i
    · simp_rw [Cx.truncLE.obj_of_gt h]
      exact (AbSh.Hom.id (X.term i)).kernel_open

@[implicit_reducible]
def truncGEKer (X : CxSh S) (n : ℤ) : X.Subcomplex where
  stalk p := (X.stalk p).truncGEKer n
  isOpen i := by
    rcases lt_trichotomy i n with h | rfl | h
    · simp_rw [Cx.truncGEKer.obj_of_lt h]
      exact (X.sheets i).open_true
    · simp_rw [Cx.truncGEKer.obj_eq]
      exact X.boundaries_open i
    · simp_rw [Cx.truncGEKer.obj_of_gt h]
      exact (AbSh.Hom.id (X.term i)).kernel_open

abbrev truncGE (X : CxSh S) (n : ℤ) : CxSh S := (X.truncGEKer n).quot

namespace truncLE

instance [X.Scalar K] : (X.truncLE n).Stable K :=
  ⟨fun p => (inferInstance : ((X.stalk p).truncLE n).Stable K)⟩

lemma mapsTo (f : X.Arrow Y) (n : ℤ) :
    f.MapsTo (X.truncLE n) (Y.truncLE n) :=
  fun p => Cx.truncLE.mapsTo (f.app p) n

lemma mapsTo' (f : X.Hom X') (n : ℤ) :
    f.MapsTo (X.truncLE n) (X'.truncLE n) :=
  mapsTo f.arrow n

lemma mono (h : i ≤ j) : X.truncLE i ≤ X.truncLE j :=
  fun _ => Cx.truncLE.mono h

lemma le {A : X.Subcomplex} (h : A.cx.IsLE n) : A ≤ X.truncLE n :=
  fun p => Cx.truncLE.le (h p)

def lift (f : X'.Hom X) (h : X'.IsLE n) : X'.Hom (X.truncLE n).cx :=
  (X.truncLE n).lift f (fun p _ => Cx.truncLE.of_isLE _ (h p))

@[implicit_reducible]
def liftArrow (f : Y.Arrow X) (h : Y.IsLE n) : Y.Arrow (X.truncLE n).cx :=
  (X.truncLE n).liftArrow f (fun p _ => Cx.truncLE.of_isLE _ (h (f.base p)))

def proj (X : CxSh S) (n : ℤ) :
    (X.truncLE n).cx.Hom ((X.H n).single n) where
  app p := Cx.truncLE.proj (X.stalk p) n
  map i := by
    intro U s hs
    by_cases h : i = n
    · subst i
      change (X.H n).sheets.Good (fun p x =>
        Cx.single.val ((Cx.truncLE.proj (X.stalk p) n).f n (s p x)))
      exact (X.good_cl n ((X.truncLE n).ι.map n hs)
        (fun p x => Cx.truncLE.cycle_val (X := X.stalk p) (s p x))).congr
          fun p x => (Cx.truncLE.val_proj (X := X.stalk p) (s p x)).symm
    · exact ((((X.H n).single n).sheets i).good_zero U).congr
        (fun _ _ => (Cx.single.subsingleton h).elim ..)

@[simp] lemma linear_proj [X.Scalar K] : (proj X n).Linear K :=
  fun _ => Cx.truncLE.linear_proj

end truncLE

namespace truncGEKer

instance [X.Scalar K] : (X.truncGEKer n).Stable K :=
  ⟨fun p => (inferInstance : ((X.stalk p).truncGEKer n).Stable K)⟩

lemma mapsTo (f : X.Arrow Y) (n : ℤ) :
    f.MapsTo (X.truncGEKer n) (Y.truncGEKer n) :=
  fun p => Cx.truncGEKer.mapsTo (f.app p) n

lemma mapsTo' (f : X.Hom X') (n : ℤ) :
    f.MapsTo (X.truncGEKer n) (X'.truncGEKer n) :=
  mapsTo f.arrow n

lemma le : X.truncGEKer n ≤ X.truncLE n :=
  fun _ => Cx.truncGEKer.le

lemma of_lt (h : i < n) : X.truncLE i ≤ X.truncGEKer n :=
  fun _ => Cx.truncGEKer.of_lt h

lemma mono (h : i ≤ j) : X.truncGEKer i ≤ X.truncGEKer j :=
  fun _ => Cx.truncGEKer.mono h

lemma qiso_inclusion (h : i + 1 = n) :
    (Subcomplex.inclusion (of_lt (X := X) (by omega : i < n))).Qiso :=
  fun _ => Cx.truncGEKer.qiso_inclusion h

end truncGEKer

lemma truncLE.shortExact (X : CxSh S) (n : ℤ) :
    ShortExact (Subcomplex.inclusion truncGEKer.le) (proj X n) :=
  fun p => Cx.truncLE.shortExact (X.stalk p) n

namespace truncGE

@[implicit_reducible]
def descArrow (f : X.Arrow Y) (h : Y.IsGE n) : (X.truncGE n).Arrow Y :=
  (X.truncGEKer n).descArrow f (fun p _ _ => Cx.truncGEKer.of_isGE _ (h p))

def incl (X : CxSh S) (n : ℤ) :
    ((X.H n).single n).Hom (X.truncGE n) where
  app p := Cx.truncGE.incl (X.stalk p) n
  map i := ((truncLE.proj X n).map i).of_surjective
    (fun p => (truncLE.shortExact X n p).surj i)
    (fun _ s hs => (((X.truncGEKer n).π.comp (X.truncLE n).ι).map i hs).congr fun p x =>
      congrArg (fun f => Cx.Hom.f f i (s p x)) (Cx.truncGE.diamond (X := X.stalk p) n).symm)

@[simp] lemma linear_incl [X.Scalar K] : (incl X n).Linear K :=
  fun _ => Cx.truncGE.linear_incl

end truncGE

/-! ## Stupid truncations -/

@[implicit_reducible]
def cut (X : CxSh S) (n : ℤ) : X.Subcomplex where
  stalk p := (X.stalk p).cut n
  isOpen i := (X.term i).open_supported _

namespace cut

instance [X.Scalar K] : (X.cut n).Stable K :=
  ⟨fun p => (inferInstance : ((X.stalk p).cut n).Stable K)⟩

lemma mapsTo (f : X.Arrow Y) (n : ℤ) :
    f.MapsTo (X.cut n) (Y.cut n) :=
  fun p => Cx.cut.mapsTo (f.app p) n

lemma mapsTo' (f : X.Hom X') (n : ℤ) :
    f.MapsTo (X.cut n) (X'.cut n) :=
  mapsTo f.arrow n

lemma isGE : (X.cut n).cx.IsGE n :=
  fun _ => Cx.cut.isGE

lemma antitone (h : i ≤ j) : X.cut j ≤ X.cut i :=
  fun _ => Cx.cut.antitone h

def proj (X : CxSh S) (n : ℤ) :
    (X.cut n).cx.Hom ((X.term n).single n) :=
  ((X.cut n).ι.term n).liftSingle
    (fun p x hx => by rw [((isGE p).bdry_iff x).mp hx, map_zero])

@[simp] lemma linear_proj [X.Scalar K] : (proj X n).Linear K :=
  fun _ => Cx.cut.linear_proj

lemma naturality (f : X.Arrow Y) (n : ℤ) :
    ((f.term n).single n).comp (proj X n).arrow =
      (proj Y n).arrow.comp (f.restrict (mapsTo f n)) :=
  Arrow.ext ((Geom.id_comp f.base).trans (Geom.comp_id _).symm)
    (fun p => heq_of_eq (Cx.cut.naturality (f.app p) n))

lemma shortExact (X : CxSh S) (h : i + 1 = j) :
    ShortExact (Subcomplex.inclusion (antitone (by omega : i ≤ j))) (proj X i) :=
  fun p => Cx.cut.shortExact (X.stalk p) h

lemma ι_bijective (h : X.IsGE n) (p : S.pt) (j : ℤ) :
    Bijective (((X.cut n).ι.app p).f j) := by
  rcases lt_or_ge j n with hj | hj
  · exact Cx.bijective_of_subsingletons _ (isGE p j hj) (h p j hj)
  · exact Cx.cut.val_bijective hj

lemma ι_qiso (h : X.IsGE n) : (X.cut n).ι.Qiso :=
  fun p => Cx.Hom.qiso_of_bijective _ (ι_bijective h p)

lemma zero_of_lt (h : X.IsLE i) (e : i < n) (p : S.pt) (j : ℤ) :
    Subsingleton ((((X.cut n).cx).stalk p).E j) := by
  rcases lt_or_ge j n with hj | hj
  · exact isGE p j hj
  · exact (X.cut n).isLE_cx h p j (e.trans_le hj)

end cut

/-- Naturality including on both short exact sequences above. -/
lemma Arrow.restrict_inclusion (f : X.Arrow Y)
    {A A' : X.Subcomplex} {B B' : Y.Subcomplex}
    (a : A ≤ A') (b : B ≤ B') (h : f.MapsTo A B) (h' : f.MapsTo A' B') :
    (f.restrict h').comp (Subcomplex.inclusion a).arrow =
      (Subcomplex.inclusion b).arrow.comp (f.restrict h) :=
  ext ((Geom.id_comp f.base).trans (Geom.comp_id _).symm)
    (fun _ => .refl _)

end CxSh
end AbcDConjecture.Transcendence
