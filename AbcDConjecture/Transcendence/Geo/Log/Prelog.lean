/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Pre-log structures

A pre-log structure on `A` consists of a commutative monoid and a monoid map into the
multiplicative monoid of `A`. It is a log structure if units lift uniquely. A pre-log homomorphism
over `f` is a monoid map compatible with the ring map `f`.

A pre-log ring specifies both the ring and its pre-log structure. A morphism specifies the
compatible maps on both.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence

universe u v

/-- A pre-log structure on a ring. -/
structure Prelog (A : Type u) [CommRing A] where
  /-- The underlying monoid. -/
  M : Type v
  [monoid : CommMonoid M]
  /-- The structure map into the multiplicative monoid of the ring. -/
  α : M →* A

attribute [instance] Prelog.monoid

namespace Prelog

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- A map of pre-log structures over a fixed ring homomorphism `f`. -/
@[ext]
structure Hom (P : Prelog A) (Q : Prelog B) (f : A →+* B) where
  /-- The map of the underlying monoids. -/
  map : P.M →* Q.M
  /-- The monoid map and ring map commute with the structure maps. -/
  comm (m : P.M) : Q.α (map m) = f (P.α m)

attribute [simp] Hom.comm

/-- A log structure: every unit has a unique lift. -/
def IsLog (P : Prelog A) : Prop :=
  ∀ u : Aˣ, ∃! m : P.M, P.α m = u

namespace Hom

variable {P : Prelog A} {Q : Prelog B} {R : Prelog C}
variable {f : A →+* B} {g : B →+* C}

/-- The identity map of a pre-log structure. -/
def id (P : Prelog A) : Hom P P (RingHom.id A) :=
  ⟨MonoidHom.id _, fun _ => rfl⟩

/-- The identity pre-log map acts by the identity on the monoid. -/
@[simp] lemma id_map (P : Prelog A) : (id P).map = MonoidHom.id _ := rfl

/-- Composition of pre-log maps over the composite ring homomorphism. -/
def comp (ψ : Hom Q R g) (φ : Hom P Q f) : Hom P R (g.comp f) :=
  ⟨ψ.map.comp φ.map, by intro; simp⟩

/-- Composition of pre-log maps composes their underlying monoid maps. -/
@[simp] lemma comp_map (ψ : Hom Q R g) (φ : Hom P Q f) :
    (ψ.comp φ).map = ψ.map.comp φ.map := rfl

/-- View a pre-log map over an equal ring homomorphism. -/
def ofEq (φ : Hom P Q f) {f' : A →+* B} (h : f = f') : Hom P Q f' :=
  ⟨φ.map, h ▸ φ.comm⟩

/-- Transport along equality of ring maps leaves the monoid map unchanged. -/
@[simp] lemma ofEq_map (φ : Hom P Q f) {f' : A →+* B} (h : f = f') :
    (φ.ofEq h).map = φ.map := rfl

/-- Constructor of a pre-log hom from an underlying function into a submonoid prelog. -/
def ofInj (i : P.M → Q.M) (comm : ∀ m, Q.α (i m) = f (P.α m))
    (inj : Function.Injective Q.α) : Hom P Q f where
  map := {
    toFun := i
    map_one' := inj (by simp [comm])
    map_mul' := fun x y => inj (by simp [comm]) }
  comm := comm

/-- The map built by `ofInj` acts by the given function. -/
@[simp] lemma ofInj_map_apply (i : P.M → Q.M) (comm inj) (x : P.M) :
    (ofInj (f := f) i comm inj).map x = i x := rfl

end Hom

namespace IsLog

variable {P : Prelog A} (h : P.IsLog)

include h in
/-- A log structure map is injective on elements that map to units. -/
lemma inj {x y : P.M} (hx : IsUnit (P.α x)) (e : P.α x = P.α y) : x = y :=
  (h hx.unit).unique hx.unit_spec.symm (e.symm.trans hx.unit_spec.symm)

/-- Unique lift of units. -/
def unit : Aˣ →* P.M where
  toFun u := (h u).exists.choose
  map_one' := (h 1).unique (h 1).exists.choose_spec (map_one _)
  map_mul' u v := (h (u * v)).unique (h (u * v)).exists.choose_spec (by
    rw [map_mul, (h u).exists.choose_spec, (h v).exists.choose_spec]; rfl)

/-- A lifted unit maps to the original unit in the ring. -/
@[simp] lemma α_unit (u : Aˣ) : P.α (h.unit u) = u := (h u).exists.choose_spec

/-- An element mapping to a unit is the unique lift of that unit. -/
lemma eq_unit {x : P.M} {u : Aˣ} (e : P.α x = u) : x = h.unit u :=
  (h u).unique e (h.α_unit u)

/-- Lifting the unit represented by `P.α x` recovers `x`. -/
@[simp] lemma unit_of (x : P.M) (hx : IsUnit (P.α x)) : h.unit hx.unit = x :=
  (h.eq_unit hx.unit_spec.symm).symm

end IsLog

/-- A map of log structures takes lifts of units to lifts of their ring images. -/
lemma Hom.map_unit {P : Prelog A} {Q : Prelog B} {f : A →+* B}
    (φ : Hom P Q f) (hp : P.IsLog) (hq : Q.IsLog) (u : Aˣ) :
    φ.map (hp.unit u) = hq.unit (Units.map f u) :=
  hq.eq_unit (by simp)

variable (A) in
/-- Initial pre-log structure. -/
abbrev triv : Prelog A where
  M := Unit
  α := 1

/-- The canonical map from the initial pre-log structure over `f`. -/
def trivHom (Q : Prelog B) (f : A →+* B) : Hom (triv A) Q f :=
  ⟨1, fun _ => by simp [triv]⟩

/-- Every map from the initial pre-log structure sends its sole element to `1`. -/
lemma from_triv {Q : Prelog B} {f : A →+* B} (φ : Hom (triv A) Q f)
    (x : (triv A).M) : φ.map x = 1 := map_one _

/-- The initial pre-log structure admits a unique map over a fixed ring homomorphism. -/
instance {Q : Prelog B} {f : A →+* B} : Subsingleton (Hom (triv A) Q f) :=
  ⟨fun _ _ => Hom.ext (MonoidHom.ext fun _ => by rw [from_triv, from_triv])⟩

variable (A) in
/-- Units log structure. -/
abbrev units : Prelog A where
  M := Aˣ
  α := Units.coeHom A

/-- The structure map of `units A` is coercion into `A`. -/
@[simp] lemma units_α (u : Aˣ) : (units A).α u = u := rfl

variable (A) in
/-- The pre-log structure given by the units is a log structure. -/
lemma units_isLog : (units A).IsLog :=
  fun u => ⟨u, rfl, fun _ h => Units.ext h⟩

/-- The canonical map from the units to a log structure over `f`. -/
def unitsHom {Q : Prelog B} (h : Q.IsLog) (f : A →+* B) : Hom (units A) Q f :=
  ⟨h.unit.comp (Units.map f), fun _ => h.α_unit _⟩

/-- A submonoid of a ring gives a pre-log structure by inclusion. -/
abbrev submonoid (S : Submonoid A) : Prelog A where
  M := S
  α := S.subtype

/-- The structure map for a submonoid pre-log structure is its inclusion. -/
@[simp] lemma submonoid_α {S : Submonoid A} (x : S) : (submonoid S).α x = x := rfl

/-- A submonoid containing all units gives a log structure. -/
lemma submonoid_isLog {S : Submonoid A} (h : ∀ u : Aˣ, (u : A) ∈ S) :
    (submonoid S).IsLog :=
  fun u => ⟨⟨u, h u⟩, rfl, fun _ h' => Subtype.ext h'⟩

/-- Change rings (without logifying). -/
abbrev push (P : Prelog A) (f : A →+* B) : Prelog B where
  M := P.M
  α := (f : A →* B).comp P.α

/-- The canonical pre-log map over a change of rings. -/
def pushHom (P : Prelog A) (f : A →+* B) : Hom P (P.push f) f :=
  ⟨MonoidHom.id _, fun _ => rfl⟩

/-- The canonical change-of-rings map is the identity on monoids. -/
@[simp] lemma pushHom_map (P : Prelog A) (f : A →+* B) :
    (pushHom P f).map = MonoidHom.id _ := rfl

/-- Factor a pre-log map over `f` through the change of rings along `f`. -/
def Hom.push {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    Hom (P.push f) Q (RingHom.id B) :=
  ⟨φ.map, φ.comm⟩

/-- Factoring through a change of rings leaves the monoid map unchanged. -/
@[simp] lemma Hom.push_map {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    φ.push.map = φ.map := rfl

end Prelog

/-- A pre-log ring. -/
structure PLRing where
  /-- The underlying ring. -/
  A : Type u
  [ring : CommRing A]
  /-- The given pre-log structure on the ring. -/
  log : Prelog.{u,v} A

attribute [instance] PLRing.ring

/-- The monoid of a bundled pre-log ring. -/
abbrev PLRing.M (P : PLRing) := P.log.M

/-- The structure map of a bundled pre-log ring. -/
abbrev PLRing.α (P : PLRing) := P.log.α

/-- Bundle a ring together with its pre-log structure. -/
abbrev Prelog.bundle {A : Type*} [CommRing A] (P : Prelog A) : PLRing where
  A := A
  log := P

/-- A pre-log ring map bundles a ring map with a compatible pre-log map. -/
structure PLRing.Hom (P Q : PLRing) where
  /-- The underlying ring homomorphism. -/
  ring : P.A →+* Q.A
  /-- The map of pre-log structures over the ring homomorphism. -/
  log : Prelog.Hom P.log Q.log ring

namespace PLRing.Hom

variable {P : PLRing} {Q : PLRing} {R : PLRing}

/-- The underlying monoid map of a pre-log ring map. -/
abbrev map (φ : P.Hom Q) : P.M →* Q.M := φ.log.map

/-- The ring and monoid maps commute with the structure maps. -/
lemma comm (φ : P.Hom Q) (x : P.M) : Q.α (φ.map x) = φ.ring (P.α x) := φ.log.comm x

/-- The ring and monoid maps determine a pre-log ring map. -/
@[ext]
lemma ext {φ ψ : P.Hom Q} (h : φ.ring = ψ.ring) (h' : φ.map = ψ.map) : φ = ψ := by
  cases φ; cases ψ; cases h; cases Prelog.Hom.ext h'; rfl

/-- The identity pre-log ring map. -/
def id (P : PLRing) : P.Hom P :=
  ⟨RingHom.id _, Prelog.Hom.id _⟩

/-- Compose the ring and pre-log components of two pre-log ring maps. -/
def comp (ψ : Q.Hom R) (φ : P.Hom Q) : P.Hom R :=
  ⟨ψ.ring.comp φ.ring, ψ.log.comp φ.log⟩

/-- The ring component of the identity is the identity ring map. -/
@[simp] lemma id_ring (P : PLRing) : (id P).ring = RingHom.id _ := rfl

/-- The monoid component of the identity is the identity monoid map. -/
@[simp] lemma id_map (P : PLRing) : (id P).map = MonoidHom.id _ := rfl

/-- The ring component of a composite is the composite of the ring maps. -/
@[simp] lemma comp_ring (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ).ring = ψ.ring.comp φ.ring := rfl

/-- The monoid component of a composite is the composite of the monoid maps. -/
@[simp] lemma comp_map (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ).map = ψ.map.comp φ.map := rfl

/-- Precomposing a pre-log ring map with the identity leaves it unchanged. -/
@[simp] lemma comp_id (φ : P.Hom Q) : φ.comp (id P) = φ := rfl

/-- Postcomposing a pre-log ring map with the identity leaves it unchanged. -/
@[simp] lemma id_comp (φ : P.Hom Q) : (id Q).comp φ = φ := rfl

/-- Composition of pre-log ring maps is associative. -/
lemma comp_assoc {S : PLRing} (τ : R.Hom S) (ψ : Q.Hom R) (φ : P.Hom Q) :
    (τ.comp ψ).comp φ = τ.comp (ψ.comp φ) := rfl

end PLRing.Hom

/-- Bundle a pre-log map together with its base ring map. -/
abbrev Prelog.Hom.bundle {A B : Type*} [CommRing A] [CommRing B]
    {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    PLRing.Hom P.bundle Q.bundle := ⟨f, φ⟩

end AbcDConjecture.Transcendence
