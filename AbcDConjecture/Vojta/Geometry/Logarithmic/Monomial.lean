/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Frob.Free
public import AbcDConjecture.Transcendence.Geo.Ideal.AffineSpace
public import AbcDConjecture.Transcendence.Geo.Log.Divisors
public import AbcDConjecture.Transcendence.Geo.Log.LogSch
public import AbcDConjecture.Transcendence.Geo.Log.Prelog
public import AbcDConjecture.Transcendence.Geo.Log.PrelogSh
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.Geo.Smooth.SNCDefs
public import AbcDConjecture.Vojta.Geometry.Logarithmic.AffineChart
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Coordinates
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Neighborhoods
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Log.Assoc
import AbcDConjecture.Transcendence.Geo.Log.DivisorProof
import AbcDConjecture.Transcendence.Geo.Log.DivisorSpec
import AbcDConjecture.Transcendence.Geo.Log.SNCDivisors
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Monomials in a logarithmic chart

For a normal crossings pair over a field, the chart coordinates freely generate the
stalk of the divisorial log structure after logification. Thus a germ invertible off
the boundary is associated to a monomial in the chart coordinates.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter Topology
open AbcDConjecture.Transcendence Prelog LogSch
open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪 Raw RegAt exists_regAt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (rawMap rawMap_apply regAt_rawMap_iff)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData (stalk)
open AbcDConjecture.AlgebraicGeometry.AffineSpace (coordIdeal raw stalk_comap_coordIdeal)

namespace AbcDConjecture.Vojta.Geometry

variable {ι : Type}

section

variable {A B : Type} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}

/-- The ring elements are images of free generators of the prelog structure. -/
def FreeGenerators (P : Prelog A) (z : ι → A) : Prop :=
  ∃ m : ι → P.M, P.IsFreeChart m ∧ ∀ i, P.α (m i) = z i

variable {f : A →+* B} {z : ι → A}

lemma FreeGenerators.map (h : FreeGenerators P z)
    {φ : P.Hom Q f} (hs : φ.IsStrict) : FreeGenerators Q (f ∘ z) := by
  obtain ⟨m, hm, e⟩ := h
  exact ⟨_, hm.map hs, fun i => (φ.comm (m i)).trans (congrArg f (e i))⟩

lemma FreeGenerators.of_bijective (φ : P.Hom Q f) (hf : Function.Bijective f)
    (hb : Function.Bijective φ.map) (h : FreeGenerators Q (f ∘ z)) :
    FreeGenerators P z := by
  let e := RingEquiv.ofBijective f hf
  let m := MulEquiv.ofBijective φ.map hb
  let ψ : Q.Hom P (↑e.symm : B →+* A) :=
    ⟨m.symm, fun n => e.injective (by
      change f (P.α (m.symm n)) = e (e.symm (Q.α n))
      rw [← φ.comm, e.apply_symm_apply]
      exact congrArg Q.α (m.apply_symm_apply n))⟩
  exact (show (e.symm : B →+* A) ∘ f ∘ z = z from
    funext fun i => e.symm_apply_apply _) ▸ h.map (φ := ψ) (.of_bijective m.symm.bijective)

lemma FreeGenerators.monomial [Fintype ι] (h : FreeGenerators P z) (hP : P.IsLog)
    (m : P.M) : ∃ n : ι → ℕ, Associated (P.α m) (∏ i, z i ^ n i) := by
  obtain ⟨w, hw, e⟩ := h
  obtain ⟨k, u, rfl⟩ := hw.surj hP m
  refine ⟨k.toAdd, Associated.symm ⟨u, ?_⟩⟩
  simp only [map_mul, IsLog.α_unit, FreeM.lift_fintype, map_prod, map_pow, e]

end

variable {X Y : Scheme.{0}} {D : Set X}

/-- Zariski divisorial log structure of the boundary. -/
abbrev boundaryLog (D : Set X) : PrelogSh.{0, 0, 0} (𝒪 X) :=
  (divisorial X Dᶜ).log

/-- Stalk of the divisorial log structure. -/
abbrev boundaryStalk (D : Set X) (x : X) : Prelog.{0, 0} (X.presheaf.stalk x) :=
  (boundaryLog D).stalk x

/-- Pullback of the divisorial log structure on stalks. -/
abbrev boundaryStalkMap (p : Y ⟶ X) (D : Set X) (y : Y) :
    (boundaryStalk D (p y)).Hom (boundaryStalk (p ⁻¹' D) y) (p.stalkMap y).hom :=
  (divisorialMap p (U := (p ⁻¹' D)ᶜ) (V := Dᶜ) (fun _ h => h)).log.stalk y

lemma map_mem_divisorialSub_iff (p : Y ⟶ X) [IsOpenImmersion p] (D : Set X) (y : Y)
    (a : X.presheaf.stalk (p y)) :
    (p.stalkMap y).hom a ∈ divisorialSub Y (p ⁻¹' D)ᶜ y ↔
      a ∈ divisorialSub X Dᶜ (p y) := by
  obtain ⟨s, hs, rfl⟩ := exists_regAt X a
  rw [← rawMap_apply, mem_divisorialSub Y _ ((regAt_rawMap_iff p y s).mpr hs),
    mem_divisorialSub X _ hs,
    ← p.isOpenMap.map_nhds_eq p.continuous.continuousAt, eventually_map]
  simp only [rawMap_apply, isUnit_map_iff, Set.mem_compl_iff, Set.mem_preimage]

lemma bijective_boundaryStalkMap (p : Y ⟶ X) [IsOpenImmersion p] (D : Set X) (y : Y) :
    Function.Bijective (boundaryStalkMap p D y).map := by
  have hp : Function.Bijective (p.stalkMap y).hom :=
    (ConcreteCategory.isIso_iff_bijective (p.stalkMap y)).mp inferInstance
  constructor
  · rintro ⟨a, _⟩ ⟨b, _⟩ h
    exact Subtype.ext (hp.injective
      (show (p.stalkMap y).hom a = (p.stalkMap y).hom b from
        congrArg (boundaryStalk _ _).α h))
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := hp.surjective b
    exact ⟨⟨a, (map_mem_divisorialSub_iff p D y a).mp hb⟩, rfl⟩

variable {k : Type} [Field k] {π : X ⟶ Spec (.of k)} {x : X} {z : ι → X.presheaf.stalk x}

lemma boundaryLog_eq_ofDivisors {I : ι → X.IdealSheafData}
    (hs : AbcDConjecture.AlgebraicGeometry.Scheme.Hom.SNC π I)
    (hD : ∀ y, y ∈ D ↔ ∃ i, y ∈ (I i).support) :
    boundaryLog D = (ofDivisors I).log := by
  have e : Dᶜ = {y : X | ∀ i, y ∉ (I i).support} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hD, not_exists]
  rw [boundaryLog, e]
  exact DivisorFacts.assemblyStep.equal hs

lemma freeGenerators_labels {I : ι → X.IdealSheafData}
    (hs : AbcDConjecture.AlgebraicGeometry.Scheme.Hom.SNC π I)
    (hD : ∀ y, y ∈ D ↔ ∃ i, y ∈ (I i).support)
    (he : ∀ i, stalk (I i) x = Ideal.span {z i}) :
    FreeGenerators (boundaryStalk D x) z := by
  rw [boundaryStalk, boundaryLog_eq_ofDivisors hs hD]
  let m : ι → (ofDivisors I).M x := fun i => ⟨z i,
    mem_divisorsSub_of_fg I (mem_monomials I i) (hs.fg i) (he i)⟩
  exact ⟨m, free_all (hs.sncAt x) m he, fun _ => rfl⟩

lemma CrossingChart.freeGenerators {a : X ⟶ 𝔸(ι; Spec (.of k))}
    (h : CrossingChart π D a Set.univ) (x : X) :
    FreeGenerators (boundaryStalk D x) (fun i => rawMap a (raw _ i) x) := by
  let e := (Equiv.Set.univ ι).symm
  apply freeGenerators_labels (h.labels.restrict e.injective)
  · exact fun y => (h.supports y).trans e.symm.exists_congr_left
  · exact fun i => stalk_comap_coordIdeal _ i _ _

namespace IsLogChart

variable [Fintype ι]

lemma freeGenerators (h : IsLogChart π D x z) (hD : NC π D) :
    FreeGenerators (boundaryStalk D x) z := by
  obtain ⟨U, hx, a, ha, e⟩ := h.exists_crossingChart hD.isClosed hD.isCartier
  let y : U.toScheme := ⟨x, hx⟩
  have hp : Function.Bijective (U.ι.stalkMap y).hom :=
    (ConcreteCategory.isIso_iff_bijective (U.ι.stalkMap y)).mp inferInstance
  apply FreeGenerators.of_bijective (boundaryStalkMap U.ι D y) hp
    (bijective_boundaryStalkMap U.ι D y)
  convert ha.freeGenerators y using 1
  exact funext fun i => (e i).symm

/-- At any point of a normal crossings pair, a germ invertible off the boundary is a unit
multiple of a monomial in the given logarithmic coordinates. -/
lemma monomial (h : IsLogChart π D x z) (hD : NC π D)
    {s : Raw X} (hs : RegAt X x s)
    (hu : ∀ᶠ y in 𝓝 x, y ∉ D → IsUnit (s y)) :
    ∃ n : ι → ℕ, Associated (s x) (∏ i, z i ^ n i) :=
  (h.freeGenerators hD).monomial ((divisorial X Dᶜ).isLog x)
    ⟨s x, (mem_divisorialSub X Dᶜ hs).mpr hu⟩

end IsLogChart

end AbcDConjecture.Vojta.Geometry
