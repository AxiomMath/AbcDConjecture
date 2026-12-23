/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Comparison.RawSections

/-! # Presentations of module sheaves by framed lines

A framed presentation identifies stalk and section coordinates with the raw functions of the framed
line. The section map and the comparison of global sections use the same coordinates.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw modUnitIso)

namespace AbcDConjecture.Vojta.Comparison

open Geometry.Bridge (sheaf trivialization eval)

variable {X : Scheme.{0}} {L : Line X} {M N : X.Modules}

/-- `L` presents `M` when its realized module sheaf is isomorphic to `M`. -/
@[expose] public def Represents (L : Line X) (M : X.Modules) : Prop := Nonempty (M ≅ sheaf L)

/-- A framed line represents its realized sheaf. -/
public lemma represents_sheaf (L : Line X) : Represents L (sheaf L) := ⟨Iso.refl _⟩

/-- The neutral framed line represents the structure sheaf. -/
public lemma represents_unit (X : Scheme.{0}) : Represents (1 : Line X) (.unit X.ringCatSheaf) :=
  ⟨(modUnitIso X).symm⟩

/-- A presentation may be transported along a sheaf isomorphism. -/
public lemma Represents.trans (h : Represents L M) (e : M ≅ N) : Represents L N := by
  obtain ⟨i⟩ := h
  exact ⟨e.symm ≪≫ i⟩

/-- Coordinates on stalks induced by a presentation. -/
@[expose] public noncomputable def coord (e : M ≅ sheaf L) : StalkCoordinates M :=
  fun x => (stalkEquiv e x).trans (trivialization L x)

/-- A section written in the frame of `L`, extended by zero outside its open. -/
@[expose] public noncomputable def raw (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) : Raw X :=
  fun x => open scoped Classical in if hx : x ∈ U then coord e x (M.presheaf.germ U x hx s) else 0

/-- On its domain a raw section is its germ in the given coordinates. -/
public theorem raw_coord (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    coord e x (M.presheaf.germ U x hx s) = raw e s x := by
  simp [raw, hx]

/-- In a presentation, the coordinate of a germ is the evaluation in the framed realization. -/
public theorem coord_eq (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    coord e x (M.presheaf.germ U x hx s) = eval L (e.hom.app U s) x hx := by
  exact congrArg (trivialization L x) (stalkEquiv_germ e x hx s)

/-- A regular section and its transported section in the realized sheaf have the same values. -/
public theorem raw_eval (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    raw e s x = eval L (e.hom.app U s) x hx := (raw_coord ..).symm.trans (coord_eq ..)

/-- Raw coordinates of a section are regular on its domain. -/
public theorem raw_regOn (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) : L.RegOn U (raw e s) :=
  (Geometry.Bridge.sections_iff ..).mpr ⟨_, fun x hx => (raw_eval e s x hx).symm⟩

/-- Every raw function regular on an open has a lift to a section on that open in `M`. -/
public theorem lift_section (e : M ≅ sheaf L) {U : X.Opens} {r : Raw X} (hr : L.RegOn U r) :
    ∃ s : Γ(M, U), ∀ x ∈ U, raw e s x = r x := by
  obtain ⟨t, h⟩ := (Geometry.Bridge.sections_iff ..).mp hr
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2 t
  exact ⟨s, fun x hx => (raw_eval ..).trans (h x hx)⟩

/-- Every global regular raw function lifts to a global section with exactly those coordinates. -/
public theorem lift_global (e : M ≅ sheaf L) {r : Raw X} (hr : L.Reg r) :
    ∃ s : Γ(M, ⊤), raw e s = r := by
  obtain ⟨s, h⟩ := lift_section (U := ⊤) e (hr.regOn _)
  exact ⟨s, funext fun x => h x trivial⟩

/-- The coordinates of any global section are a global regular section of the framed line. -/
public theorem raw_reg (e : M ≅ sheaf L) (s : Γ(M, ⊤)) : L.Reg (raw e s) :=
  fun _ => raw_regOn e s trivial

/-- For global sections `raw` is the linear all-points map induced by the same coordinates. -/
public theorem raw_eq_sectionToRaw {k : Type} [Field k] (π : X ⟶ Spec (.of k))
    (e : M ≅ sheaf L) (s : Γ(M, ⊤)) : raw e s = sectionToRaw π (coord e) s :=
  funext fun x => (raw_coord e s x trivial).symm

/-- A global section is zero precisely when its raw function is zero. -/
public theorem raw_ne_zero (e : M ≅ sheaf L) (s : Γ(M, ⊤)) : raw e s ≠ 0 ↔ s ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    refine TopCat.Presheaf.section_ext ⟨M.presheaf, Scheme.Modules.isSheaf _⟩ _ s 0 fun x hx => ?_
    apply (coord e x).injective
    have hh := (raw_coord e s x hx).trans (congrFun h x)
    change coord e x (M.presheaf.germ ⊤ x hx s) = (0 : X.presheaf.stalk x) at hh
    simpa only [map_zero] using hh
  · rintro rfl
    ext x
    rw [← raw_coord e (U := ⊤) 0 x trivial]
    simp

/-- The germ of a section is a generator exactly when its raw coordinate is a unit. -/
public theorem raw_generates (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    Generates M s x hx ↔ IsUnit (raw e s x) := by
  rw [← raw_coord e s x hx]
  change Submodule.span (X.presheaf.stalk x) {M.presheaf.germ U x hx s} = ⊤ ↔ _
  rw [← Submodule.map_eq_top_iff (e := coord e x), Submodule.map_span, Set.image_singleton]
  exact Ideal.span_singleton_eq_top

end AbcDConjecture.Vojta.Comparison
