/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Transcendence.RingSh.SchemeModules
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme

/-!
# Realization of framed line bundles as module sheaves

Each framed line determines a module sheaf with a basis at each stalk. Realization identifies raw
regular sections with sheaf sections and preserves tensor products and pullbacks.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw modFunctor modStalk unitOpen)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)
open scoped RingSh.Realization

namespace AbcDConjecture.Vojta.Geometry

variable {X : Scheme.{0}}

namespace Bridge

/-- The sheaf of modules of a framed line. -/
abbrev sheaf (L : Line X) : X.Modules := (modFunctor X).obj L.toMod

/-- Frames identify the stalks of the realized line with the local rings. -/
def trivialization (L : Line X) : Vojta.StalkCoordinates (sheaf L) := modStalk X L.toMod

/-- Coordinates of the germ of a regular section at a point. -/
def eval (L : Line X) {U : X.Opens} (s : Γ(sheaf L, U)) (x : X) (hx : x ∈ U) :
    X.presheaf.stalk x :=
  trivialization L x ((sheaf L).presheaf.germ U x hx s)

/-- In the chosen coordinates the stalk maps are multiplication by the given units. -/
def MulBy {L K : Line X} (e : sheaf L ≅ sheaf K) (u : (Raw X)ˣ) : Prop :=
  ∀ (x : X) (a : (sheaf L).presheaf.stalk x),
    trivialization K x ((TopCat.Presheaf.stalkFunctor _ x).map e.hom.mapPresheaf a) =
      u.val x * trivialization L x a

/-- A raw stalk assignment is regular on an open iff it is the coordinate expression of an
actual sheaf section there. No compactness or integrality hypothesis is required. -/
theorem sections_iff (L : Line X) (U : X.Opens) (s : Raw X) :
    L.RegOn U s ↔ ∃ t : Γ(sheaf L, U), ∀ x hx, eval L t x hx = s x := by
  let sec := AlgebraicGeometry.Scheme.modSec X L.toMod U
  have h (t : Γ(sheaf L, U)) x hx : eval L t x hx = sec t x ⟨hx⟩ :=
    AlgebraicGeometry.Scheme.modStalk_germ X L.toMod U x hx t
  constructor
  · intro hs
    let z : L.toMod.Sec U := Sheets.mkSec _ _ (Sheets.regOn_iff_good.mp hs)
    refine ⟨sec.symm z, fun x hx => ?_⟩
    rw [h, AddEquiv.apply_symm_apply]
    rfl
  · rintro ⟨t, ht⟩
    let z := sec t
    apply Sheets.regOn_iff_good.mpr
    have e : z.app = fun x _ => s x := by
      funext x hx
      exact (h t x hx.down).symm.trans (ht _ _)
    exact e ▸ z.good

end Bridge

open Bridge

/-- Exact comparison between the framed representation and invertible sheaves of modules. -/
structure LineMeaning : Prop where
  /-- Realization is exhaustive up to isomorphism. -/
  cover {X : Scheme.{0}} (N : X.Modules) : (∃ L : Line X, Nonempty (sheaf L ≅ N)) ↔ Vojta.IsLine N
  /-- Realization reflects and preserves isomorphisms. -/
  iso {X : Scheme.{0}} (L K : Line X) : L.Isomorphic K ↔ Nonempty (sheaf L ≅ sheaf K)
  /-- The sections over an open are precisely the raw sections regular on that open. -/
  section_iff {X : Scheme.{0}} (L : Line X) (U : X.Opens) (s : Raw X) :
    L.RegOn U s ↔ ∃ t : Γ(sheaf L, U), ∀ x hx, eval L t x hx = s x
  /-- The neutral framed line realizes to the structure sheaf. -/
  one (X : Scheme.{0}) : Nonempty (sheaf (1 : Line X) ≅ SheafOfModules.unit X.ringCatSheaf)
  /-- Multiplication realizes to the sheafified tensor product. -/
  tensor {X : Scheme.{0}} (L K : Line X) :
    Nonempty (sheaf (L * K) ≅ Vojta.tensor (sheaf L) (sheaf K))
  /-- A regular section is a unit in the chosen frame exactly on its unit open. -/
  unitOpen {X : Scheme.{0}} (L : Line X) (s : Raw X) (hs : L.Reg s) (x : X) :
    x ∈ unitOpen X s ↔ IsUnit (s x)
  /-- Stalkwise regularity is witnessed by a regular section on a neighborhood. -/
  at_iff {X : Scheme.{0}} (L : Line X) (s : Raw X) (x : X) :
    L.RegAt x s ↔ ∃ U : X.Opens, x ∈ U ∧ L.RegOn U s
  /-- A unit section of the quotient line gives an isomorphism. -/
  from_unit {X : Scheme.{0}} (L K : Line X) (u : (Raw X)ˣ) (hu : (K / L).Reg u.val) :
    ∃ e : sheaf L ≅ sheaf K, MulBy e u
  /-- Every isomorphism is given by a unit section of the quotient line. -/
  to_unit {X : Scheme.{0}} (L K : Line X) (e : sheaf L ≅ sheaf K) :
    ∃ u : (Raw X)ˣ, (K / L).Reg u.val ∧ MulBy e u
  /-- The realization of pullback is the sheaf pullback, compatibly with germs. -/
  pullback {X Y : Scheme.{0}} (f : X ⟶ Y) (L : Line Y) :
    ∃ e : (Scheme.Modules.pullback f).obj (sheaf L) ≅ sheaf (lineMap f L),
      ∀ (U : Y.Opens) (s : Γ(sheaf L, U)) (x : X) (hx : f x ∈ U),
        eval (lineMap f L) (U := f ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom).app U s) x hx =
            f.stalkMap x (eval L s (f x) hx)

end AbcDConjecture.Vojta.Geometry
