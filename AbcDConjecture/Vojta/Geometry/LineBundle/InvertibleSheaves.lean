/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Tensor
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.ModSh.TensorOperations
public import AbcDConjecture.Transcendence.RingSh.SchemeModules
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Scheme
import AbcDConjecture.Transcendence.Geo.ModSh.Defs
import AbcDConjecture.Transcendence.Geo.ModSh.Determinant
import AbcDConjecture.Transcendence.Geo.ModSh.Sections
import AbcDConjecture.Transcendence.Geo.ModSh.TopMap
import AbcDConjecture.Transcendence.Geo.Proj.LineBC
import AbcDConjecture.Transcendence.Geo.Proj.LinePull
import AbcDConjecture.Transcendence.Geo.Proj.Twist
import AbcDConjecture.Transcendence.Geo.Proj.TwistQC
import AbcDConjecture.Transcendence.Geo.QC.Defs
import AbcDConjecture.Transcendence.Geo.QC.Free
import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
import AbcDConjecture.Transcendence.Geo.Topos.Basic
import AbcDConjecture.Transcendence.Geo.TopSite.Basic
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import AbcDConjecture.Transcendence.ModSh.Comparison
import AbcDConjecture.Transcendence.QC.Comparison
import AbcDConjecture.Transcendence.RingSh.Restriction
import AbcDConjecture.Transcendence.RingSh.SchemeImage
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Iso
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Sheaves.Stalks

/-!
# Realization of framed lines as invertible sheaves

The maps `Bridge.sheaf` and `Bridge.trivialization` compare a framed line with a sheaf of modules
and identify coordinates of sections with coordinates of their germs.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme
  (Line Raw modEquivalence modFunctor modSec modStalk_germ modUnitIso ringRealization 𝒪)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap map𝒪)
open scoped RingSh.Realization

namespace AbcDConjecture.Vojta.Geometry.Line

open Bridge Topology

variable {X Y : Scheme.{0}}

/-- Realization preserves and reflects isomorphism of framed lines. -/
lemma isomorphic_iff {L M : Line X} : L.Isomorphic M ↔ Nonempty (sheaf L ≅ sheaf M) := by
  rw [LineBundle.isomorphic_iff_equiv]
  constructor
  · rintro ⟨e⟩
    exact ⟨(modFunctor X).mapIso e.toIso⟩
  · rintro ⟨e⟩
    let i : L.toMod ≅ M.toMod := (modEquivalence X).fullyFaithfulFunctor.preimageIso e
    exact ⟨ModSh.Equiv.ofBijective i.hom ((ModSh.isIso_iff_bijective _).mp i.isIso_hom)⟩

private lemma freeOn_iff {M : ModSh.{0, 0, 0} (𝒪 X)} {F : X.Modules}
    (i : (modFunctor X).obj M ≅ F) (U : X.Opens) :
    M.FreeOn U Unit ↔ Nonempty (SheafOfModules.over F U ≅ .unit _) := by
  rw [QC.Bridge.freeOn_iso_iff]
  obtain ⟨e⟩ := (QC.Bridge.freeOn_iso_iff U Unit).mp ((𝒪 X).freeOn_self U)
  let E := (ringRealization X).overEquivalence U
  let s := E.functor.mapIso e ≪≫ (ringRealization X).overUnitIso U
  let t := QC.Bridge.onIso (ringRealization X) i U
  constructor
  · rintro ⟨f⟩
    exact ⟨t.symm ≪≫ E.functor.mapIso f.symm ≪≫ s⟩
  · rintro ⟨f⟩
    exact ⟨E.fullyFaithfulFunctor.preimageIso (s ≪≫ f.symm ≪≫ t.symm)⟩

/-- The realizations of framed lines are exactly the invertible sheaves, up to isomorphism. -/
theorem exists_iff (F : X.Modules) :
    (∃ L : Line X, Nonempty (sheaf L ≅ F)) ↔ Vojta.IsLine F := by
  constructor
  · rintro ⟨L, ⟨i⟩⟩ x
    obtain ⟨V, hx, h⟩ := L.freeAt x
    obtain ⟨U, hle, ho, hx⟩ := mem_nhds_iff.mp hx
    exact ⟨⟨U, ho⟩, hx, (freeOn_iff i _).mp (h.mono hle)⟩
  · intro h
    let M := (modEquivalence X).inverse.obj F
    let i : (modFunctor X).obj M ≅ F := (modEquivalence X).counitIso.app F
    have hM (x : X) : M.FreeAt x Unit := by
      obtain ⟨U, hx, e⟩ := h x
      exact ⟨U, U.isOpen.mem_nhds hx, (freeOn_iff i U).mpr e⟩
    obtain ⟨L, ⟨e⟩⟩ := ModSh.exists_lineBundle_iff.mpr hM
    exact ⟨L, ⟨(modFunctor X).mapIso e.toIso ≪≫ i⟩⟩

private lemma eval_eq_coord (L : Line X) {U : X.Opens} (s : Γ(sheaf L, U))
    (x : X) (hx : x ∈ U) : eval L s x hx = modSec X L.toMod U s x ⟨hx⟩ :=
  modStalk_germ X L.toMod U x hx s

/-- Pullback commutes with realization, and the pullback on section germs is the stalk ring map. -/
theorem realize_pull_eval (L : Line Y) (f : X ⟶ Y) :
    ∃ e : (Scheme.Modules.pullback f).obj (sheaf L) ≅ sheaf (lineMap f L),
      ∀ (U : Y.Opens) (s : Γ(sheaf L, U)) (x : X) (hx : f x ∈ U),
        eval (lineMap f L) (U := f ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom).app U s) x hx =
            f.stalkMap x (eval L s (f x) hx) := by
  let g : ModSh.Map (map𝒪 f) L.toMod (lineMap f L).toMod := (map𝒪 f).mapLine L
  have hg : IsIso g.schemePullArrow := g.isIso_schemePullArrow.mpr ((map𝒪 f).isBC_mapLine L)
  refine ⟨asIso g.schemePullArrow, fun U s x hx => ?_⟩
  change eval (lineMap f L) (U := f ⁻¹ᵁ U)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ g.schemePullArrow).app U s)
    x hx = _
  rw [g.homEquiv_schemePullArrow]
  calc
    eval (lineMap f L) (g.schemePushArrow.app U s) x hx =
        modSec X (lineMap f L).toMod (f ⁻¹ᵁ U) (g.schemePushArrow.app U s) x ⟨hx⟩ :=
      eval_eq_coord _ _ _ _
    _ = g.app U (modSec Y L.toMod U s) x ⟨hx⟩ :=
      congrArg (fun t => t x ⟨hx⟩) (g.schemePushArrow_sec U s)
    _ = f.stalkMap x (modSec Y L.toMod U s (f x) ⟨hx⟩) :=
      (g.app_apply (modSec Y L.toMod U s) x ⟨hx⟩).trans
        ((map𝒪 f).mapLine_stalk_apply L x _)
    _ = f.stalkMap x (eval L s (f x) hx) :=
      congrArg (f.stalkMap x) (eval_eq_coord L s (f x) hx).symm

/-- The realization of a pulled-back line is isomorphic to the pullback of its realization. -/
theorem realize_pull (L : Line Y) (f : X ⟶ Y) :
    Nonempty ((Scheme.Modules.pullback f).obj (sheaf L) ≅ sheaf (lineMap f L)) := by
  obtain ⟨e, _⟩ := realize_pull_eval L f
  exact ⟨e⟩

/-- Multiplication of framed lines realizes to the concrete module tensor product. -/
theorem realize_mul (L M : Line X) :
    Nonempty (sheaf (L * M) ≅ (modFunctor X).obj (L.toMod.tensor M.toMod)) :=
  ⟨(modFunctor X).mapIso (M.toMod.tensorTwist L).toIso.symm⟩

/-- Multiplication of framed lines realizes to the sheafified tensor product of module sheaves. -/
theorem realize_tensor (L M : Line X) :
    Nonempty (sheaf (L * M) ≅ Vojta.tensor (sheaf L) (sheaf M)) := by
  obtain ⟨e⟩ := realize_mul L M
  exact ⟨e ≪≫ ((ringRealization X).tensorComparison L.toMod M.toMod
    (RingSh.Realization.modSheafifyAdj (X := TopSite X) X.sheaf)).symm⟩

variable (L : Line X)

/-- Global sections of the realization are the regular raw sections of the framed line. -/
def sections : Γ(sheaf L, ⊤) ≃ {s : Raw X // L.Reg s} :=
  (modSec X L.toMod ⊤).toEquiv.trans
    { toFun := fun t => ⟨fun x => t x ⟨trivial⟩, fun x => by
        have h : L.toMod.sheets.RegOn (⊤ : X.Opens) (fun x => t x ⟨trivial⟩) :=
          Sheets.regOn_iff_good.mpr t.good
        exact h (x := x) trivial⟩
      invFun := fun s => L.toMod.sheets.mkSec (fun x _ => s.val x)
        (Sheets.regOn_iff_good.mp (fun x _ => s.property x))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Evaluating a raw section reads the coordinates of the germ of the realized section. -/
theorem sections_apply (s : Γ(sheaf L, ⊤)) (x : X) :
    (sections L s).val x = trivialization L x ((sheaf L).presheaf.germ ⊤ x trivial s) :=
  (modStalk_germ X L.toMod ⊤ x trivial s).symm

end AbcDConjecture.Vojta.Geometry.Line
