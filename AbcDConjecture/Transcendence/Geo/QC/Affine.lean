/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Cart
import AbcDConjecture.Transcendence.Geo.Cx.Exact
import AbcDConjecture.Transcendence.Geo.Cx.Ops
public import AbcDConjecture.Transcendence.Geo.QC.AffineModel
public import AbcDConjecture.Transcendence.Geo.QC.AffineExact
public import AbcDConjecture.Transcendence.Geo.QC.DirectImage
public import AbcDConjecture.Transcendence.Geo.QC.Scheme
public import AbcDConjecture.Transcendence.Geo.QC.SectionsBC
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.Topos.AbExactOn
import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.GodExcision
import AbcDConjecture.Transcendence.Geo.Topos.SkySplit
import AbcDConjecture.Transcendence.Geo.Topos.Tower
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
public import Mathlib.Topology.QuasiSeparated

/-!
# Acyclicity and bounds for quasi-coherent modules

* Acyclicity of sheaves in explicit affine form, and of quasi-coherent modules on affine opens.
* Quasi-isomorphism to cochains for termwise quasi-coherent complexes on an affine scheme.
* Compatibility with direct image along affine morphisms.
* Vanishing from open covers and cohomological dimension bounds for quasi-coherent modules on
  quasi-compact quasi-separated schemes.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open TopologicalSpace Filter Topology Function

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture

section
variable {X : Type} [TopologicalSpace X]
variable {A : Type*} [CommRing A] {D : Type*} [AddCommGroup D] [Module A D]
variable {p : X ≃ₜ PrimeSpectrum A}
variable {F : AbSh (TopSite X)} [∀ x, Module A (F.stalk x)]
variable {i : ∀ x, D →ₗ[A] F.stalk x}

namespace QC.AffineModel

lemma acyclicOn_basic (h : AffineModel p F.sheets i) (a : A) :
    F.AcyclicOn ((TopSite X).yon (basic p a)) :=
  AbSh.ExactOn.acyclicOn fun n => Primitive.exact_affine h n a

lemma acyclic (h : AffineModel p F.sheets i) :
    F.Acyclic := by
  rw [← F.acyclicOn_top_iff, ← basic_one p]
  exact h.acyclicOn_basic 1

end QC.AffineModel

variable {R : RingSh (TopSite X)} {M : ModSh R} {U : Opens X}

lemma ModSh.SecModels.acyclicOn (h : M.SecModels U) (w : R.AffineData U) :
    M.AcyclicOn ((TopSite X).yon U) := by
  apply ((Map.pull (TopSite.subtype U) M).acyclicOn_iff_open
    U.isOpen.isOpenEmbedding_subtypeVal Subtype.range_val (fun _ => bijective_id)).mpr
  let G := ((TopSite.subtype U).pullMod M).ab
  let : ∀ x, Module (R.Sec U) (G.stalk x) := M.germModule U
  exact AbcDConjecture.Transcendence.QC.AffineModel.acyclic
    (F := G) (i := M.germLinear U) (Models.affineModel h w)

end

/-! ### Schemes -/

section
variable {X Y : Scheme.{0}} {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
variable {U : X.Opens}

lemma ModSh.acyclicOn_affine (hU : IsAffineOpen U) (h : ∀ x ∈ U, M.QCAt x) :
    M.AcyclicOn ((TopSite X).yon U) :=
  ((secModels_iff_qcAt hU).mpr h).acyclicOn hU.affineData

lemma ModSh.QC.acyclicOn (h : M.QC) (hU : IsAffineOpen U) :
    M.AcyclicOn ((TopSite X).yon U) :=
  acyclicOn_affine hU fun x _ => h x

variable (A : CxSh (TopSite X))

variable {f : X ⟶ Y} [IsAffineHom f]

end

/-! ### Mayer–Vietoris for open subsets -/

namespace CxSh

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (A : CxSh (TopSite X)) {B : CxSh (TopSite Y)} {C : CxSh (TopSite Z)}
variable {U U' U'' : Opens X} {V V' : Opens Y} {W : Opens Z}
variable {R T : Type*} [Ring R] [Ring T]

/-- Derived sections over an open. -/
abbrev openCx (U : Opens X) := A.cochains ((TopSite X).yon U)

def resOpen (i : U' ≤ U) : A.openCx U ⟶ₖ A.openCx U' :=
  A.god.res ((TopSite X).yonMap i.hom)

@[simp] lemma resOpen_refl (U : Opens X) : A.resOpen (le_refl U) = .id _ :=
  res_id

def topRes (U : Opens X) : A.Rsections ⟶ₖ A.openCx U :=
  A.god.res ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩

lemma topRes_qiso : (A.topRes ⊤).Qiso :=
  A.god.res_qiso _ (fun _ => ⟨fun x y _ => by cases x; cases y; rfl,
    fun _ => ⟨⟨trivial⟩, rfl⟩⟩)

namespace Arrow

variable {A}

/-- Map on derived sections over opens. -/
def onOpen (u : A.Arrow B) (h : V ≤ u.base.invOpen U) : A.openCx U ⟶ₖ B.openCx V :=
  u.onCochains (u.base.pieceLE h)

end Arrow

private lemma pt_sub {x : X} (a b : ((TopSite X).yon U) x) : a = b := by
  cases a; cases b; rfl

lemma shortExact_opens {D P Q I : Opens X}
    (l : P ≤ D) (r : Q ≤ D) (a : I ≤ P) (b : I ≤ Q) (c : D ≤ P ⊔ Q) (d : P ⊓ Q ≤ I) :
    Cx.ShortExact (Cx.prod.lift (A.resOpen l) (A.resOpen r))
      (Cx.MV.diff (A.resOpen a) (A.resOpen b)) := by
  apply A.shortExact_excision
  intro x
  exact {
    comm _ := pt_sub _ _
    mono _ _ _ := pt_sub _ _
    mono' _ _ _ := pt_sub _ _
    pull hp hq _ := ⟨⟨d ⟨hp.down, hq.down⟩⟩, pt_sub _ _, pt_sub _ _⟩
    lifts hx h := by
      rcases c hx.down with hp|hq
      · exact (h ⟨⟨hp⟩, pt_sub _ _⟩).elim
      · exact ⟨⟨hq⟩, pt_sub _ _, fun _ _ => pt_sub _ _⟩ }

lemma shortExact_sup (P Q : Opens X) :
    Cx.ShortExact (Cx.prod.lift (A.resOpen (U := P ⊔ Q) le_sup_left) (A.resOpen le_sup_right))
      (Cx.MV.diff (A.resOpen (U' := P ⊓ Q) inf_le_left) (A.resOpen inf_le_right)) :=
  A.shortExact_opens _ _ _ _ le_rfl le_rfl

lemma cart_sup (P Q : Opens X) :
    Cx.IsCart (A.resOpen (U := P ⊔ Q) le_sup_left) (A.resOpen le_sup_right)
      (A.resOpen (U' := P ⊓ Q) inf_le_left) (A.resOpen inf_le_right) :=
  .of_shortExact (A.shortExact_sup P Q)

lemma subsingleton_open_bot (i : ℤ) : Subsingleton ((A.openCx ⊥).E i) :=
  ⟨fun _ _ => section_ext fun _ hx => hx.down.elim⟩

lemma vanishes_bot (i : ℤ) : Subsingleton ((A.openCx ⊥).H i) := by
  have := A.subsingleton_open_bot i
  infer_instance

variable {ι : Type*}

end CxSh

/-! ### A uniform dimension bound for qcqs schemes -/

namespace QC

variable {X : Scheme.{0}}

/-- A binary gluing condition yielding a uniform upper bound on cohomological dimension for
quasi-coherent modules, independent of their universe. -/
inductive DimBound : X.Opens → ℕ → Prop
  | affine {U} : IsAffineOpen U → DimBound U 0
  | glue {U V a b c} : DimBound U a → DimBound V b → DimBound (U ⊓ V) c →
      DimBound (U ⊔ V) (max (max a b) (c + 1))

variable (X) [CompactSpace X] [QuasiSeparatedSpace X]

end QC

end AbcDConjecture.Transcendence
