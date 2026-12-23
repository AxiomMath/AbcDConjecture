/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Pull
public import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
public import AbcDConjecture.Transcendence.Geo.Proj.LinePull
public import AbcDConjecture.Transcendence.Geo.QC.Cech
public import AbcDConjecture.Transcendence.Geo.QC.Cohom
public import AbcDConjecture.Transcendence.Geo.QC.PSpace
public import AbcDConjecture.Transcendence.Geo.QC.Projective
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
import AbcDConjecture.Transcendence.Geo.Cx.Exact
import AbcDConjecture.Transcendence.Geo.ModSh.PushTop
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.QC.Comparison
import AbcDConjecture.Transcendence.Geo.QC.DirectImage
import AbcDConjecture.Transcendence.Geo.QC.PSpaceProof
import AbcDConjecture.Transcendence.Geo.QC.Scalar
import AbcDConjecture.Transcendence.Geo.QC.Scheme
import AbcDConjecture.Transcendence.Geo.Topos.AbSingle
import AbcDConjecture.Transcendence.MixedTate.Cell.Devissage
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.Finite

/-!
# A form of Serre vanishing for projective space twists

A relative vanishing theorem for direct images along projective morphisms.
-/

@[expose] public section
noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory Limits Function Filter

namespace AbcDConjecture.Transcendence.PeriodRelations.Proper

open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (comp_lineMap comp_spSections map𝒪_comp)
open ModSh

universe u

/-! ## Serre vanishing -/

namespace Twists

open QC

variable {A ι : Type} [CommRing A] [Finite ι]

open Plane

private lemma pi_vanish (d : ℤ) (k : ℕ) (i : ℤ) (hi : 0 < i) (n : ℕ)
    (hn : 0 ≤ (n : ℤ) + d) :
    Subsingleton (((ModSh.pi fun _ : Fin k => twistModule A ι d).twist
      ((twistLine A ι) ^ n)).H i) := by
  let T := twistLine A ι
  have hv : Subsingleton (((twistModule A ι d).twist (T ^ n)).H i) := by
    change Subsingleton (((T ^ n * T ^ d).toMod).H i)
    rw [← zpow_natCast, ← zpow_add]
    exact (twist_cohom A ι).vanish ((n : ℤ) + d) i (by omega) (by omega)
  let M (_ : Fin k) := twistModule A ι d
  let N (j) := (M j).twist (T ^ n)
  have (j : Fin k) : Subsingleton ((N j).H i) := hv
  let p : ((ModSh.pi M).twist (T ^ n)).Hom (ModSh.pi N) :=
    ModSh.Hom.pi fun j => (ModSh.proj M j).twist (T ^ n)
  exact ((ModSh.piH N i).injective.comp
    (p.bijective_H (fun _ => bijective_id) i).injective).subsingleton

variable [IsNoetherianRing A]

private lemma step (i : ℤ)
    (ih : 0 < i + 1 → ∀ {K : ModSh.{0, 0, 0} (𝒪 (space A ι))}, K.FP →
      ∀ᶠ n : ℕ in atTop, Subsingleton ((K.twist ((twistLine A ι) ^ n)).H (i + 1)))
    (hi : 0 < i) {M : ModSh (𝒪 (space A ι))} (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, Subsingleton ((M.twist ((twistLine A ι) ^ n)).H i) := by
  have := locally_noetherian A ι
  obtain ⟨d, k, K, u, p, exactSeq, hk⟩ := (ample A ι).resolution_step hM
  filter_upwards [ih (by omega) hk, eventually_ge_atTop (-d).toNat] with n hn nd
  let L := (twistLine A ι) ^ n
  have := pi_vanish (A := A) (ι := ι) d k i hi n (by omega)
  have ex : ModSh.ShortExact (u.twist L) (p.twist L) :=
    ⟨exactSeq.inj, exactSeq.exact, exactSeq.surj⟩
  exact Cx.zero_of_exact_zero (ex.les.right (i := i) rfl) this hn

private lemma vanishing_small (i : ℤ) :
    0 < i → ∀ {M : ModSh.{0, 0, 0} (𝒪 (space A ι))}, M.FP →
    ∀ᶠ n : ℕ in atTop, Subsingleton ((M.twist ((twistLine A ι) ^ n)).H i) := by
  induction i using descend (Nat.card ι : ℤ) with
  | h i hi =>
    intro _ M hM
    exact Eventually.of_forall fun _ => (good_qc (hM.twist _).qc).vanish i hi
  | s i hi => exact step i hi

lemma vanishing_space {M : ModSh (𝒪 (space A ι))} (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((twistLine A ι) ^ n)).ab.Acyclic := by
  have : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Set.Ioo 0 (Nat.card ι : ℤ),
      Subsingleton ((M.twist ((twistLine A ι) ^ n)).H i) :=
    (eventually_all_finite (Set.finite_Ioo ..)).mpr fun _ hi =>
      step _ (vanishing_small _) hi.1 hM
  filter_upwards [this] with n hn
  intro i hi
  rcases lt_or_ge i (Nat.card ι : ℤ) with h | h
  · exact hn i ⟨hi, h⟩
  exact (good_qc (hM.twist _).qc).vanish i h

variable {X : Scheme.{0}} {M : ModSh (𝒪 X)}

lemma vanishing_closed (j : X ⟶ space A ι) [IsClosedImmersion j] (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((j.lineMap (twistLine A ι)) ^ n)).ab.Acyclic := by
  have := locally_noetherian A ι
  filter_upwards [vanishing_space (hM.pushMod j)] with n hn
  have hj := IsClosedImmersion.isClosedEmbedding j
  have hp := j.map𝒪.isPush_counitMod M
  have hp' : ((j.map𝒪.counitMod M).twist ((twistLine A ι) ^ n)).IsPush := by
    rw [ModSh.Map.isPush_iff_isClosedEmbedding hj] at hp ⊢
    exact hp
  rw [← map_pow]
  intro i hi
  have := hn i hi
  exact (hp'.bijective_H_closed hj i).surjective.subsingleton

variable {Y : Scheme.{0}} [IsLocallyNoetherian Y]
  (f : X ⟶ Y) (g : X ⟶ PSpace ι) [IsClosedImmersion (prod.lift f g)]

include f

lemma vanishing_affine [IsAffine Y] (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((g.lineMap (PSpace.O1 ι)) ^ n)).ab.Acyclic := by
  let A := Γ(Y, ⊤)
  have : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian (X := Y) ⟨⊤, isAffineOpen_top _⟩
  let j : X ⟶ space A ι := prod.lift f g ≫ prod.map Y.isoSpec.hom (𝟙 _)
  have hj : j ≫ prod.snd = g := by rw [show j = _ ≫ _ from rfl, Category.assoc, prod.map_snd,
    Category.comp_id, prod.lift_snd]
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (_ ≫ _))
  rw [← hj, comp_lineMap]
  exact vanishing_closed j hM

end Twists

/-! ## Twisting to compare to the direct image -/

open QC.Cech

variable {X Y : Scheme.{0}}

variable {M : ModSh (𝒪 X)} {f : X ⟶ Y}

/-! ## Coherence of projective pushforward in degree zero -/

namespace Push

private abbrev piece (U : X.Opens) :=
  (TopSite.map U.ι.base.hom).pieceOpen (U := U) (fun x => x.property)

variable {M : ModSh.{0, 0, 0} (𝒪 X)} {N : ModSh (𝒪 Y)} {u : ModSh.Map f.map𝒪 N M}

end Push

end AbcDConjecture.Transcendence.PeriodRelations.Proper
