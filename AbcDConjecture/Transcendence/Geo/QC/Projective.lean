/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Basic
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Pi
public import AbcDConjecture.Transcendence.Geo.ModSh.Push
public import AbcDConjecture.Transcendence.Geo.ModSh.VB
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
public import AbcDConjecture.Transcendence.Geo.Proj.AmpleQC
public import AbcDConjecture.Transcendence.Geo.Proj.Chart
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Proj.Twist
public import AbcDConjecture.Transcendence.Geo.Proj.TwistQC
public import AbcDConjecture.Transcendence.Geo.QC.Affine
public import AbcDConjecture.Transcendence.Geo.QC.Cech
public import AbcDConjecture.Transcendence.Geo.QC.Cohom
public import AbcDConjecture.Transcendence.Geo.QC.Comparison
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import AbcDConjecture.Transcendence.Geo.QC.DirectImage
public import AbcDConjecture.Transcendence.Geo.QC.Finite
public import AbcDConjecture.Transcendence.Geo.QC.Free
public import AbcDConjecture.Transcendence.Geo.QC.HFinite
public import AbcDConjecture.Transcendence.Geo.QC.LineDuality
public import AbcDConjecture.Transcendence.Geo.QC.Plane
public import AbcDConjecture.Transcendence.Geo.QC.PSpace
public import AbcDConjecture.Transcendence.Geo.QC.Push
public import AbcDConjecture.Transcendence.Geo.QC.Scalar
public import AbcDConjecture.Transcendence.Geo.QC.Scheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.AbCohom
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Sets.Opens
import AbcDConjecture.Transcendence.Geo.QC.PSpaceProof
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Init
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Order

/-!
# Finiteness on projective schemes

The finite Čech complex bounds cohomology on projective space. Finite
sums of negative ample twists and downward induction give finiteness
for coherent sheaves. Closed immersion pushforward then gives the result
for projective schemes.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Line 𝒪)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open _root_.AlgebraicGeometry CategoryTheory Limits Filter Function TopologicalSpace Topology
open ModSh

/-- A finite generating family for the inverse twist gives a stalkwise surjection
from a finite sum of the line bundle. -/
private lemma surjection_of_twist_generated {X : Type} [TopologicalSpace X] [CompactSpace X]
    {R : RingSh (TopSite X)} {L : LineBundle R} {M : ModSh R}
    (hg : (M.twist L⁻¹).Generated) (hf : (M.twist L⁻¹).FT) :
    ∃ (k : ℕ) (p : (ModSh.pi (fun _ : Fin k => L.toMod)).Hom M),
      ∀ x, Surjective (p x) := by
  obtain ⟨k, hk⟩ := GeneratedOn.finite_genOn hg isCompact_univ (fun x _ => hf x)
  obtain ⟨s, hs, hspan⟩ := genOn_iff_span.mp hk
  let j (i : Fin k) : L.toMod.Hom M := homOfLine (s i) (hs i)
  refine ⟨k, Hom.lsum j, fun x => LinearMap.range_eq_top.mp (top_unique ?_)⟩
  refine (hspan x trivial).ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  refine ⟨single (fun _ => L.toMod) i x (1 : R x), ?_⟩
  change ((Hom.lsum j).comp (single (fun _ => L.toMod) i)) x (1 : R x) = s i x
  rw [Hom.lsum_single]
  exact one_smul (R x) (s i x)

namespace LineBundle.IsAmple

variable {X : Scheme.{0}} {L : Line X} {M : ModSh (𝒪 X)}

lemma eventually_surjection (h : L.IsAmple) (hM : M.QC) (hf : M.FT) :
    ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ)
      (p : (ModSh.pi (fun _ : Fin k => L.powMod (-(n : ℤ)))).Hom M), ∀ x, Surjective (p x) := by
  have := h.compactSpace
  refine (h.eventually_generated hM hf).mono fun n hn => ?_
  have e : (L ^ (-(n : ℤ)))⁻¹ = L ^ n := by rw [zpow_neg, inv_inv, zpow_natCast]
  exact surjection_of_twist_generated (L := L ^ (-(n : ℤ))) (e.symm ▸ hn) (hf.twist _)

lemma resolution_step [IsLocallyNoetherian X] (h : L.IsAmple) (hM : M.FP) :
    ∃ (d : ℤ) (k : ℕ) (K : ModSh.{0, 0, 0} (𝒪 X))
      (u : K.Hom (ModSh.pi (fun _ : Fin k => L.powMod d)))
      (p : (ModSh.pi (fun _ : Fin k => L.powMod d)).Hom M), ShortExact u p ∧ K.FP := by
  obtain ⟨n, k, p, hp⟩ := (h.eventually_surjection hM.qc hM.ft).exists
  exact ⟨_, k, _, _, p, p.shortExact_ker hp,
    FP.ker p (VB.pi fun _ => LineBundle.vb _).fp hM.qc⟩

end LineBundle.IsAmple

namespace QC

lemma Cech.Good.vanish {X ι : Type} [TopologicalSpace X] [Finite ι] {U : ι → Opens X}
    {F : AbSh (TopSite X)} (h : Good U F)
    (n : ℤ) (hn : Nat.card ι ≤ n) :
    Subsingleton (F.H n) := by
  let := Fintype.ofFinite ι
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  rw [Nat.card_eq_fintype_card] at hn
  have : Subsingleton ((cech U F).E n) := ⟨fun _ _ => ext fun s _ e => by
    have := Finset.card_le_univ s
    omega⟩
  exact (h.equiv n).surjective.subsingleton

namespace Plane

variable (A ι : Type) [CommRing A] [Finite ι]

lemma ample : (twistLine A ι).IsAmple :=
  have := compact A ι
  (PSpace.isVeryAmple_relO1 ι (Sp A)).isAmple

lemma locally_noetherian [IsNoetherianRing A] : IsLocallyNoetherian (space A ι) :=
  LocallyOfFiniteType.isLocallyNoetherian (π A ι)

variable {A ι} {M : ModSh (𝒪 (space A ι))}

lemma good_qc (hM : M.QC) : Cech.Good (U A) M.ab :=
  ⟨PSpace.iSup_relChart _, fun s hs => hM.acyclicOn (affine_inter A s hs)⟩

end Plane

lemma descend {P : ℤ → Prop} (b : ℤ) (h : ∀ n ≥ b, P n) (s : ∀ n, P (n + 1) → P n) (n : ℤ) :
    P n :=
  Int.inductionOn' n b (h b le_rfl) (fun _ _ _ => h _ (by omega))
    (fun _ _ hi => s _ (by rwa [sub_add_cancel]))

namespace Plane

variable (A ι : Type) [CommRing A] [Finite ι] [IsNoetherianRing A]

/-- Combine the projective-space degree bound and twist cohomology with coherent
resolutions by finite sums of twists. -/
theorem finiteFor :
    FiniteFor (planeSections A ι)
      (ModSh.FP : ModSh.{0, 0, 0} (𝒪 (space A ι)) → Prop) := by
  let α := planeSections A ι
  have := locally_noetherian A ι
  have hfinite (n : ℤ) : ∀ M : ModSh.{0, 0, 0} (𝒪 (space A ι)), M.FP →
      letI := M.scalar α
      Module.Finite A (M.H n) := by
    induction n using descend (Nat.card ι) with
    | h n hn =>
      intro M hm
      let := M.scalar α
      have := (good_qc hm.qc).vanish n hn
      infer_instance
    | s n ih =>
      intro M hm
      obtain ⟨d, k, K, u, p, e, hk⟩ := (ample A ι).resolution_step hm
      let D (_ : Fin k) := twistModule A ι d
      let := (twistModule A ι d).scalar α
      have := (twist_cohom A ι).finite d n
      let := M.scalar α
      let := K.scalar α
      let := (ModSh.pi D).scalar α
      exact Cx.finite_middle (p.HLinear α n) (e.connLinear α rfl) (e.les.right rfl)
        (Module.Finite.equiv (piHLinear D α n).symm) (ih K hk)
  intro M hm
  let := M.scalar α
  exact ⟨⟨0, fun _ => M.H_neg⟩,
    ⟨Nat.card ι, fun n hn => (good_qc hm.qc).vanish n hn.le⟩,
    fun n => hfinite n M hm⟩

end Plane

universe u
variable {X Y : Scheme.{0}} {A : Type} [CommRing A]

theorem FiniteFor.closed {f : Y ⟶ Sp A} [IsLocallyNoetherian Y]
    (h : FiniteFor (spSections f) (ModSh.FP : ModSh.{0, 0, u} _ → Prop))
    (i : X ⟶ Y) [IsClosedImmersion i] :
    FiniteFor (spSections (i ≫ f)) (ModSh.FP : ModSh.{0, 0, u} _ → Prop) := by
  intro M hm
  let N := (map𝒪 i).pushMod M
  let := N.scalar (spSections f)
  let := M.scalar (spSections (i ≫ f))
  have e : (map𝒪 i).LiesOver (RingHom.id A) (spSections f) (spSections (i ≫ f)) :=
    (comp_spSections i f).symm
  exact (h (hm.pushMod i)).of_surjective id injective_id
    (((map𝒪 i).counitMod M).HLinear e)
    (fun n => (((map𝒪 i).isPush_counitMod M).bijective_H_closed
      (IsClosedImmersion.isClosedEmbedding i) n).2)

/-- Coherent module cohomology is finite for a projective scheme over a
Noetherian affine base. -/
theorem finite_projective [IsNoetherianRing A] (f : X ⟶ Sp A) [IsProjective f] :
    FiniteFor (spSections f) (ModSh.FP : ModSh.{0, 0, 0} (𝒪 X) → Prop) := by
  obtain ⟨ι, _, g, _⟩ := IsProjective.embedding (f := f)
  have := Plane.locally_noetherian A ι
  rw [← prod.lift_fst f g]
  intro M hm
  exact FiniteFor.closed (Plane.finiteFor A ι) (prod.lift f g) hm

end QC
end AbcDConjecture.Transcendence
