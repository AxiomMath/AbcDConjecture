/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Proj.General
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Line
import AbcDConjecture.Transcendence.Geo.Proj.Bertini
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.Smooth.Lift
import AbcDConjecture.Transcendence.Geo.Smooth.RegularSmooth
import AbcDConjecture.Transcendence.Geo.Smooth.RingCriterion
import Mathlib.Algebra.CharP.Algebra
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Generic SNC and Bertini in characteristic zero

At a point over the generic point of an integral base, absolute SNC implies relative SNC.
Applying this to the universal incidence divisor on the product with the parameter space
shows that a general member of a basepoint-free system is transverse to an SNC boundary.
Unlike Bertini via first-jet separation, this permits systems pulled back from a base.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open _root_.IsLocalRing

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry

namespace Vojta.Geometry.Mark

open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (active)

variable {k : Type} [Field k] {X S : Scheme.{0}} {ι : Type}

/-- Absolute SNC at a point over the generic point of an integral characteristic-zero
base implies relative SNC at that point. -/
theorem generic_sncAt [CharZero k] (s : S ⟶ Sp k) [IsIntegral S]
    [LocallyOfFiniteType s] {f : X ⟶ S} [LocallyOfFiniteType f]
    {E : ι → X.IdealSheafData} {x : X} (hx : f x = genericPoint S)
    (h : (f ≫ s).SNCAt x E) : f.SNCAt x E := by
  have hfield : IsField (S.presheaf.stalk (f x)) := by
    rw [hx]
    exact Field.toIsField S.functionField
  let := hfield.toField
  let := (s.pt (S.ptOs (f x))).toRingHom.toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap k (S.presheaf.stalk (f x))).injective
  obtain ⟨z, hz, ez⟩ := h.coord
  have := hz.smoothAt.isRegularLocalRing
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have hp := f.fpAt x
  refine ⟨h.finite, h.fgAt, z, ⟨hp, ?_⟩, ez⟩
  let w (i : active x E) : maximalIdeal (X.presheaf.stalk x) :=
    ⟨z i, (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_stalk_le _).mp i.2 (by
      rw [ez]
      exact Ideal.subset_span rfl)⟩
  have ft := hp.essFiniteType
  refine (RingHom.formalCoord_iff_jet (.of_regular ft) ft ?_ w).mpr
    (hz.linearIndependent_jet w)
  exact .of_perfectField
    (ft.comp (_root_.RingHom.FiniteType.of_surjective _ residue_surjective).essFiniteType)

end Vojta.Geometry.Mark

namespace AlgebraicGeometry.Scheme.Hom

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom
open IdealSheafData

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ Sp K}
  {ι κ : Type} [Fintype ι] {D : κ → X.IdealSheafData}

private theorem linear_coord {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z : ι → A} (hz : (algebraMap R A).FormalCoord z)
    (b : R) (s : ι → R) (hs : ∃ i, IsUnit (s i)) :
    (algebraMap R A).FormalCoord (fun _ : Unit =>
      algebraMap R A b + ∑ i, z i * algebraMap R A (s i)) := by
  classical
  rw [RingHom.formalCoord_iff]
  obtain ⟨j, hj⟩ := hs
  obtain ⟨a, ha⟩ := hj.map (algebraMap R A)
  obtain ⟨l, hl⟩ := hz.exists_linearMap (M := Unit →₀ A)
    (fun i => if i = j then (a⁻¹ : Aˣ).val • Finsupp.single () 1 else 0)
  refine ⟨(RingHom.formalCoord_iff.mp hz).1, l, fun _ => ?_⟩
  simp only [map_add, map_sum, Derivation.map_algebraMap, zero_add,
    Derivation.leibniz, smul_zero, map_smul, hl]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, ← ha, smul_smul]
    simp
  · intro i _ hij
    simp [hij]
  · simp

variable [CharZero K] {L : X.Line} {b : X.Raw} {s : ι → X.Raw} {v : Set X}

/-- The universal incidence divisor and the pulled-back boundary are SNC over a dense
open of the parameter space, on the part lying over the specified open in `X`. -/
private theorem incidence {R : Type} [CommRing R]
    [IsNoetherian (Sp R)] [IsIntegral (Sp R)]
    {U : Scheme.{0}} {q : U ⟶ X} {r : U ⟶ Sp R} {g : Sp R ⟶ Sp K}
    [QuasiCompact r] [LocallyOfFiniteType r] [LocallyOfFiniteType g]
    (sq : IsPullback q r f g) (a : ι → R)
    (hc : ∀ p, g.Coord p (fun i => Sp.raw (a i) p))
    (hv : IsOpen v) (h : ∀ x ∈ v, f.SNCAt x D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x ∈ v, ∃ i, IsUnit (s i x)) :
    ∃ J : U.IdealSheafData,
      (∀ y, J.stalk y = Ideal.span {(q.rawMap b + ∑ i, r.spCoord (a i) * q.rawMap (s i)) y}) ∧
      ∀ᶠ p in nhds (genericPoint (Sp R)), ∀ y, r y = p → q y ∈ v →
        r.SNCAt y (Option.elim · J (fun i => (D i).comap q)) := by
  let t := q.rawMap b + ∑ i, r.spCoord (a i) * q.rawMap (s i)
  have reg : (q.lineMap L).Reg t :=
    (hb.pull q).add (r.reg_sum_spCoord (fun i => (hs i).pull q) a)
  obtain ⟨J, hJ⟩ := exists_ideal_line reg
  refine ⟨J, hJ, Incidence.eventually_generic r (q.continuous.isOpen_preimage v hv)
    isOpen_sncAt (fun z _ => genericPoint_specializes z) ?_⟩
  intro y hy hyv
  apply Vojta.Geometry.Mark.generic_sncAt g hy
  rw [← sq.w]
  have hq : q.SNCAt y (fun _ : Unit => J) := by
    refine .of_coord (z := fun _ : Unit => t y) (fun _ => (fg_line reg hJ).fgAt y)
      ?_ Subtype.val_injective (fun _ => hJ y)
    have hc' := (hc (r y)).baseChange sq.flip
    refine ⟨hc'.fpAt, ?_⟩
    let := (q.stalkMap y).hom.toAlgebra
    simp only [t, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, spCoord_def, rawMap_apply]
    change (algebraMap (X.presheaf.stalk (q y)) (U.presheaf.stalk y)).FormalCoord _
    exact linear_coord (R := X.presheaf.stalk (q y)) hc'.formal (b _) (fun i => s i _) (hj _ hyv)
  let e : Option κ ≃ κ ⊕ Unit := Equiv.optionEquivSumPUnit κ
  convert (hq.comp (h _ hyv)).restrict e.injective using 1
  funext i
  cases i <;> rfl

open MvPolynomial in
/-- A general member of a basepoint-free linear system in characteristic zero adds one
divisor to the SNC boundary on the specified open. -/
theorem bertiniOnCharZero [QuasiCompact f] [LocallyOfFiniteType f]
    (hv : IsOpen v) (h : ∀ x ∈ v, f.SNCAt x D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x ∈ v, ∃ i, IsUnit (s i x)) :
    ∀ᶠ c in generalCoefficients ι K,
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.spCoord (c i) * s i) x}) ∧
        ∀ x ∈ v, f.SNCAt x (Option.elim · I D) := by
  let g := Sp.map (C : K →+* MvPolynomial ι K)
  let q := pullback.fst f g
  let r := pullback.snd f g
  have sq : IsPullback q r f g := .of_hasPullback ..
  have : Smooth g := smooth_iff_forall_smoothAt.mpr fun x =>
    (Sp.chart_mvPolynomial x).coord.smoothAt
  obtain ⟨J, hJ, hgood⟩ := incidence sq MvPolynomial.X
    (fun p => (Sp.chart_mvPolynomial p).coord) hv h hb hs hj
  filter_upwards [(tendsto_eval_support _).eventually hgood] with c hc
  have ec : (eval c).comp C = _root_.RingHom.id _ := RingHom.ext fun _ => eval_C _
  have ht : Sp.map (eval c) ≫ g = 𝟙 _ := by rw [← Sp.map_comp, ec, Sp.map_id]
  obtain ⟨j, hj, hr⟩ := sq.exists_lift (𝟙 X) (f ≫ Sp.map (eval c)) (by simp [ht])
  have cart : IsPullback j f r (Sp.map (eval c)) :=
    .of_right (by rw [hj, ht]; exact .id_horiz _) hr sq
  refine ⟨J.comap j, fun x => ?_, fun x hx => ?_⟩
  · rw [stalk_comap, hJ, Ideal.map_span, Set.image_singleton, ← rawMap_apply]
    have eq (z) : j.rawMap (q.rawMap z) = z := by
      rw [← RingHom.comp_apply, ← comp_rawMap, hj, id_rawMap, RingHom.id_apply]
    simp only [map_add, map_sum, map_mul, eq, ← comp_spCoord, hr, spCoord_comp_map, eval_X]
  · have := (hc (j x)
      (by rw [← comp_apply, hr]; exact congrArg (Sp.map (eval c)) (Subsingleton.elim ..))
      (by rw [← comp_apply, hj]; exact hx)).baseChange cart
    convert this using 1
    funext i
    obtain _ | i := i
    · rfl
    · simp [← comap_comp, hj]

/-- A general member of a basepoint-free linear system in characteristic zero extends a
global SNC boundary. -/
theorem SNC.bertiniCharZero [QuasiCompact f] (h : f.SNC D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x, ∃ i, IsUnit (s i x)) :
    ∀ᶠ c in generalCoefficients ι K,
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.spCoord (c i) * s i) x}) ∧
        f.SNC (Option.elim · I D) := by
  have := h.smooth
  have := h.finite
  simpa only [snc_iff, Set.mem_univ, forall_true_left] using
    bertiniOnCharZero isOpen_univ (fun x _ => h.sncAt x) hb hs (fun x _ => hj x)

end AlgebraicGeometry.Scheme.Hom

end AbcDConjecture
