/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Point.SFT
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import AbcDConjecture.Transcendence.Geo.Limit.Examples
import AbcDConjecture.Transcendence.Geo.Limit.Formal
import AbcDConjecture.Transcendence.Geo.Limit.Local
import AbcDConjecture.Transcendence.Geo.Limit.SNC
import AbcDConjecture.Transcendence.Geo.Limit.Tower
import AbcDConjecture.Transcendence.Geo.Point.Density
import AbcDConjecture.Transcendence.Geo.Scheme.FP
import AbcDConjecture.Transcendence.PeriodRelations.Nagata.Basic
import AbcDConjecture.Transcendence.PeriodRelations.Nagata.Compactification
import AbcDConjecture.Vojta.Geometry.Scheme.Image
import AbcDConjecture.Vojta.Geometry.Scheme.Separated
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Localization

/-!
# Proper counting models

Spread out a separated scheme of finite type over the number field, compactify it over
its ring of integers, and take the scheme-theoretic closure of the generic fibre.
Base change gives models over the rings of `S`-integers.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry NumberField
open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

namespace Model

local notation "η" => Sp.map (algebraMap (𝓞 K) K)

local instance : IsPreimmersion η :=
  IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 K))

open AbcDConjecture.Transcendence.Spread in
private theorem spread (π : X ⟶ Sp K) [IsSFT π] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Sp (𝓞 K)), IsSFT p ∧ ∃ j, IsPullback j π p η := by
  let T := (RingTower.factorial (𝓞 K) K).spec
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsFP (show X ⟶ T.obj ⊤ from π) := (⟨⟩ : IsFP π)
  obtain ⟨i, hi, h⟩ := AbcDConjecture.Transcendence.Spread.exists_stage_of_eventually
    (Tower.descendsWith_of_spreads (X := T) @IsSeparated (f := π)
      (inferInstance : IsSeparated π))
  lift i to ℕ using hi
  let A := Localization.Away (i.factorial : 𝓞 K)
  let φ : A →+* K := IsLocalization.Away.lift _ (RingTower.factorial_unit (𝓞 K) K i)
  obtain ⟨Y, p, j, hp, pb, hsep⟩ :
      ∃ (Y : Scheme.{0}) (p : Y ⟶ Sp A), ∃ j, IsFP p ∧
        IsPullback j π p (Sp.map φ) ∧ IsSeparated p := h
  let u := Sp.map (algebraMap (𝓞 K) A)
  have : IsOpenImmersion u := IsOpenImmersion.of_isLocalization (i.factorial : 𝓞 K)
  refine ⟨Y, p ≫ u, ⟨⟩, j, ?_⟩
  suffices sq : IsPullback (Sp.map φ) (𝟙 _) u η by
    simpa only [Category.comp_id] using pb.paste_vert sq
  refine IsPullback.of_vert_isIso_mono ⟨?_⟩
  rw [Category.id_comp, ← Sp.map_comp]
  congr 1
  exact RingHom.ext fun _ => IsLocalization.Away.lift_eq _ (RingTower.factorial_unit (𝓞 K) K i) _

open AbcDConjecture.Transcendence.PeriodRelations in
/-- Spread out and compactify a separated finite-type scheme over a number field. -/
theorem preimmerse (π : X ⟶ Sp K) [IsSFT π] :
    ∃ (P : Scheme.{0}) (q : P ⟶ Sp (𝓞 K)), IsProper q ∧
      ∃ f, IsPreimmersion f ∧ f ≫ q = π ≫ η := by
  obtain ⟨Y, p, hp, j, pb⟩ := spread π
  let := Nagata.assemblyStep
  obtain ⟨⟨M⟩⟩ := Nagata.compactifiable (SFT.mk Y p)
  have : IsPreimmersion j :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) pb.flip inferInstance
  have := M.pair.openImm
  exact ⟨_, M.P.π, M.proper, j ≫ M.j.hom, inferInstance,
    by rw [Category.assoc, M.j.over, pb.w]⟩

/-- A proper generic fibre preimmersed into a proper scheme is the generic fibre of
its scheme-theoretic closure. -/
private theorem closure_pullback {P : Scheme.{0}} (π : X ⟶ Sp K) [IsProper π]
    (q : P ⟶ Sp (𝓞 K)) [IsProper q] (f : X ⟶ P) [IsPreimmersion f] [QuasiCompact f]
    (e : f ≫ q = π ≫ η) : IsPullback f.toImage π (f.imageι ≫ q) η := by
  have : Flat η := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  apply AbcDConjecture.AlgebraicGeometry.Scheme.Hom.isPullback_toImage_of_lift_closed f π q η e
  let g := pullback.lift f π e
  have : IsProper (g ≫ pullback.snd q η) := by
    rw [pullback.lift_snd]; infer_instance
  have : IsPreimmersion (g ≫ pullback.fst q η) := by
    rw [pullback.lift_fst]; infer_instance
  have := IsProper.of_comp g (pullback.snd q η)
  have := IsPreimmersion.of_comp g (pullback.fst q η)
  exact .of_isPreimmersion g g.isClosedMap.isClosed_range

/-- Taking the closure of an integral generic fibre gives an integral proper model. -/
theorem takeClosure {P : Scheme.{0}} (π : X ⟶ Sp K) [IsProper π] [IsIntegral X]
    (q : P ⟶ Sp (𝓞 K)) [IsProper q] (f : X ⟶ P) [IsPreimmersion f]
    (e : f ≫ q = π ≫ η) :
    ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (p : Z ⟶ Sp (𝓞 K)),
      IsProper p ∧ ∃ j, IsPullback j π p η ∧ ∃ k, j ≫ k = f := by
  have : QuasiCompact (f ≫ q) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp f q
  exact ⟨_, isIntegral_image f, f.imageι ≫ q, inferInstance, _,
    closure_pullback π q f e, f.imageι, f.toImage_imageι⟩

private theorem flat_affine {A : CommRingCat.{0}} (p : Spec A ⟶ Sp (𝓞 K))
    [IsDominant p] [IsIntegral (Spec A)] : Flat p := by
  have : IsDomain A := (affine_isIntegral_iff _).mp inferInstance
  obtain ⟨f, rfl⟩ := Spec.map_surjective p
  let φ : 𝓞 K →+* A := f.hom
  have h : DenseRange (PrimeSpectrum.comap φ) := (Spec.map f).denseRange
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, nilradical_eq_zero, Ideal.zero_eq_bot,
    le_bot_iff, ← RingHom.injective_iff_ker_eq_bot] at h
  let := φ.toAlgebra
  have : Module.IsTorsionFree (𝓞 K) A := Module.isTorsionFree_iff_algebraMap_injective.mpr h
  exact Flat.SpecMap_iff.mpr (inferInstanceAs (Module.Flat (𝓞 K) A))

private theorem flat (p : X ⟶ Sp (𝓞 K)) [IsIntegral X] [IsDominant p] : Flat p := by
  have : IsZariskiLocalAtSource (@Flat.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) X.affineCover).mpr fun i => ?_
  rcases isEmpty_or_nonempty (X.affineCover.X i) with h | h
  · exact Flat.of_stalkMap _ (fun x => isEmptyElim x)
  let g := X.affineCover.f i
  have : IsDominant g := ⟨g.opensRange.isOpen.dense (Set.range_nonempty _)⟩
  have hI := isIntegral_of_isOpenImmersion g
  have hd : IsDominant (g ≫ p) := inferInstance
  exact @flat_affine _ _ _ _ (g ≫ p) hd hI

/-- An integral model with nonempty generic fibre over the ring of integers is flat,
by dominance and torsion-freeness over a Dedekind domain. -/
theorem flat_pb {Y : Scheme.{0}} [Nonempty X] [IsIntegral Y]
    (π : X ⟶ Sp K) (p : Y ⟶ Sp (𝓞 K)) (j : X ⟶ Y)
    (pb : IsPullback j π p η) : Flat p := by
  have s : Function.Surjective π := fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩
  have : IsDominant π := ⟨s.denseRange⟩
  have : IsDominant η := dominant_SpecMap _ (IsFractionRing.injective (𝓞 K) K)
  have : IsDominant (j ≫ p) := by rw [pb.w]; infer_instance
  have := IsDominant.of_comp j p
  exact flat p

private def changeBase {Y : Scheme.{0}} (π : X ⟶ Sp K) (p : Y ⟶ Sp (𝓞 K)) [IsProper p]
    (j : X ⟶ Y) (pb : IsPullback j π p η) (S : Finset (FinPlace K)) : CountingModel π := by
  let A := (S : Set (FinPlace K)).integer K
  let u := Sp.map A.val.toRingHom
  let a := Sp.map (algebraMap (𝓞 K) A)
  have e : u ≫ a = η := by rw [← Sp.map_comp]; rfl
  have w : j ≫ p = (π ≫ u) ≫ a := by rw [Category.assoc, e, pb.w]
  refine { S₀ := S
           Y := pullback p a
           model := pullback.snd p a
           proper := inferInstance
           j := pullback.lift _ _ w
           genericFibre := ?_ }
  refine IsPullback.of_right ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback p a)
  change IsPullback (pullback.lift j (π ≫ u) w ≫ pullback.fst p a) π p (u ≫ a)
  rwa [pullback.lift_fst, e]

private theorem integral {π : X ⟶ Sp K} (M : CountingModel π)
    [IsIntegral X] [Flat M.model] : IsIntegral M.Y := by
  let u := Sp.map ((M.S₀ : Set (FinPlace K)).integer K).val.toRingHom
  have : IsDominant u := dominant_SpecMap _ Subtype.val_injective
  have hu : IsSchemeTheoreticallyDominant u := .of_isDominant u
  have : IsSchemeTheoreticallyDominant M.j :=
    @IsSchemeTheoreticallyDominant.of_isPullback _ _ _ _ _ _ _ _ M.genericFibre.flip hu
      inferInstance inferInstance
  have : QuasiCompact M.j :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) M.genericFibre.flip inferInstance
  exact isIntegral_of_schemeDominant M.j

/-- Every proper scheme over a number field has a proper reduction model for any
finite set of excluded primes. -/
theorem exists_reductionModel (π : X ⟶ Sp K) [IsProper π] (S : Finset (FinPlace K)) :
    ∃ M : CountingModel π, M.S₀ = S := by
  have : IsSFT π := ⟨⟩
  obtain ⟨P, q, hq, f, hf, e⟩ := preimmerse π
  have : QuasiCompact (f ≫ q) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp f q
  exact ⟨changeBase π (f.imageι ≫ q) f.toImage (closure_pullback π q f e) S, rfl⟩

end Model

/-- An integral proper scheme over a number field has an integral proper model over
its ring of integers. -/
theorem properModelExists (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (p : Y ⟶ Sp (𝓞 K)),
      IsProper p ∧ ∃ j, IsPullback j π p (Sp.map (algebraMap (𝓞 K) K)) := by
  have : IsSFT π := ⟨⟩
  obtain ⟨P, q, hq, f, hf, e⟩ := Model.preimmerse π
  obtain ⟨Y, hY, p, hp, j, pb, -⟩ := Model.takeClosure π q f e
  exact ⟨Y, hY, p, hp, j, pb⟩

namespace Model

/-- For an integral proper scheme the model over the ring of `S`-integers
can be chosen integral and flat, with precisely the given excluded primes. -/
theorem strict_model (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (S : Finset (FinPlace K)) :
    ∃ M : CountingModel π, M.S₀ = S ∧ Flat M.model ∧ IsIntegral M.Y := by
  obtain ⟨Y, hY, p, hp, j, pb⟩ := properModelExists π
  have := flat_pb π p j pb
  let M := changeBase π p j pb S
  have h : Flat M.model := inferInstanceAs (Flat (pullback.snd p
    (Sp.map (algebraMap (𝓞 K) ((S : Set (FinPlace K)).integer K)))))
  exact ⟨M, rfl, h, integral M⟩

end Model
end AbcDConjecture.Vojta.Geometry
