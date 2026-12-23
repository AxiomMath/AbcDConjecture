/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Groups.Affine.Units
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Nullstellensatz and consequences

* Vanishing ideals on affine spaces and units in the coordinate algebra.
* Regularity is local (and functions locally fractions are regular).
* Integral morphisms are closed.
* Chevalley's theorem.

The Nullstellensatz and Chevalley's theorem relate polynomial equations, vanishing ideals, and
images of affine algebraic sets.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Groups

open Set

/-! ## Algebraic Nullstellensatz -/

section

variable (k K : Type*) [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- Maximal ideals are realized as kernels over an algebraically closed field. -/
theorem exists_algHom_ker {m : Ideal A} (hm : m.IsMaximal) :
    ∃ φ : A →ₐ[k] K, RingHom.ker φ = m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let i : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨i.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun x => ?_⟩
  exact (map_eq_zero_iff _ i.injective).trans Ideal.Quotient.eq_zero_iff_mem

/-- Nullstellensatz: membership in the radical can be tested on points. -/
theorem mem_radical_iff_forall_algHom {I : Ideal A} {a : A} :
    a ∈ I.radical ↔ ∀ φ : A →ₐ[k] K, I ≤ RingHom.ker φ → φ a = 0 := by
  constructor
  · intro ha φ hφ
    change a ∈ RingHom.ker φ
    rw [← (RingHom.ker_isPrime φ).radical]
    exact Ideal.radical_mono hφ ha
  · intro h
    have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨hle, hm⟩
    obtain ⟨φ, rfl⟩ := exists_algHom_ker k K hm
    exact h φ hle

theorem eq_zero_of_forall_algHom [IsReduced A] {a : A}
    (h : ∀ φ : A →ₐ[k] K, φ a = 0) : a = 0 := by
  have ha : a ∈ (⊥ : Ideal A).radical :=
    (mem_radical_iff_forall_algHom k K).mpr fun φ _ => h φ
  rw [Ideal.isRadical_bot.radical] at ha
  exact ha

end

/-! ## Ideals and zero loci -/

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t : Set X}
variable {I J : Ideal (coords X)}

theorem isMaximal_ker_point (x : X) : (RingHom.ker (point x)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, (point x).commutes c⟩

theorem injective_ker_point [ZSeparated X] :
    Function.Injective (fun x : X => RingHom.ker (point x)) := by
  intro x y h
  change RingHom.ker (point x) = RingHom.ker (point y) at h
  rw [← vanishingIdeal_singleton, ← vanishingIdeal_singleton] at h
  have he := congrArg zeroLocus h
  rw [zeroLocus_vanishingIdeal, zeroLocus_vanishingIdeal, zClosed_singleton.zClosure_eq,
    zClosed_singleton.zClosure_eq, singleton_eq_singleton_iff] at he
  exact he

section

variable [Affine X]

theorem isMaximal_iff_ker_point :
    I.IsMaximal ↔ ∃ x : X, RingHom.ker (point x) = I := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_algHom_ker ℂ ℂ h
    obtain ⟨x, rfl⟩ := point_surjective φ
    exact ⟨x, hφ⟩
  · rintro ⟨x, rfl⟩
    exact isMaximal_ker_point x

/-- Nullstellensatz on affine spaces. -/
theorem vanishingIdeal_zeroLocus (I : Ideal (coords X)) :
    vanishingIdeal (zeroLocus I) = I.radical := by
  ext
  rw [mem_vanishingIdeal, mem_radical_iff_forall_algHom ℂ ℂ, point_surjective.forall]
  rfl

@[simp] theorem zeroLocus_eq_empty : zeroLocus I = ∅ ↔ I = ⊤ := by
  rw [← vanishingIdeal_eq_top_iff, vanishingIdeal_zeroLocus, Ideal.radical_eq_top]

theorem zIrreducible_zeroLocus_iff :
    ZIrreducible (zeroLocus I) ↔ I.radical.IsPrime := by
  rw [zIrreducible_iff_isPrime, vanishingIdeal_zeroLocus]

theorem zIrreducible_zeroLocus (hI : I.IsPrime) : ZIrreducible (zeroLocus I) := by
  rwa [zIrreducible_zeroLocus_iff, hI.radical]

/-! ## Locality -/

end

/-! ## Passage to prime spectrum -/

open Topology TopologicalSpace

attribute [local instance high] zariski

/-- The evaluation map to Spec. -/
def toSpec (x : X) : PrimeSpectrum (coords X) :=
  ⟨RingHom.ker (point x), (isMaximal_ker_point x).isPrime⟩

@[simp] theorem toSpec_asIdeal (x : X) : (toSpec x).asIdeal = RingHom.ker (point x) := rfl

theorem preimage_toSpec_zeroLocus (I : Ideal (coords X)) :
    toSpec ⁻¹' PrimeSpectrum.zeroLocus (I : Set (coords X)) = zeroLocus I :=
  Set.ext fun x => (PrimeSpectrum.mem_zeroLocus (toSpec x) _).trans mem_zeroLocus_iff.symm

theorem continuous_toSpec : Continuous (toSpec (X := X)) := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  obtain ⟨t, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus s).mp hs
  rw [← PrimeSpectrum.zeroLocus_span, preimage_toSpec_zeroLocus]
  exact zClosed_zeroLocus

theorem Regular.comap_toSpec {f : X → Y} (hf : Regular f) (x : X) :
    PrimeSpectrum.comap hf.pull.toRingHom (toSpec x) = toSpec (f x) :=
  PrimeSpectrum.ext (by ext; rfl)

/-- Over a complex point in the target, if there is a prime over it containing I,
then there is also a complex point in `V(I)` over it. -/
theorem Regular.image_zeroLocus [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) (I : Ideal (coords X)) :
    f '' zeroLocus I =
      toSpec ⁻¹' (PrimeSpectrum.comap hf.pull.toRingHom ''
        PrimeSpectrum.zeroLocus (I : Set (coords X))) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨toSpec x, (PrimeSpectrum.mem_zeroLocus _ _).mpr (mem_zeroLocus_iff.mp hx),
      hf.comap_toSpec x⟩
  · rintro y ⟨p, hp, e⟩
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hm
    have hle : RingHom.ker (point y) ≤ RingHom.ker (point (f x)) := by
      rw [← toSpec_asIdeal y, ← e, ← toSpec_asIdeal (f x), ← hf.comap_toSpec]
      exact Ideal.comap_mono hpm
    have heq := (isMaximal_ker_point y).eq_of_le (isMaximal_ker_point (f x)).ne_top hle
    refine ⟨x, mem_zeroLocus_iff.mpr (le_trans ?_ hpm), injective_ker_point heq.symm⟩
    exact (PrimeSpectrum.mem_zeroLocus _ _).mp hp

theorem Regular.range_eq_preimage_toSpec [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) :
    range f = toSpec ⁻¹' range (PrimeSpectrum.comap hf.pull.toRingHom) := by
  simpa using hf.image_zeroLocus ⊥

/-! ## Chevalley -/

theorem Regular.pull_finitePresentation [ZFiniteType X] [ZFiniteType Y]
    {f : X → Y} (hf : Regular f) :
    hf.pull.toRingHom.FinitePresentation := by
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have h := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (coords Y) (coords X)
  exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp h)

theorem Regular.zConstructible_range [Affine X] [ZFiniteType Y] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) : ZConstructible (range f) := by
  rw [hf.range_eq_preimage_toSpec]
  exact (PrimeSpectrum.isConstructible_range_comap hf.pull_finitePresentation).preimage
    continuous_toSpec (fun _ _ _ _ _ _ => isCompact_zariski _)

/-- Chevalley's theorem: constructibility of images. -/
theorem ZConstructible.image [Affine X] [ZFiniteType Y] [ZSeparated Y]
    (hs : ZConstructible s) {f : X → Y} (hf : Regular f) :
    ZConstructible (f '' s) := by
  refine hs.induction_piece (P := fun s => ZConstructible (f '' s)) ?_ ?_
  · intro t ht d
    have := ht.affine
    have c := ((regular_coord d).restrict t).principalChart
    have := c.affine
    have h := ((hf.restrict t).comp c.regular).zConstructible_range
    rw [range_comp, c.range] at h
    have e : t ∩ {x | d.val x ≠ 0} =
        Subtype.val '' {x : t | t.domRestrict d.val x ≠ 0} := by
      ext x
      simp [Set.domRestrict, and_comm]
    rw [e, image_image]
    exact h
  · intro u v hu hv
    rw [image_union]
    exact hu.union hv

/-! ## Realizing finitely generated algebras

To complete the dictionary: every finitely generated reduced complex
algebra is the coordinate algebra of its complex points, made affine
using evaluation functions. Along with `regularPullEquiv`, this gives
the contravariant correspondence on objects and morphisms.
-/

/-- Complex points of an algebra. -/
structure SpecPoints (A : Type) [CommRing A] [Algebra ℂ A] where
  hom : A →ₐ[ℂ] ℂ

namespace SpecPoints

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

@[ext] theorem ext {x y : SpecPoints A} (h : x.hom = y.hom) : x = y := by
  cases x; cases y; congr

instance : Preaffine (SpecPoints A) where
  coords := (AlgHom.pi hom).range

/-- Evaluation: each algebra element gives a function. -/
def eval (A : Type) [CommRing A] [Algebra ℂ A] :
    A →ₐ[ℂ] coords (SpecPoints A) :=
  (AlgHom.pi hom).rangeRestrict

@[simp] theorem eval_apply (a : A) (x : SpecPoints A) :
    (eval A a).val x = x.hom a := rfl

theorem surjective_eval : Function.Surjective (eval A) := by
  rintro ⟨_, ⟨a, rfl⟩⟩
  exact ⟨a, rfl⟩

theorem injective_eval [Algebra.FiniteType ℂ A] [IsReduced A] :
    Function.Injective (eval A) :=
  (injective_iff_map_eq_zero _).mpr fun _ h =>
    eq_zero_of_forall_algHom ℂ ℂ (fun φ => congrFun (congrArg Subtype.val h) ⟨φ⟩)

/-- The coordinate algebra is the original algebra if reduced of finite type. -/
def coordsEquiv (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [IsReduced A] : A ≃ₐ[ℂ] coords (SpecPoints A) :=
  AlgEquiv.ofBijective (eval A) ⟨injective_eval, surjective_eval⟩

@[simp] theorem coordsEquiv_apply [Algebra.FiniteType ℂ A] [IsReduced A]
    (a : A) (x : SpecPoints A) :
    (coordsEquiv A a).val x = x.hom a := rfl

theorem comp_eval (x : SpecPoints A) : (point x).comp (eval A) = x.hom := rfl

instance : ZSeparated (SpecPoints A) :=
  ⟨fun _ _ h => ext (by rw [← comp_eval, ← comp_eval, h])⟩

instance [Algebra.FiniteType ℂ A] : Affine (SpecPoints A) where
  fg := (Subalgebra.fg_iff_finiteType _).mpr
    (Algebra.FiniteType.of_surjective (eval A) surjective_eval)
  bijective_point := ⟨point_injective, fun φ =>
    ⟨⟨φ.comp (eval A)⟩, (AlgHom.cancel_right surjective_eval).mp rfl⟩⟩

theorem regular_iff {f : X → SpecPoints A} :
    Regular f ↔ ∀ a, Regular (fun x => (f x).hom a) := by
  constructor
  · exact fun hf a => (regular_coord (eval A a)).comp hf
  · rintro h _ ⟨a, rfl⟩
    exact (h a).mem_coords

/-- Induced map of points. -/
def comap (f : A →ₐ[ℂ] B) (x : SpecPoints B) : SpecPoints A := ⟨x.hom.comp f⟩

theorem regular_comap (f : A →ₐ[ℂ] B) : Regular (comap f) :=
  regular_iff.mpr fun a => regular_coord (eval B (f a))

@[simp] theorem pull_eval (f : A →ₐ[ℂ] B) (a : A) :
    (regular_comap f).pull (eval A a) = eval B (f a) := rfl

end SpecPoints

end AbcDConjecture.Transcendence.Groups
