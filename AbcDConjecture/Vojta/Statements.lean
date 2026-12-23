/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.KrullDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Truncated Vojta inequalities and strong Bombieri–Lang

The truncated height inequality bounds a log canonical height in terms of the normalized log
discriminant, a truncated counting function, and the height of a big line bundle. Off the
exceptional locus, the slope threshold controls the coefficient of an ample height.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter IsDedekindDomain NumberField
open scoped NNReal nonZeroDivisors

namespace AbcDConjecture.Vojta

variable {X Y : Scheme.{0}} {k : Type} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A morphism admitting a closed immersion into a finite projective space over the target. -/
def Projective (π : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift π g)

/-! ### Line bundles -/

/-- A line bundle is a sheaf of modules locally isomorphic to the structure sheaf. -/
def IsLine (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over L U ≅ SheafOfModules.unit _)

/-- The presheaf stalk action, expressed on the underlying presheaf of a scheme module. -/
local instance (L : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (L.presheaf.stalk x : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) (M := L.val) x

/-- The germ of a section generates the stalk at the given point. -/
def Generates (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : Prop :=
  Submodule.span (X.presheaf.stalk x) {L.presheaf.germ U x hx s} = ⊤

/-- The tensor product of module sheaves is the sheafification of their presheaf tensor product. -/
def tensor (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) L.val M.val)

/-- The `n`th tensor power, starting with the structure sheaf. -/
def tensorPow (L : X.Modules) (n : ℕ) : X.Modules :=
  (fun M => tensor M L)^[n] (.unit X.ringCatSheaf)

/-- Positive tensor powers have sections whose generating loci give affine neighborhoods. -/
def Ample (L : X.Modules) : Prop :=
  ∀ x : X, ∃ (n : ℕ) (_ : 0 < n), let M := tensorPow L n
    ∃ (s : Γ(M, ⊤)) (U : X.affineOpens), x ∈ U.1 ∧ (∀ y, y ∈ U.1 ↔ Generates M s y trivial)

/-- Dimension of global sections over the base field of the scheme. -/
def dimensionOfSections (π : X ⟶ Spec (.of k)) (L : X.Modules) : ℕ :=
  letI := Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  Module.finrank k Γ(L, ⊤)

/-- Bigness in terms of maximal-order growth of global sections of tensor powers. -/
def Big (π : X ⟶ Spec (.of k)) (L : X.Modules) : Prop :=
  ∃ d : ℕ, topologicalKrullDim X = d ∧
    ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * dimensionOfSections π (tensorPow L n)

/-! ### Divisors and the canonical bundle -/

/-- The ideal of the stalk obtained from the ideals on affine neighborhoods. -/
def idealAt (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.presheaf.germ U x hx).hom

/-- The ideal is generated by a product of distinct members of a regular system of parameters. -/
def Crossing {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (z : ι → R),
    Function.Injective z ∧
    IsLocalRing.maximalIdeal R = Ideal.span (Set.range z) ∧
    ringKrullDim R = (Nat.card ι : WithBot ℕ∞) ∧
    ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

/-- Simple normal crossings are tested on stalks. -/
def HasSimpleNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, Crossing (idealAt D x)

/-- Normal crossings are tested étale locally. -/
def HasNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)

/-- An effective Cartier divisor is locally cut out by a non-zero-divisor. -/
def IsEffectiveCartier (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
    a ∈ (Γ(X, U))⁰ ∧ D.ideal U = Ideal.span {a}

/-- A line bundle equipped stalkwise with a global section cutting out the divisor. -/
def LineOf (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  IsLine L ∧ ∃ s : Γ(L, ⊤), ∀ x,
    ∃ e : (L.presheaf.stalk x : Type) ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x,
      let a := e (L.presheaf.germ ⊤ x trivial s)
      idealAt D x = Ideal.span {a} ∧ a ∈ (X.presheaf.stalk x)⁰

/-- Local freeness of rank `n`, witnessed by local sections giving bases in the stalks. -/
def IsLocallyFreeOfRank (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M, U),
    ∀ y (hy : y ∈ U),
      ∃ b : Module.Basis (Fin n) (X.presheaf.stalk y) (M.presheaf.stalk y : Type),
        ∀ i, b i = M.presheaf.germ U y hy (s i)

/-- Alternating maps of module sheaves are alternating on sections and commute with restriction. -/
structure Alt (M P : X.Modules) (n : ℕ) where
  /-- The alternating map on sections over an open set. -/
  app (U : X.Opens) : Γ(M, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(P, U)
  /-- Compatibility with restriction. -/
  natural {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)) :
    P.presheaf.map i.op (app U v) =
      app V (fun j => M.presheaf.map i.op (v j))

/-- The universal property of the exterior power of a module sheaf. -/
def IsExteriorPower (M P : X.Modules) (n : ℕ) : Prop :=
  ∃ a : Alt M P n, ∀ (N : X.Modules) (b : Alt M N n),
    ∃! h : P ⟶ N, ∀ U v, h.app U (a.app U v) = b.app U v

/-- The universal property of the sheaf of relative Kähler differentials. -/
def IsKaehlerDifferentialSheaf {S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c,
    ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)

/-- A canonical line bundle is a top exterior power of the sheaf of differentials. -/
def Canonical (π : X ⟶ Spec (.of k)) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules),
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

/-- A log canonical bundle is the canonical bundle tensored with the divisor line bundle. -/
def IsLogCanonicalBundle (π : X ⟶ Spec (.of k)) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

/-- Choice of a log canonical bundle when one exists. -/
def logCanonicalBundle (π : X ⟶ Spec (.of k)) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

/-! ### Heights and counts -/

/-- The `F`-valued points of a scheme over `k`. -/
abbrev Pt (π : X ⟶ Spec (.of k)) (F : Type) [Field F] [Algebra k F] :=
  {x : Spec (.of F) ⟶ X // x ≫ π = Spec.algebraMap k F}

/-- Points valued in the algebraic closure of the base field. -/
abbrev AlgPt (π : X ⟶ Spec (.of k)) := Pt π (AlgebraicClosure k)

section Arithmetic

variable [NumberField k] {π : X ⟶ Spec (.of k)} {L : X.Modules}

/-- The minimal number field over which the point descends, together with the descended point. -/
structure FieldOfDefinition (x : AlgPt π) where
  /-- The field of definition as a subfield of the algebraic closure. -/
  F : IntermediateField k (AlgebraicClosure k)
  /-- The field of definition is a number field. -/
  num : NumberField F
  /-- Finiteness of the field extension over `k`. -/
  finite : Module.Finite k F
  /-- The point over the field of definition. -/
  desc : Pt π F
  /-- The descended point extends to the original point. -/
  extends_eq : Spec.map (CommRingCat.ofHom F.val.toRingHom) ≫ desc.val = x.val
  /-- Every field of descent contains the field of definition. -/
  minimal (E : IntermediateField k (AlgebraicClosure k)) (y : Pt π E) :
    Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫ y.val = x.val → F ≤ E

/-- The logarithm of the root discriminant. -/
def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log (NumberField.rootDiscr F)

/-- The normalized log discriminant is the log of the absolute discriminant divided by the
absolute degree. -/
theorem normalizedLogDiscriminant_eq_log_abs_discr_div_finrank (F : Type) [Field F]
    [NumberField F] :
    normalizedLogDiscriminant F = Real.log |NumberField.discr F| / Module.finrank ℚ F := by
  have h : 0 < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  rw [normalizedLogDiscriminant, NumberField.rootDiscr_def, Int.cast_abs, Real.log_rpow h,
    div_eq_mul_inv, mul_comm]

/-- A proper model over the ring of `S₀`-integers, with the given generic fibre. -/
structure CountingModel (π : X ⟶ Spec (.of k)) where
  /-- The excluded finite primes; infinite places are implicitly excluded as well. -/
  S₀ : Finset (HeightOneSpectrum (𝓞 k))
  /-- The total space of the model. -/
  Y : Scheme.{0}
  /-- The structure morphism over the ring of `S₀`-integers. -/
  model : Y ⟶ Spec (.of (Set.integer (S₀ : Set (HeightOneSpectrum (𝓞 k))) k))
  /-- The structure morphism is proper. -/
  proper : IsProper model
  /-- The morphism from the given scheme to the model. -/
  j : X ⟶ Y
  /-- The square identifying the generic fibre. -/
  genericFibre : IsPullback j π model
    (Spec.map (CommRingCat.ofHom
      (Set.integer (S₀ : Set (HeightOneSpectrum (𝓞 k))) k).val.toRingHom))

variable {F : Type} [Field F] [NumberField F] [Algebra k F]

/-- A prime is good for the model if it does not lie over an excluded prime. -/
def Good (M : CountingModel π) (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ v ∈ M.S₀, w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 F)) ≠ v.asIdeal

/-- The point reduces into the closure of the boundary at the given good prime. -/
def Hit (M : CountingModel π) (D : Set X) (x : Pt π F) (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  Good M w ∧ ∃ y : Spec (.of (w.valuation F).valuationSubring) ⟶ M.Y,
    Spec.map (CommRingCat.ofHom (w.valuation F).valuationSubring.subtype) ≫ y = x.val ≫ M.j ∧
      y (IsLocalRing.closedPoint _) ∈ closure (M.j '' D)

/-- The logarithm of the absolute ideal norm of a prime. -/
def logAbsoluteNorm (w : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log w.asIdeal.absNorm

/-- The truncated count, in which each prime of contact is counted just once. -/
def count (M : CountingModel π) (D : Set X) (x : Pt π F) : ℝ := by
  classical
  exact (∑ᶠ w, if Hit M D x w then logAbsoluteNorm w else 0) / Module.finrank ℚ F

/-- A proper arithmetic model with a line bundle extending the one on the generic fibre. -/
structure Model (π : X ⟶ Spec (.of k)) (L : X.Modules) where
  /-- The total space of the model. -/
  Y : Scheme.{0}
  /-- The structure morphism over the ring of integers. -/
  base : Y ⟶ Spec (.of (𝓞 k))
  /-- The structure morphism is proper. -/
  proper : IsProper base
  /-- The morphism from the given scheme to the model. -/
  j : X ⟶ Y
  /-- The square identifying the generic fibre. -/
  genericFibre : IsPullback j π base (Spec.algebraMap (𝓞 k) k)
  /-- The extension of the module sheaf. -/
  ext : Y.Modules
  /-- The extension is a line bundle. -/
  line : IsLine ext
  /-- The extension restricts to the original line bundle. -/
  ident : (Scheme.Modules.pullback j).obj ext ≅ L

/-- Trivializations of the line bundle in the stalks, hence also in the fibres. -/
abbrev StalkCoordinates (L : X.Modules) :=
  ∀ x, (L.presheaf.stalk x : Type) ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x

/-- Value of a section at a local-ring-valued point, in the chosen stalk coordinates. -/
def value {R : Type} [CommRing R] [IsLocalRing R] (b : StalkCoordinates L) {U : X.Opens}
    (s : Γ(L, U)) (x : Spec (.of R) ⟶ X) (hx : x (IsLocalRing.closedPoint R) ∈ U) : R :=
  Scheme.stalkClosedPointTo x (b _ (L.presheaf.germ U _ hx s))

/-- A conjugation-invariant Hermitian metric recorded by the norms of the chosen stalk bases.
Continuity is tested in local frames on affines, using pointwise convergence of ring maps. -/
structure Hermitian (π : X ⟶ Spec (.of k)) (b : StalkCoordinates L) where
  /-- Norm of the basis vector over a complex-valued point. -/
  scale : (Spec (.of ℂ) ⟶ X) → ℝ
  /-- Norms of basis vectors are positive. -/
  pos : ∀ x, 0 < scale x
  /-- The scale is invariant under complex conjugation. -/
  conj : ∀ x, scale (Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) ≫ x) = scale x
  /-- The norm is continuous in each frame over a fixed embedding of the base field. -/
  continuous (U : X.Opens) (s : Γ(L, U)) (frame : ∀ x hx, Generates L s x hx)
      (R : Type) [CommRing R] (i : Spec (.of R) ⟶ X) [IsOpenImmersion i] (hi : ∀ y, i y ∈ U)
      (σ : Spec (.of ℂ) ⟶ Spec (.of k)) :
    @ContinuousOn (R →+* ℂ) ℝ (.induced (fun p => (p : R → ℂ)) inferInstance) inferInstance
      (fun p : R →+* ℂ =>
        let x := Spec.map (CommRingCat.ofHom p) ≫ i
        scale x * ‖value b s x (hi _)‖) {p | (Spec.map (CommRingCat.ofHom p) ≫ i) ≫ π = σ}

/-- Restrict a section of the arithmetic model to an open of the generic fibre. -/
def restrictSection (m : Model π L) {U : m.Y.Opens} (s : Γ(m.ext, U)) :
    Γ(L, m.j ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction m.j).homEquiv _ _ m.ident.hom).app U s

/-- A point over the completed valuation ring extends the given generic point. -/
def Extends (m : Model π L) (x : Pt π F) (w : HeightOneSpectrum (𝓞 F))
    (y : Spec (.of (w.adicCompletionIntegers F)) ⟶ m.Y) : Prop :=
  Spec.map (CommRingCat.ofHom (w.adicCompletionIntegers F).subtype) ≫ y =
    Spec.algebraMap F (w.adicCompletion F) ≫ x.val ≫ m.j

/-- Order of a fibre vector in the model lattice, computed by dividing by the value of any local
frame at the reduction. The multiplicative valuation takes a uniformizer to `exp (-1)`. -/
def IsOrder (m : Model π L) (b : StalkCoordinates L) (x : Pt π F)
    (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℤ) : Prop :=
  ∀ y, Extends m x w y →
    ∀ (U : m.Y.Opens) (_ : y (IsLocalRing.closedPoint _) ∈ U) (s : Γ(m.ext, U))
      (_ : ∀ z hz, Generates m.ext s z hz),
    ∃ hx, (Valued.v : Valuation (w.adicCompletion F) (WithZero (Multiplicative ℤ)))
      (algebraMap F (w.adicCompletion F) (a / value b (restrictSection m s) x.val hx)) =
        WithZero.exp (-n)

/-- Choice of an order of a fibre vector at a finite prime. -/
def ord (m : Model π L) (b : StalkCoordinates L) (x : Pt π F)
    (w : HeightOneSpectrum (𝓞 F)) (a : F) : ℤ :=
  Classical.epsilon (IsOrder m b x w a)

/-- The absolute logarithmic height formula from finite orders and archimedean norms. -/
def formula (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (x : Pt π F) (a : F) : ℝ :=
  ((∑ᶠ w, logAbsoluteNorm w * ord m b x w a) -
    (∑ w : InfinitePlace F, w.mult *
      Real.log (H.scale (Spec.map (CommRingCat.ofHom w.embedding) ≫ x.val) * ‖w.embedding a‖))) /
    Module.finrank ℚ F

attribute [local instance] FieldOfDefinition.num

/-- An absolute logarithmic Weil height is given by the model formula up to bounded error. -/
def Weil (L : X.Modules) (h : AlgPt π → ℝ) : Prop :=
  ∃ (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (C : ℝ),
    ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |h x - formula m b H P.desc 1| ≤ C

/-- The truncated height inequality for points of bounded degree off a proper closed set. -/
def TruncatedHeightInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ Spec (.of K)) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          x.val (IsLocalRing.closedPoint _) ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C

end Arithmetic

/-! ### The exceptional locus -/

/-- A smooth projective birational resolution with simple normal crossings inverse boundary. -/
def Resolution (π : X ⟶ Spec (.of k)) (D : Set X) (f : Y ⟶ X) : Prop :=
  IsIntegral Y ∧ Smooth (f ≫ π) ∧ Projective (f ≫ π) ∧ Birat f ∧
    HasSimpleNormalCrossings (.vanishingIdeal (.closure (f ⁻¹' D)))

/-- The log canonical bundle on a resolution for the reduced inverse boundary. -/
def logK (π : X ⟶ Spec (.of k)) (D : Set X) (f : Y ⟶ X) : Y.Modules :=
  logCanonicalBundle (f ≫ π) (.vanishingIdeal (.closure (f ⁻¹' D)))

/-- Log general type means bigness of the log canonical bundle on a resolution. -/
def GeneralType (π : X ⟶ Spec (.of k)) (D : Set X) : Prop :=
  ∃ (V : Scheme.{0}) (f : V ⟶ X),
    Resolution π D f ∧ Big (f ≫ π) (logK π D f)

/-- An integral closed subscheme of positive dimension. -/
def IsPositiveDimensionalSubvariety (i : Y ⟶ X) : Prop :=
  IsIntegral Y ∧ IsClosedImmersion i ∧ 0 < topologicalKrullDim Y

/-- The boundary together with positive-dimensional subvarieties not of log general type. -/
def exceptionalUnion (π : X ⟶ Spec (.of k)) (D : Set X) : Set X :=
  D ∪ {x | ∃ (Y : Scheme.{0}) (i : Y ⟶ X),
    IsPositiveDimensionalSubvariety i ∧ i ⁻¹' D ≠ Set.univ ∧
      ¬ GeneralType (i ≫ π) (i ⁻¹' D) ∧ x ∈ Set.range i}

/-- The pair is of log general type after extension to the algebraic closure. -/
def Pair (π : X ⟶ Spec (.of k)) (D : Set X) : Prop :=
  let a := Spec.algebraMap k (AlgebraicClosure k)
  GeneralType (pullback.snd π a) (pullback.fst π a ⁻¹' D)

/-- The image of the geometric exceptional locus in the original scheme. -/
def exceptionalLocus (π : X ⟶ Spec (.of k)) (D : Set X) : Set X :=
  let a := Spec.algebraMap k (AlgebraicClosure k)
  pullback.fst π a '' exceptionalUnion (pullback.snd π a) (pullback.fst π a ⁻¹' D)

/-! ### Slope threshold -/

/-- Vanishing multiplicity of a section at `x`, measured by the length of the stalk cokernel. -/
def mult (L : X.Modules) (s : Γ(L, ⊤)) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x)
    ((L.presheaf.stalk x : Type) ⧸
      Submodule.span (X.presheaf.stalk x) {L.presheaf.germ ⊤ x trivial s})

/-- Total vanishing multiplicity of a section. -/
def zeros (L : X.Modules) (s : Γ(L, ⊤)) : ℕ :=
  ∑ᶠ x, (mult L s x).toNat

/-- The degree on a curve over an algebraically closed field, expressed as a difference of zero
counts. -/
def IsDegree (L : X.Modules) (d : ℤ) : Prop :=
  ∃ M, IsLine M ∧ ∃ (s : Γ(tensor L M, ⊤)) (t : Γ(M, ⊤)),
    s ≠ 0 ∧ t ≠ 0 ∧ d = (zeros (tensor L M) s : ℤ) - zeros M t

/-- Choice of a degree for a line bundle on a curve. -/
def degree (L : X.Modules) : ℤ := Classical.epsilon (IsDegree L)

/-- An integral closed curve in a scheme. -/
structure Curve (X : Scheme.{0}) where
  /-- The curve as a scheme. -/
  C : Scheme.{0}
  /-- The curve is integral. -/
  integral : IsIntegral C
  /-- The curve has dimension one. -/
  dim : topologicalKrullDim C = 1
  /-- The inclusion into the ambient scheme. -/
  i : C ⟶ X
  /-- The inclusion is a closed immersion. -/
  closed : IsClosedImmersion i

/-- The numerical class of a line bundle, as its degrees on integral closed curves. -/
def numClass (L : X.Modules) (c : Curve X) : ℝ := degree ((Scheme.Modules.pullback c.i).obj L)

/-- The real span of numerical classes of line bundles. -/
def numericalSpace (X : Scheme.{0}) : Submodule ℝ (Curve X → ℝ) :=
  Submodule.span ℝ (numClass '' {L | IsLine L})

/-- The pseudoeffective cone, namely the closure of the nonnegative span of effective divisor
classes. -/
def pseudoeff (X : Scheme.{0}) : Set (Curve X → ℝ) :=
  closure (Submodule.span ℝ≥0
    (numClass '' {L : X.Modules | ∃ D, IsEffectiveCartier D ∧ LineOf D L}) : Set (Curve X → ℝ))

/-- Nonnegative slopes for which the difference of numerical classes is pseudoeffective. -/
def slopes (L H : X.Modules) : Set ℝ :=
  {t | 0 ≤ t ∧ numClass L - t • numClass H ∈ pseudoeff X}

/-- A positive-dimensional subvariety not contained in the exceptional union. -/
def Tested (π : X ⟶ Spec (.of k)) (D : Set X) (i : Y ⟶ X) : Prop :=
  IsPositiveDimensionalSubvariety i ∧ i ⁻¹' exceptionalUnion π D ≠ Set.univ

/-- The slope sets on resolutions of all tested subvarieties. -/
def samples (π : X ⟶ Spec (.of k)) (D : Set X) (H : X.Modules) : Set (Set ℝ) :=
  {S | ∃ (Y : Scheme.{0}) (i : Y ⟶ X), Tested π D i ∧
    ∃ (V : Scheme.{0}) (f : V ⟶ Y), Resolution (i ≫ π) (i ⁻¹' D) f ∧
      S = slopes (logK (i ≫ π) (i ⁻¹' D) f) ((Scheme.Modules.pullback (f ≫ i)).obj H)}

/-- The infimum of the supremal slopes tested after extension to the algebraic closure. -/
def slopeThreshold (π : X ⟶ Spec (.of k)) (D : Set X) (H : X.Modules) : ℝ :=
  let a := Spec.algebraMap k (AlgebraicClosure k)
  let p := pullback.fst π a
  sInf (sSup '' samples (pullback.snd π a) (p ⁻¹' D) ((Scheme.Modules.pullback p).obj H))

/-! ### Height bounds and finiteness on the geometric open -/

attribute [local instance] FieldOfDefinition.num

/-- The bounded-degree height inequality for a positive slope below the threshold. -/
def HeightBoundOnOpen : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ Spec (.of K))
    (_ : Projective π) [GeometricallyIntegral π] (_ : 0 < topologicalKrullDim X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    (H : X.Modules) (_ : IsLine H) (_ : Ample H)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r)
    (c : ℝ) (_ : 0 < c) (_ : c < slopeThreshold π D H)
    (h_H : AlgPt π → ℝ) (_ : Weil H h_H),
    ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
      x.val (IsLocalRing.closedPoint _) ∉ exceptionalLocus π D → Module.finrank K P.F ≤ r →
      c * h_H x ≤ normalizedLogDiscriminant P.F + count M D P.desc + C

/-- Base change of a section of a morphism. -/
def sectionBC {T : Scheme.{0}} {f : X ⟶ Y} (s : SplitEpi f) (a : T ⟶ Y) :
    T ⟶ pullback f a :=
  pullback.lift (a ≫ s.section_) (𝟙 T) (by simp [Category.assoc, s.id])

/-- Strong Bombieri–Lang finiteness for points and for integral sections on the geometric open. -/
def StrongBombieriLang : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (_ : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ Spec (.of K)) [GeometricallyIntegral π] (_ : Projective π)
    (D : Set X) (hD : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    {K' : Type} [Field K'] [Algebra K K'] (_ : (⊤ : IntermediateField K K').FG),
    let good := (exceptionalLocus π D)ᶜ
    let incl := Spec.algebraMap K K'
    (D = ∅ → Set.Finite {x : Spec (.of K') ⟶ X | x ≫ π = incl ∧ Set.range x ⊆ good}) ∧
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A K'] [IsFractionRing A K']
      {M : Scheme.{0}} (m : M ⟶ Spec (.of A))
      [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m],
      let generic := Spec.algebraMap A K'
      let W : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
      ∀ (e : pullback m generic ≅ pullback (W.ι ≫ π) incl),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ →
        Set.Finite {s : SplitEpi m |
          Set.range (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ⊆ good}

/-! ### Geometric and arithmetic setup -/

/-- Properties of normal crossings divisors and their log canonical bundles on smooth proper
integral varieties in characteristic zero. -/
structure LogFacts (π : X ⟶ Spec (.of k)) : Prop where
  /-- Simple normal crossings imply normal crossings. -/
  snc (D : X.IdealSheafData) : HasSimpleNormalCrossings D → HasNormalCrossings D
  /-- The empty divisor has simple normal crossings. -/
  empty : HasSimpleNormalCrossings (X := X) (.vanishingIdeal (.closure ∅))
  /-- The log canonical bundle of the empty divisor is a canonical bundle. -/
  empty_log (L : X.Modules) (h : Canonical π L) :
    Nonempty (logCanonicalBundle π (.vanishingIdeal (.closure ∅)) ≅ L)
  /-- A normal crossings divisor is reduced, effective Cartier, and determined by its support. -/
  divisor (D : X.IdealSheafData) : HasNormalCrossings D →
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧
      D = .vanishingIdeal (.closure (D.support : Set X))
  /-- Normal crossings can be checked after base change to the algebraic closure. -/
  geometric (D : X.IdealSheafData) :
    HasNormalCrossings D ↔
      HasNormalCrossings (D.comap (pullback.fst π (Spec.algebraMap k (AlgebraicClosure k))))
  /-- For a normal crossings divisor, the chosen log canonical bundle is a line bundle and is
  unique up to isomorphism. -/
  canonical (D : X.IdealSheafData) (hD : HasNormalCrossings D) :
    IsLine (logCanonicalBundle π D) ∧
    ∀ L, IsLogCanonicalBundle π D L ↔ Nonempty (logCanonicalBundle π D ≅ L)

section Arithmetic

variable [NumberField k]

/-- Existence, uniqueness, and finiteness properties of reduction in a counting model. -/
structure Reduces {π : X ⟶ Spec (.of k)} (M : CountingModel π)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) : Prop where
  /-- At a good prime the point extends uniquely over the valuation ring. -/
  reduction (w : HeightOneSpectrum (𝓞 F)) (hw : Good M w) :
    ∃! y : Spec (.of (w.valuation F).valuationSubring) ⟶ M.Y,
      Spec.map (CommRingCat.ofHom (w.valuation F).valuationSubring.subtype) ≫ y = x.val ≫ M.j
  /-- A point off a closed boundary meets it modulo only finitely many good primes. -/
  finite (D : Set X) (h : IsClosed D) (hx : x.val (IsLocalRing.closedPoint F) ∉ D) :
    {w | Hit M D x w}.Finite

/-- Local orders, the model lattice, and archimedean independence of the representative
embedding. -/
structure OrderFacts {π : X ⟶ Spec (.of k)} {L : X.Modules}
    (m : Model π L) (b : StalkCoordinates L)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) : Prop where
  /-- The point extends uniquely over each completed valuation ring. -/
  extendsOne (w : HeightOneSpectrum (𝓞 F)) : ∃! y, Extends m x w y
  /-- The chosen order is the unique order of a nonzero vector. -/
  order (a : F) (ha : a ≠ 0) (w : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    IsOrder m b x w a n ↔ ord m b x w a = n
  /-- The orders of a nonzero vector vanish at all but finitely many primes. -/
  finite (a : F) (ha : a ≠ 0) : Function.HasFiniteSupport fun w => ord m b x w a
  /-- A lattice generator identifies model section values with their generic values. A nonzero
  fibre vector is a unit times this generator times a uniformizer to its order. -/
  lattice (w : HeightOneSpectrum (𝓞 F)) (y : Spec (.of (w.adicCompletionIntegers F)) ⟶ m.Y)
      (hy : Extends m x w y) (c : StalkCoordinates m.ext) :
    ∃ z : w.adicCompletion F, z ≠ 0 ∧
      (∀ U (h : y (IsLocalRing.closedPoint _) ∈ U) (s : Γ(m.ext, U)),
        ∃ hx, z * ((value c s y h : w.adicCompletionIntegers F) : w.adicCompletion F) =
          algebraMap F (w.adicCompletion F) (value b (restrictSection m s) x.val hx)) ∧
      ∀ a : F, a ≠ 0 → ∀ t : w.adicCompletion F,
        (Valued.v : Valuation (w.adicCompletion F) (WithZero (Multiplicative ℤ))) t =
          WithZero.exp (-1) →
        ∃ u : w.adicCompletionIntegers F, IsUnit u ∧
          algebraMap F (w.adicCompletion F) a = t ^ ord m b x w a * (z * u)
  /-- The archimedean norm does not depend on the embedding chosen to represent the place. -/
  infinity (H : Hermitian π b) (w : InfinitePlace F)
      (σ : F →+* ℂ) (h : InfinitePlace.mk σ = w) (a : F) :
    H.scale (Spec.map (CommRingCat.ofHom w.embedding) ≫ x.val) * ‖w.embedding a‖ =
      H.scale (Spec.map (CommRingCat.ofHom σ) ≫ x.val) * ‖σ a‖

/-- Existence and bounded-error uniqueness properties for absolute logarithmic Weil heights. -/
structure WeilFacts (π : X ⟶ Spec (.of k)) (L : X.Modules) : Prop where
  /-- The line bundle has an integral flat model. -/
  model : ∃ m : Model π L, IsIntegral m.Y ∧ Flat m.base
  /-- A Hermitian metric exists for the chosen stalk coordinates. -/
  hermitian (b : StalkCoordinates L) : Nonempty (Hermitian π b)
  /-- Orders with respect to the model have the local properties. -/
  orders (m : Model π L) (b : StalkCoordinates L)
      {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) :
    OrderFacts m b x
  /-- The exact formula is independent of the field and the nonzero fibre vector. -/
  exactHeight (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) :
    ∃ f : X → ℝ, ∀ {F : Type} [Field F] [NumberField F] [Algebra k F]
      (x : Pt π F) (a : F), a ≠ 0 → formula m b H x a = f (x.val (IsLocalRing.closedPoint F))
  /-- A Weil height function exists for the line bundle. -/
  height : ∃ f : AlgPt π → ℝ, Weil L f
  /-- Any two Weil heights for the line bundle differ by a bounded function. -/
  bounded (f g : AlgPt π → ℝ) : Weil L f → Weil L g → ∃ C : ℝ, ∀ x, |f x - g x| ≤ C
  /-- A Weil height for one line bundle is also a Weil height for any isomorphic line bundle. -/
  iso (M : X.Modules) (e : L ≅ M) (f : AlgPt π → ℝ) : Weil L f → Weil M f

/-- Arithmetic properties of integral proper varieties over number fields. -/
structure ArithmeticFacts (π : X ⟶ Spec (.of k)) : Prop where
  /-- An algebraic point has a unique minimal field of definition with a descended point. -/
  pointField (x : AlgPt π) : Nonempty (FieldOfDefinition x) ∧ Subsingleton (FieldOfDefinition x)
  /-- Descent to the field of definition preserves the underlying point of the scheme. -/
  supp_desc (x : AlgPt π) (P : FieldOfDefinition x) :
    P.desc.val (IsLocalRing.closedPoint P.F) = x.val (IsLocalRing.closedPoint (AlgebraicClosure k))
  /-- Integral flat counting models exist for each prescribed finite set of primes. -/
  model (S₀ : Finset (HeightOneSpectrum (𝓞 k))) :
    ∃ M : CountingModel π, M.S₀ = S₀ ∧ IsIntegral M.Y ∧ Flat M.model
  /-- Points have the expected reduction properties in any counting model. -/
  reduces (M : CountingModel π)
      {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) : Reduces M x
  /-- Off the boundary, changing the counting model changes the count by a bounded amount. -/
  changeCount (M N : CountingModel π) (D : Set X) (h : IsClosed D) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] [Algebra k F]
      (x : Pt π F), x.val (IsLocalRing.closedPoint F) ∉ D → |count M D x - count N D x| ≤ C
  /-- Each line bundle has the stated Weil height properties. -/
  weil (L : X.Modules) (h : IsLine L) : WeilFacts π L

end Arithmetic

/-- Finiteness of vanishing multiplicities and the degree rules for line bundles on curves. -/
structure CurveFacts (X : Scheme.{0}) : Prop where
  /-- The nonzero multiplicities of a nonzero section are finite and occur at finitely many closed
  points. -/
  finite (L : X.Modules) (h : IsLine L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    (∀ x, mult L s x < ⊤) ∧ (Function.support (mult L s)).Finite ∧
      (∀ x, mult L s x ≠ 0 → IsClosed {x})
  /-- The chosen degree characterizes the degree relation. -/
  degree_iff (L : X.Modules) (h : IsLine L) (d : ℤ) : IsDegree L d ↔ degree L = d
  /-- A nonzero section computes the degree by its total vanishing multiplicity. -/
  section_deg (L : X.Modules) (h : IsLine L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    degree L = zeros L s
  /-- Degrees add under tensor product. -/
  tensor_deg (L M : X.Modules) (h : IsLine L) (h' : IsLine M) :
    degree (tensor L M) = degree L + degree M
  /-- The degree is invariant under line bundle isomorphisms. -/
  iso (L M : X.Modules) (h : IsLine L) (e : L ≅ M) : degree L = degree M

/-- Numerical class properties for integral projective varieties over algebraically closed fields
of characteristic zero. -/
structure NumericalFacts (X : Scheme.{0}) : Prop where
  /-- The degree rules hold in dimension one. -/
  curve : topologicalKrullDim X = 1 → CurveFacts X
  /-- The degree on a curve embedded in the scheme depends only on its image. -/
  curves (L : X.Modules) (h : IsLine L) (a b : Curve X)
      (eq : Set.range a.i = Set.range b.i) :
    numClass L a = numClass L b
  /-- Numerical classes add under tensor product. -/
  num (L M : X.Modules) (h : IsLine L) (h' : IsLine M) :
    numClass (tensor L M) = numClass L + numClass M
  /-- The numerical class is invariant under line bundle isomorphisms. -/
  iso (L M : X.Modules) (h : IsLine L) (e : L ≅ M) :
    numClass L = numClass M
  /-- The span of numerical classes is finite dimensional. -/
  finite_dim : FiniteDimensional ℝ (numericalSpace X)

/-- Positivity, existence of actual bounds, and resolution independence for the slope threshold. -/
structure InfSupFacts (π : X ⟶ Spec (.of k)) (D : Set X) (H : X.Modules) (t : ℝ) : Prop where
  /-- The threshold is positive. -/
  pos : 0 < t
  /-- The threshold is a genuine infimum of the supremal slopes. -/
  genuine_inf : IsGLB (sSup '' samples π D H) t
  /-- Each sampled set has a genuine supremum. -/
  genuine_sup (S : Set ℝ) (h : S ∈ samples π D H) : IsLUB S (sSup S)
  /-- The supremal slope on a tested subvariety does not depend on its resolution. -/
  independent {Y : Scheme.{0}} (i : Y ⟶ X) (hi : Tested π D i)
      {V V' : Scheme.{0}}
      (f : V ⟶ Y) (hf : Resolution (i ≫ π) (i ⁻¹' D) f)
      (g : V' ⟶ Y) (hg : Resolution (i ≫ π) (i ⁻¹' D) g) :
    sSup (slopes (logK (i ≫ π) (i ⁻¹' D) f) ((Scheme.Modules.pullback (f ≫ i)).obj H)) =
    sSup (slopes (logK (i ≫ π) (i ⁻¹' D) g) ((Scheme.Modules.pullback (g ≫ i)).obj H))

/-- Proper closedness and geometric compatibility of the exceptional locus, and the slope
threshold properties for a pair of log general type. -/
structure PairFacts (π : X ⟶ Spec (.of k)) (D : Set X) : Prop where
  /-- The exceptional locus is closed. -/
  closed : IsClosed (exceptionalLocus π D)
  /-- The exceptional locus is proper. -/
  ne_univ : exceptionalLocus π D ≠ Set.univ
  /-- The exceptional locus contains the boundary. -/
  subset : D ⊆ exceptionalLocus π D
  /-- The exceptional locus pulls back to the exceptional union over an algebraically closed
  extension. -/
  geometric {K : Type} [Field K] [IsAlgClosed K]
      {Y : Scheme.{0}} {p : Y ⟶ Spec (.of K)} {q : Y ⟶ X}
      {i : Spec (.of K) ⟶ Spec (.of k)} (h : IsPullback q p π i) :
    q ⁻¹' exceptionalLocus π D = exceptionalUnion p (q ⁻¹' D)
  /-- A positive-dimensional pair and an ample line bundle have a valid geometric threshold. -/
  tau_valid (H : X.Modules) (h : IsLine H) (h' : Ample H)
      (hdim : 0 < topologicalKrullDim X) :
    let a := Spec.algebraMap k (AlgebraicClosure k)
    let p := pullback.fst π a
    InfSupFacts (pullback.snd π a) (p ⁻¹' D) ((Scheme.Modules.pullback p).obj H)
      (slopeThreshold π D H)

/-- Properties of log general type and the slope threshold for geometrically integral projective
varieties in characteristic zero with a proper closed boundary. -/
structure GeometricFacts (π : X ⟶ Spec (.of k)) (D : Set X) : Prop where
  /-- Log general type can be checked on any resolution. -/
  independent {V : Scheme.{0}} (f : V ⟶ X) (h : Resolution π D f) :
    GeneralType π D ↔ Big (f ≫ π) (logK π D f)
  /-- Log general type can be checked after passing to the algebraic closure. -/
  pair_iff : Pair π D ↔ GeneralType π D
  /-- Geometric log general type is invariant under field extension. -/
  baseChange {K : Type} [Field K]
      {Y : Scheme.{0}} {p : Y ⟶ Spec (.of K)} {q : Y ⟶ X}
      {i : Spec (.of K) ⟶ Spec (.of k)} (h : IsPullback q p π i) :
    Pair p (q ⁻¹' D) ↔ Pair π D
  /-- The slope threshold is invariant under isomorphism of the reference line bundle. -/
  tau_iso (H H' : X.Modules) (h : IsLine H) (e : H ≅ H') :
    slopeThreshold π D H = slopeThreshold π D H'
  /-- A pair of log general type has the exceptional locus and threshold properties. -/
  pair : Pair π D → PairFacts π D

/-- Line bundle operations, local frames, and the relation with effective Cartier divisors. -/
structure LineFacts (X : Scheme.{0}) : Prop where
  /-- A line bundle admits stalk coordinates. -/
  coords (L : X.Modules) (h : IsLine L) : Nonempty (StalkCoordinates L)
  /-- A line bundle has a generating section on a neighborhood of each point. -/
  frame (L : X.Modules) (h : IsLine L) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(L, U)), ∀ y hy, Generates L s y hy
  /-- Being a line bundle is invariant under isomorphism. -/
  iso (L M : X.Modules) (e : L ≅ M) (h : IsLine L) : IsLine M
  /-- A pullback of a line bundle is a line bundle. -/
  pull {Y : Scheme.{0}} (f : Y ⟶ X) (L : X.Modules) (h : IsLine L) :
    IsLine ((Scheme.Modules.pullback f).obj L)
  /-- A tensor product of line bundles is a line bundle. -/
  tensor_line (L M : X.Modules) (h : IsLine L) (h' : IsLine M) :
    IsLine (tensor L M)
  /-- Each tensor power of a line bundle is a line bundle. -/
  powers (L : X.Modules) (h : IsLine L) (n : ℕ) :
    IsLine (tensorPow L n)
  /-- An effective Cartier divisor determines a line bundle up to isomorphism. -/
  divisor (D : X.IdealSheafData) (h : IsEffectiveCartier D) :
    ∃ L, ∀ M, LineOf D M ↔ Nonempty (L ≅ M)
  /-- The stalk ideal detects the support and is the kernel of the closed subscheme stalk map. -/
  ideal (I : X.IdealSheafData) :
    (∀ x, x ∉ I.support ↔ idealAt I x = ⊤) ∧
      ∀ y, idealAt I (I.subschemeι y) = RingHom.ker (I.subschemeι.stalkMap y).hom

open scoped TensorProduct

/-- Fibre coordinates associated to stalk coordinates at a local-ring-valued point. -/
structure FibreFacts {L : X.Modules} (b : StalkCoordinates L)
    {R : Type} [CommRing R] [IsLocalRing R] (x : Spec (.of R) ⟶ X) : Prop where
  /-- The stalk trivialization induces the described linear trivialization of the fibre. -/
  coordinates :
    let x₀ := x (IsLocalRing.closedPoint R)
    letI := (Scheme.stalkClosedPointTo x).hom.toAlgebra
    ∃ f : R ⊗[X.presheaf.stalk x₀] (L.presheaf.stalk x₀ : Type) ≃ₗ[R] R,
      ∀ r a, f (r ⊗ₜ a) = r * Scheme.stalkClosedPointTo x (b x₀ a)
  /-- A generating section gives a unit in fibre coordinates. -/
  unit {U : X.Opens} (s : Γ(L, U)) (h : x (IsLocalRing.closedPoint R) ∈ U) :
    Generates L s (x (IsLocalRing.closedPoint R)) h → IsUnit (value b s x h)
  /-- Fibre coordinates are compatible with morphisms of local rings. -/
  natural {T : Type} [CommRing T] [IsLocalRing T] (i : R →+* T) [IsLocalHom i]
      {U : X.Opens} (s : Γ(L, U)) (h : x (IsLocalRing.closedPoint R) ∈ U) :
    ∃ h', value b s (Spec.map (CommRingCat.ofHom i) ≫ x) h' = i (value b s x h)

/-- Dimension, finiteness of sections, and positivity properties for proper integral varieties in
characteristic zero. -/
structure VarietyFacts (π : X ⟶ Spec (.of k)) : Prop where
  /-- The scheme has finite dimension. -/
  dim : ∃ d : ℕ, topologicalKrullDim X = d
  /-- Global sections of a line bundle form a finite-dimensional space over the base field. -/
  finite (L : X.Modules) (h : IsLine L) :
    letI := Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
    FiniteDimensional k Γ(L, ⊤)
  /-- Bigness and ampleness are invariant under isomorphism. -/
  positivity (L M : X.Modules) (h : IsLine L) (e : L ≅ M) :
    (Big π L ↔ Big π M) ∧ (Ample L ↔ Ample M)
  /-- A smooth variety has the log divisor and bundle properties. -/
  log : Smooth π → LogFacts π

/-- Properties of projective varieties in characteristic zero. -/
structure ProjectiveFacts (π : X ⟶ Spec (.of k)) : Prop where
  /-- A projective variety is proper. -/
  proper : IsProper π
  /-- Projectivity over the variety is equivalent to projectivity over the base. -/
  relative {Y : Scheme.{0}} (f : Y ⟶ X) :
    Projective f ↔ Projective (f ≫ π)
  /-- A closed subscheme of a projective variety is projective. -/
  sub {Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] : Projective (i ≫ π)
  /-- The variety remains projective over the algebraic closure. -/
  geom_projective : Projective (pullback.snd π (Spec.algebraMap k (AlgebraicClosure k)))
  /-- The projection from the geometric variety is surjective. -/
  proj_surjective : Surjective (pullback.fst π (Spec.algebraMap k (AlgebraicClosure k)))
  /-- Geometric integrality is integrality after base change to the algebraic closure. -/
  integral_iff : GeometricallyIntegral π ↔
    IsIntegral (pullback π (Spec.algebraMap k (AlgebraicClosure k)))
  /-- Over an algebraically closed field, an integral variety is geometrically integral. -/
  alg_closed [IsAlgClosed k] [IsIntegral X] : GeometricallyIntegral π
  /-- A resolution exists that is an isomorphism on the smooth locus away from the boundary. -/
  resolution [IsIntegral X] (D : Set X) (h : IsClosed D) (h' : D ≠ Set.univ) :
    letI := proper
    ∃ (V : Scheme.{0}) (f : V ⟶ X), Resolution π D f ∧
      IsIso (f ∣_ (π.smoothLocus ⊓ ⟨_, h.isOpen_compl⟩))
  /-- Geometrically integral pairs have the log general type and exceptional locus properties. -/
  geometric [GeometricallyIntegral π] (D : Set X) (h : IsClosed D) (h' : D ≠ Set.univ) :
    GeometricFacts π D
  /-- Integral projective varieties over an algebraically closed field have the numerical class
  properties. -/
  numerical [IsAlgClosed k] [IsIntegral X] : NumericalFacts X

/-- The geometric and arithmetic setup accompanying the height inequalities and the strong
Bombieri–Lang proposition. -/
structure Setup : Prop where
  /-- Proper integral varieties in characteristic zero have the variety properties. -/
  variety {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [IsProper π] : VarietyFacts π
  /-- Proper integral varieties over number fields have the arithmetic properties. -/
  arithmetic {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [IsProper π] : ArithmeticFacts π
  /-- Projective varieties in characteristic zero have the projective properties. -/
  projective {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (π : X ⟶ Spec (.of k)) (h : Projective π) : ProjectiveFacts π
  /-- The line bundle properties hold on a scheme. -/
  line (X : Scheme.{0}) : LineFacts X
  /-- Fibre coordinates have the stated properties at local-ring-valued points. -/
  fibre {X : Scheme.{0}} {L : X.Modules} (b : StalkCoordinates L)
    {R : Type} [CommRing R] [IsLocalRing R] (x : Spec (.of R) ⟶ X) : FibreFacts b x
  /-- A closed irreducible subset is the image of an integral closed subscheme. -/
  subvariety {X : Scheme.{0}} {Z : Set X} (hz : IsClosed Z) (hi : IsIrreducible Z) :
    ∃ (Y : Scheme.{0}) (i : Y ⟶ X), IsIntegral Y ∧ IsClosedImmersion i ∧ Set.range i = Z
  /-- A resolution transports between integral closed subschemes with the same image. -/
  transport {k : Type} [Field k] [CharZero k] {X Y Y' V : Scheme.{0}}
      {π : X ⟶ Spec (.of k)} {D : Set X} (hD : IsClosed D)
      {i : Y ⟶ X} {j : Y' ⟶ X} [IsIntegral Y] [IsIntegral Y']
      [IsClosedImmersion i] [IsClosedImmersion j] (h : Set.range i = Set.range j)
      {f : V ⟶ Y} (hf : Resolution (i ≫ π) (i ⁻¹' D) f) :
    ∃ f' : V ⟶ Y', f' ≫ j = f ≫ i ∧ Resolution (j ≫ π) (j ⁻¹' D) f'
  /-- The residue field of a finite prime is finite, of cardinality the absolute ideal norm. -/
  residue {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    Finite (IsLocalRing.ResidueField (w.valuation F).valuationSubring) ∧
    w.asIdeal.absNorm = Nat.card (IsLocalRing.ResidueField (w.valuation F).valuationSubring)
  /-- The valuation ring in the number field is the localization at the prime. -/
  localization {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ _ : Algebra (𝓞 F) (w.valuation F).valuationSubring,
      IsScalarTower (𝓞 F) (w.valuation F).valuationSubring F ∧
      IsLocalization.AtPrime (w.valuation F).valuationSubring w.asIdeal
  /-- Every completed finite place admits a uniformizer for the normalized valuation. -/
  uniformizer {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ x : w.adicCompletion F,
      (Valued.v : Valuation (w.adicCompletion F) (WithZero (Multiplicative ℤ))) x =
        WithZero.exp (-1)
  /-- The real dimension of an archimedean completion is the multiplicity of the place. -/
  arch {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) :
    ∃ _ : NormedAlgebra ℝ w.Completion, Module.finrank ℝ w.Completion = w.mult
  /-- A point whose image lies in an open subscheme factors uniquely through it, over the base. -/
  points_open {S T X : Scheme.{0}} (π : X ⟶ S) (U : X.Opens) (i : T ⟶ S) :
    Set.BijOn (· ≫ U.ι)
      {x : T ⟶ U.toScheme | x ≫ U.ι ≫ π = i}
      {x : T ⟶ X | x ≫ π = i ∧ Set.range x ⊆ U}
  /-- The generic point of a section, transported by a generic-fibre identification, lies over
  the given base point. -/
  generic_point {S T X A M : Scheme.{0}} (π : X ⟶ S) (W : X.Opens)
      (i : T ⟶ S) (m : M ⟶ A) (generic : T ⟶ A)
      (e : pullback m generic ≅ pullback (W.ι ≫ π) i)
      (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (s : SplitEpi m) :
    (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ≫ π = i

end AbcDConjecture.Vojta
