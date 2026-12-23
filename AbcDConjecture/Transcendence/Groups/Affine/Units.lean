/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Groups.Affine.Topology
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Principal charts and units

We describe principal open immersions in the preaffine model.
On such spaces one can clear denominators; they carry the expected
subspace topology. This applies in particular to `ℂˣ` and `GL`.

For `ℂˣ` we give an identification of coordinates with Laurent polynomials.
We also show a nowhere-zero regular function on `ℂˣ` has the form `c*x^n`.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Groups

open Set

variable {X Y : Type} [Preaffine X] [Preaffine Y]

/-- A principal chart has as coordinates those from the ambient
and the inverse of the function defining the principal open. -/
structure PrincipalChart (f : X → Y) (d : Y → ℂ) : Prop where
  regular_d : Regular d
  inducing : ZInducing (fun x => (f x, (d (f x))⁻¹))
  range : Set.range f = {y | d y ≠ 0}
  injective : Function.Injective f

namespace PrincipalChart

variable {f : X → Y} {d : Y → ℂ}

theorem regular (h : PrincipalChart f d) : Regular f := h.inducing.regular.fst

theorem ne_zero (h : PrincipalChart f d) (x : X) : d (f x) ≠ 0 :=
  show f x ∈ {y | d y ≠ 0} by rw [← h.range]; exact mem_range_self x

/-- Test on generators of the principal chart. -/
theorem coords_le (h : PrincipalChart f d) {A : Subalgebra ℂ (X → ℂ)}
    (h₁ : ∀ g ∈ coords Y, g ∘ f ∈ A)
    (h₂ : (fun x => (d (f x))⁻¹) ∈ A) :
    coords X ≤ A := by
  rw [h.inducing]
  refine Subalgebra.map_le.mpr (sup_le (Subalgebra.map_le.mpr fun _ hg => h₁ _ hg) ?_)
  refine Subalgebra.map_le.mpr (Algebra.adjoin_le ?_)
  rintro _ rfl
  exact h₂

/-- Clear denominators on a principal chart. -/
theorem exists_mul_pow (h : PrincipalChart f d) {g : X → ℂ} (hg : Regular g) :
    ∃ (p : Y → ℂ) (n : ℕ), Regular p ∧ ∀ x, g x * d (f x) ^ n = p (f x) := by
  let A : Subalgebra ℂ (X → ℂ) :=
    { carrier := {g | ∃ (p : Y → ℂ) (n : ℕ), Regular p ∧ ∀ x, g x * d (f x) ^ n = p (f x)}
      algebraMap_mem' := fun c => ⟨_, 0, regular_const (y := c), by
        intro x
        rw [pow_zero, mul_one]
        rfl⟩
      add_mem' := by
        rintro a b ⟨p, n, hp, he⟩ ⟨q, m, hq, he'⟩
        refine ⟨_, n+m, (hp.mul (h.regular_d.pow m)).add (hq.mul (h.regular_d.pow n)), ?_⟩
        intro x
        rw [Pi.add_apply, ← he, ← he', pow_add]
        ring
      mul_mem' := by
        rintro a b ⟨p, n, hp, he⟩ ⟨q, m, hq, he'⟩
        refine ⟨_, n+m, hp.mul hq, ?_⟩
        intro x
        rw [Pi.mul_apply, ← he, ← he', pow_add]
        ring }
  refine h.coords_le (A := A) ?_ ?_ hg.mem_coords
  · exact fun a ha => ⟨a, 0, regular_iff.mpr ha, by simp⟩
  · exact ⟨_, 1, regular_const (y := 1), fun x => by rw [pow_one, inv_mul_cancel₀ (h.ne_zero x)]⟩

end PrincipalChart

/-- Standard realization of the principal chart of a regular function. -/
def rabinowitsch (d : Y → ℂ) : Set (Y × ℂ) := {p | d p.1 * p.2 = 1}

theorem Regular.zClosed_rabinowitsch {d : Y → ℂ} (hd : Regular d) :
    ZClosed (rabinowitsch d) :=
  ((hd.comp regular_fst).mul regular_snd).zClosed_eq regular_const

theorem Regular.principalChart {d : Y → ℂ} (hd : Regular d) :
    PrincipalChart (fun x : rabinowitsch d => x.val.1) d := by
  have h (x : rabinowitsch d) : (d x.val.1)⁻¹ = x.val.2 :=
    inv_eq_of_mul_eq_one_right x.prop
  refine ⟨hd, ?_, Set.ext fun y => ?_, ?_⟩
  · simp_rw [h]
    exact zInducing_subtype_val
  · constructor
    · rintro ⟨x, rfl⟩
      exact left_ne_zero_of_mul (ne_zero_of_eq_one x.prop)
    · exact fun hy => ⟨⟨(y, (d y)⁻¹), mul_inv_cancel₀ hy⟩, rfl⟩
  · exact fun x y e => Subtype.ext (Prod.ext e (by rw [← h, ← h, e]))

theorem PrincipalChart.range_pair {d : Y → ℂ} {f : X → Y}
    (h : PrincipalChart f d) :
    Set.range (fun x => (f x, (d (f x))⁻¹)) = rabinowitsch d := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact mul_inv_cancel₀ (h.ne_zero x)
  · rcases p with ⟨y, z⟩
    intro hp
    obtain ⟨x, rfl⟩ : y ∈ Set.range f := by
      rw [h.range]
      exact left_ne_zero_of_mul (ne_zero_of_eq_one hp)
    exact ⟨x, Prod.ext rfl (inv_eq_of_mul_eq_one_right hp)⟩

theorem PrincipalChart.affine [Affine Y] {d : Y → ℂ} {f : X → Y}
    (h : PrincipalChart f d) : Affine X :=
  h.inducing.affine (fun _ _ e => h.injective (congrArg Prod.fst e))
    (by rw [h.range_pair]; exact h.regular_d.zClosed_rabinowitsch)

/-! ## Units and general linear groups -/

theorem principalChart_units : PrincipalChart (Units.val : ℂˣ → ℂ) id := by
  refine ⟨regular_id, ?_, Set.ext fun x => isUnit_iff_ne_zero, Units.val_injective⟩
  simpa only [id_eq, Units.val_inv_eq_inv_val] using (zInducing_units (Y := ℂ))

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ## Coordinates of Gm -/

theorem Regular.exists_polynomial_units {f : ℂˣ → ℂ} (hf : Regular f) :
    ∃ (p : Polynomial ℂ) (n : ℕ), ∀ x : ℂˣ, f x * x.val ^ n = p.eval x.val := by
  obtain ⟨g, n, hg, h⟩ := principalChart_units.exists_mul_pow hf
  obtain ⟨p, hp⟩ := regular_complex_iff.mp hg
  exact ⟨p, n, fun x => (h x).trans (hp _).symm⟩

open LaurentPolynomial

/-- Evaluation of a Laurent polynomial. -/
def laurentEval (x : ℂˣ) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ where
  __ := eval₂ (.id _) x
  commutes' c := by
    rw [← C_eq_algebraMap]
    exact eval₂_C (.id _) _ _

@[simp] theorem laurentEval_C (x : ℂˣ) (c : ℂ) : laurentEval x (C c) = c :=
  eval₂_C _ _ _

@[simp] theorem laurentEval_T (x : ℂˣ) (k : ℤ) :
    laurentEval x (T k) = x.val ^ k :=
  (eval₂_T _ _ _).trans (Units.val_zpow_eq_zpow_val x k)

@[simp] theorem laurentEval_toLaurent (x : ℂˣ) (p : Polynomial ℂ) :
    laurentEval x (Polynomial.toLaurent p) = p.eval x.val :=
  eval₂_toLaurent _ _ _

@[fun_prop] theorem Regular.laurentEval {f : X → ℂˣ} (hf : Regular f)
    (p : LaurentPolynomial ℂ) :
    Regular (fun x => laurentEval (f x) p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T k c =>
    simp only [map_mul, laurentEval_C, laurentEval_T, ← Units.val_zpow_eq_zpow_val]
    exact regular_const.mul (hf.zpow k).units_val

theorem regular_units_complex_iff {f : ℂˣ → ℂ} :
    Regular f ↔ ∃ p : LaurentPolynomial ℂ, ∀ x, laurentEval x p = f x := by
  constructor
  · intro hf
    obtain ⟨p, n, hp⟩ := hf.exists_polynomial_units
    refine ⟨Polynomial.toLaurent p * T (-(n : ℤ)), fun x => ?_⟩
    rw [map_mul, laurentEval_toLaurent, laurentEval_T, ← hp, zpow_neg, zpow_natCast,
      mul_inv_cancel_right₀ (pow_ne_zero _ x.ne_zero)]
  · rintro ⟨p, h⟩
    exact (regular_id.laurentEval p).congr h

theorem infinite_complex_units : Infinite ℂˣ := by
  rw [← infinite_range_iff Units.val_injective, principalChart_units.range]
  exact (finite_singleton (0 : ℂ)).infinite_compl

theorem laurent_eq_zero_of_forall_eval {p : LaurentPolynomial ℂ}
    (hp : ∀ x, laurentEval x p = 0) : p = 0 := by
  obtain ⟨n, q, h⟩ := exists_T_pow p
  have hq : q = 0 := by
    apply q.eq_zero_of_infinite_isRoot
    have := infinite_complex_units
    refine (infinite_range_of_injective (f := Units.val) Units.val_injective).mono ?_
    rintro _ ⟨x, rfl⟩
    change q.eval x.val = 0
    rw [← laurentEval_toLaurent x, h, map_mul, hp, zero_mul]
  apply (isUnit_T (R := ℂ) n).mul_right_cancel
  rw [← h, hq, map_zero, zero_mul]

/-- Coordinates of Gm are precisely Laurent polynomials. -/
def laurentEquivCoords : LaurentPolynomial ℂ ≃ₐ[ℂ] coords ℂˣ :=
  AlgEquiv.ofBijective
    ((AlgHom.pi laurentEval).codRestrict (coords ℂˣ) fun p =>
      (regular_id.laurentEval p).mem_coords)
    ⟨(injective_iff_map_eq_zero _).mpr fun _ h =>
      laurent_eq_zero_of_forall_eval (congrFun (congrArg Subtype.val h)),
      fun f => by
        obtain ⟨p, hp⟩ := regular_units_complex_iff.mp (regular_coord f)
        exact ⟨p, Subtype.ext (funext hp)⟩⟩

@[simp] theorem laurentEquivCoords_apply (p : LaurentPolynomial ℂ) (x : ℂˣ) :
    (laurentEquivCoords p).val x = laurentEval x p := rfl

@[simp] theorem laurentEval_equiv_symm (f : coords ℂˣ) (x : ℂˣ) :
    laurentEval x (laurentEquivCoords.symm f) = f.val x := by
  rw [← laurentEquivCoords_apply, AlgEquiv.apply_symm_apply]

/-! ## Localization property of principal charts -/

/-- The algebra structure along a regular map. -/
@[implicit_reducible] def Regular.pullAlgebra {f : X → Y} (hf : Regular f) :
    Algebra (coords Y) (coords X) :=
  hf.pull.toRingHom.toAlgebra

theorem Regular.pullAlgebra_tower {f : X → Y} (hf : Regular f) :
    letI := hf.pullAlgebra; IsScalarTower ℂ (coords Y) (coords X) := by
  let := hf.pullAlgebra
  exact IsScalarTower.of_algebraMap_eq fun c => (hf.pull.commutes c).symm

end AbcDConjecture.Transcendence.Groups
