/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusExtraction
public import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.PolynomialExtension
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.GrowthBounds
import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Probes at a Frobenius scale

Bounded probes are linear forms on internal elements, with scalars acting by `q`-th powers, that
send internal boxes to finite-dimensional subspaces.

Standard polynomials embed compatibly into the internal polynomial rings.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.Growth

open Filter MvPolynomial

section Standard
variable {I : Type} {u : Ultrafilter I}
  {R : Type} [CommRing R] {S : I → Type} [∀ i, CommRing (S i)] {σ : Type}

/-- Map of standard polynomials to internal ones (inclusion if `e` injective). -/
def standard (σ : Type) (e : R →+* Ultrafield u S) :
    MvPolynomial σ R →+* InternalPolynomial σ u S :=
  (bd σ u S (fun _ => 1)).subtype.comp (polyMap σ e (fun _ => 1))

variable {e : R →+* Ultrafield u S}

theorem Rep.standard_C (σ : Type) {a : R} {as : ∀ i, S i} (h : Rep (e a) as) :
    Rep (standard σ e (C a)) (fun i => C (as i)) :=
  h.polyMap_C σ

theorem rep_standard_X (e : R →+* Ultrafield u S) (s : σ) :
    Rep (standard σ e (X s)) (fun _ => X s) :=
  (rep_polyMap_X e (fun _ => 1) s).congr (by simp)

theorem standard_deg (e : R →+* Ultrafield u S) (p : MvPolynomial σ R) :
    ∃ d, ∀ᶠ i in u, totalDegree ((standard σ e p).rep i) ≤ d := by
  have : ∃ d, DegLe (fun _ => 1) (standard σ e p) d :=
    (polyMap σ e (fun _ => 1) p).property
  simpa only [DegLe, mul_one] using this

theorem ic_standard (e : R →+* Ultrafield u S) (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    ic (fun _ => d) (standard σ e p) = e (p.coeff d) := by
  classical
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    have h := Rep.rep (e a)
    rw [coeff_C]
    split
    · rw [((h.standard_C σ).ic _).eq_iff h]
      simp_all
    · rw [map_zero, ((h.standard_C σ).ic _).eq_iff Rep.zero]
      simp_all [coeff_C]
  | add p p' ih ih' =>
    rw [map_add, ic_add, ih, ih']
    simp
  | mul_X p s ih =>
    have h := Rep.rep (standard σ e p)
    rw [mul_comm, map_mul, coeff_X_mul']
    split
    · rw [← ih, (((rep_standard_X e s).mul h).ic _).eq_iff (h.ic _)]
      simp_all [coeff_X_mul']
    · rw [map_zero, (((rep_standard_X e s).mul h).ic _).eq_iff Rep.zero]
      simp_all [coeff_X_mul']

theorem standard_injective (he : Function.Injective e) :
    Function.Injective (standard σ e) := by
  intro p p' h
  apply MvPolynomial.ext
  intro d
  apply he
  rw [← ic_standard, ← ic_standard, h]

variable {T : I → Type} [∀ i, CommRing (T i)]

/-- Standard polynomials sent through an internal ring map. -/
theorem standard_comp (e : R →+* Ultrafield u S)
    (g : ∀ i, MvPolynomial σ (S i) →+* T i) :
    (Ultrafield.map g).comp (standard σ e) =
      eval₂Hom ((Ultrafield.map (fun i => (g i).comp C)).comp e)
        (fun s => Ultrafield.mk (fun i => g i (X s))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, eval₂Hom_C, RingHom.comp_apply]
    have h := Rep.rep (e a)
    rw [((h.standard_C σ).map g).eq_iff (h.map _)]
    exact .of_forall fun _ => rfl
  · intro s
    rw [RingHom.comp_apply, eval₂Hom_X']
    exact Eq.symm ((rep_standard_X e s).map g)

theorem ultra_map_injective {g : ∀ i, S i →+* T i} (hg : ∀ i, Function.Injective (g i)) :
    Function.Injective (Ultrafield.map (u := u) g) := by
  intro x y
  have hx := Rep.rep x
  have hy := Rep.rep y
  rw [(hx.map g).eq_iff (hy.map g), hx.eq_iff hy]
  exact fun h => h.mono fun i hi => hg i hi

end Standard

variable {k : Type} [Field k]

/-- The Frobenius scale associated to the `m`-th power. -/
def q (U : UltraDatum k) (m : ℕ) (i : U.I) := U.p i ^ m

theorem q_pos (U : UltraDatum k) (m : ℕ) (i : U.I) : 0 < q U m i :=
  pow_pos (U.prime i).out.pos _

variable {U : UltraDatum k}
section Frobenius

variable {R : Type} [CommRing R]
  {S : U.I → Type} [∀ i, CommRing (S i)] [charP : ∀ i, CharP (S i) (U.p i)]

/-- Frobenius-twisted scalar action. -/
def twist (e : R →+* Ultrafield U.u S) (m : ℕ) : R →+* Ultrafield U.u S :=
  (Ultrafield.map (fun i => iterateFrobenius (S i) (U.p i) m)).comp e

variable {e : R →+* Ultrafield U.u S}

theorem Rep.twisted (m : ℕ) {x : R} {xs : ∀ i, S i} (h : Rep (e x) xs) :
    Rep (twist e m x) (fun i => xs i ^ q U m i) :=
  h.map _

/-- Twisted action on controlled polynomials is the q-power of the
standard inclusion. -/
theorem comp_polyMap_twist (σ : Type) (e : R →+* Ultrafield U.u S) (m : ℕ) :
    (bd σ U.u S (q U m)).subtype.comp (polyMap σ (twist e m) (q U m)) =
      twist (charP := fun _ => inferInstance) (standard σ e) m := by
  let : ∀ i, CharP (MvPolynomial σ (S i)) (U.p i) := fun _ => inferInstance
  apply MvPolynomial.ringHom_ext
  · intro a
    have h := Rep.rep (e a)
    simp only [RingHom.comp_apply, Subring.coe_subtype]
    rw [((h.twisted m).polyMap_C σ).eq_iff ((h.standard_C σ).twisted m)]
    simp
  · intro s
    simp only [RingHom.comp_apply, Subring.coe_subtype]
    rw [(rep_polyMap_X ..).eq_iff ((rep_standard_X e s).twisted m)]
    simp

theorem Rep.polyMap_twist {σ : Type} {p : MvPolynomial σ R} {ps : ∀ i, MvPolynomial σ (S i)}
    (h : Rep (standard σ e p) ps) (m : ℕ) :
    Rep (polyMap σ (twist e m) (q U m) p).val (fun i => ps i ^ q U m i) := by
  change Rep (((bd σ U.u S (q U m)).subtype.comp (polyMap σ (twist e m) (q U m))) p) _
  rw [comp_polyMap_twist]
  exact h.twisted (charP := fun _ => inferInstance) m

end Frobenius

variable {G : Type} [Field G] [Algebra k G]

theorem rep_red (E : ExtensionDatum U G) (g : G) :
    Rep (E.incl g) (fun i => E.red i g) :=
  E.mk_red g

/-- Internal box membership, with exponent n times the Frobenius scale. -/
def InBox (E : ExtensionDatum U G) (m : ℕ) (s : Finset G) (n : ℕ)
    (x : Ultrafield U.u E.G') : Prop :=
  ∀ᶠ i in U.u, x.rep i ∈ E.box s i ^ (n * q U m i)

variable {E : ExtensionDatum U G} {m n : ℕ} {s t : Finset G}
  {x : Ultrafield U.u E.G'}

theorem Rep.inBox {xs : ∀ i, E.G' i} (h : Rep x xs) :
    InBox E m s n x ↔ ∀ᶠ i in U.u, xs i ∈ E.box s i ^ (n * q U m i) := by
  apply eventually_congr
  exact (Ultrafield.mk_eq_iff.mp h).mono fun i hi => by rw [hi]

theorem InBox.twist_mul (hx : InBox E m s n x) (h : s ⊆ t) {g : G} (hg : g ∈ t) :
    InBox E m t (1 + n) (twist E.incl m g * x) := by
  apply (((rep_red E g).twisted m).mul (Rep.rep x)).inBox.mpr
  filter_upwards [hx] with i hi
  rw [add_mul, one_mul, pow_add]
  exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (E.red_mem_box _ hg) _)
    (E.box_pow_mono h _ le_rfl hi)

/-- Frobenius probes whose values on an internal box land in a standard,
finite-dimensional vector space. -/
def Bounded (E : ExtensionDatum U G) (m : ℕ) (P : Probes (twist E.incl m)) : Prop :=
  ∀ (s : Finset G) (n : ℕ), ∃ V : Submodule k G, V.FG ∧
    ∀ φ ∈ P.maps, ∀ x, InBox E m s n x → φ x ∈ V

/-- The reduction admits bounded probes at every Frobenius scale. -/
def HasProbes (E : ExtensionDatum U G) : Prop :=
  ∀ m : ℕ, ∃ P, Bounded E m P

end AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.Growth
