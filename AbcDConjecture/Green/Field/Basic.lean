/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Perfect

/-!
# The global meromorphic field

`AbcDConjecture.Green.Mero` is the field of complex meromorphic functions modulo agreement
away from a closed discrete set. Orders and divisors are computed from any representative.

Adapted from Stefan Kebekus's Apache-2.0 ProjectVD at commit
`5606b50ee6348c502410a0526be26e0dac7a1bc2`: the germ field and representative API in
`VD/Field/GermField.lean` and `VD/Field/GermFieldAPI.lean`, codiscrete nontriviality
and vanishing arguments in `VD/Field/CodiscreteWithinNeBot.lean` and
`VD/Field/MeromorphicGermZero.lean`, and the global germ map in
`VD/AlgebraicDependence/GermCharacteristic.lean` (lines 48–71).
-/

@[expose] public section

open Filter Set Topology

namespace MeromorphicOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U : Set 𝕜} {f : 𝕜 → 𝕜}

/-- Functions meromorphic on `U`, as a subring of the ring of all functions `𝕜 → 𝕜`. -/
def subring (𝕜 : Type*) [NontriviallyNormedField 𝕜] (U : Set 𝕜) : Subring (𝕜 → 𝕜) where
  carrier := {f | MeromorphicOn f U}
  zero_mem' := const 0
  one_mem' := const 1
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg
  neg_mem' hf := hf.neg

@[simp]
theorem mem_subring_iff : f ∈ subring 𝕜 U ↔ MeromorphicOn f U := Iff.rfl

/--
Germs of meromorphic functions with respect to the filter `codiscreteWithin U`, as a subring of
the ring of all germs. If `U` is preconnected with at least two points, this ring is a field, see
`MeromorphicOn.GermRing.instField`.
-/
def germRing (𝕜 : Type*) [NontriviallyNormedField 𝕜] (U : Set 𝕜) :
    Subring (Germ (codiscreteWithin U) 𝕜) :=
  (subring 𝕜 U).map (Germ.coeRingHom _)

/-- Membership in `germRing 𝕜 U` means: the germ has a meromorphic representative. -/
theorem mem_germRing_iff {γ : Germ (codiscreteWithin U) 𝕜} :
    γ ∈ germRing 𝕜 U ↔ ∃ f : 𝕜 → 𝕜, MeromorphicOn f U ∧ (f : Germ (codiscreteWithin U) 𝕜) = γ :=
  ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h⟩, fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h⟩⟩

/-- The germ of a meromorphic function lies in `germRing 𝕜 U`. -/
theorem coe_mem_germRing (hf : MeromorphicOn f U) :
    (f : Germ (codiscreteWithin U) 𝕜) ∈ germRing 𝕜 U :=
  mem_germRing_iff.2 ⟨f, hf, rfl⟩

namespace GermRing

private theorem codiscreteWithin_neBot (hU : IsPreconnected U) (h₂U : U.Nontrivial) :
    (codiscreteWithin U).NeBot := by
  obtain ⟨x, hx⟩ := h₂U.nonempty
  have h := hU.preperfect_of_nontrivial h₂U x hx
  have := accPt_principal_iff_nhdsWithin.1 h
  exact neBot_of_le (nhdsWithin_le_codiscreteWithin hx)

noncomputable instance : Inv (germRing 𝕜 U) where
  inv a := ⟨(a : Germ (codiscreteWithin U) 𝕜)⁻¹, by
    obtain ⟨f, hf, hfa⟩ := mem_germRing_iff.1 a.2
    exact mem_germRing_iff.2 ⟨f⁻¹, hf.inv, by rw [Germ.coe_inv, hfa]⟩⟩

@[simp, norm_cast]
theorem coe_inv (a : germRing 𝕜 U) :
    ((a⁻¹ : germRing 𝕜 U) : Germ (codiscreteWithin U) 𝕜) = (a : Germ (codiscreteWithin U) 𝕜)⁻¹ :=
  rfl

noncomputable instance : Div (germRing 𝕜 U) where
  div a b := a * b⁻¹

theorem div_eq_mul_inv (a b : germRing 𝕜 U) : a / b = a * b⁻¹ := rfl

@[simp, norm_cast]
theorem coe_div (a b : germRing 𝕜 U) :
    ((a / b : germRing 𝕜 U) : Germ (codiscreteWithin U) 𝕜) =
      (a : Germ (codiscreteWithin U) 𝕜) / (b : Germ (codiscreteWithin U) 𝕜) := by
  rw [div_eq_mul_inv, division_def]
  push_cast
  rfl

protected theorem inv_zero : (0 : germRing 𝕜 U)⁻¹ = 0 := by
  apply Subtype.ext
  rw [coe_inv]
  change ((0 : 𝕜 → 𝕜) : Germ (codiscreteWithin U) 𝕜)⁻¹ = ((0 : 𝕜 → 𝕜) : Germ _ 𝕜)
  rw [← Germ.coe_inv, Germ.coe_eq]
  filter_upwards with x
  simp

/-- The ring of meromorphic germs is nontrivial whenever `codiscreteWithin U` is nontrivial. -/
theorem nontrivial (h : (codiscreteWithin U).NeBot) : Nontrivial (germRing 𝕜 U) := by
  refine ⟨0, 1, fun hcon ↦ ?_⟩
  have h₂ : ((0 : 𝕜 → 𝕜) : Germ (codiscreteWithin U) 𝕜) = ((1 : 𝕜 → 𝕜) : Germ _ 𝕜) :=
    congrArg Subtype.val hcon
  obtain ⟨x, hx⟩ := (Germ.coe_eq.1 h₂).exists
  exact zero_ne_one (α := 𝕜) hx

instance [h₁U : Fact (IsPreconnected U)] [h₂U : Fact U.Nontrivial] :
    Nontrivial (germRing 𝕜 U) :=
  nontrivial (codiscreteWithin_neBot h₁U.out h₂U.out)

/--
The germ of a function meromorphic on a preperfect set `U` vanishes iff the function has
infinite order at every point of `U`.
-/
theorem coe_eq_zero_iff (hf : MeromorphicOn f U) (hU : Preperfect U) :
    (f : Germ (codiscreteWithin U) 𝕜) = 0 ↔ ∀ x ∈ U, meromorphicOrderAt f x = ⊤ := by
  rw [show (0 : Germ (codiscreteWithin U) 𝕜) = ((0 : 𝕜 → 𝕜) : Germ _ 𝕜) from rfl, Germ.coe_eq]
  constructor
  · intro h x hx
    exact meromorphicOrderAt_eq_top_iff.2
      ((hf x hx).eventuallyEq_zero_nhdsNE_of_eventuallyEq_zero_codiscreteWithin hx (hU x hx) h)
  · intro h
    refine eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.2 fun x hx ↦ ?_
    exact (meromorphicOrderAt_eq_top_iff.1 (h x hx)).mono fun _ hy _ ↦ hy

private theorem finite_order_of_rep_ne_zero (h₁U : IsPreconnected U) (h₂U : U.Nontrivial)
    {a : germRing 𝕜 U} (ha : a ≠ 0) (hf : MeromorphicOn f U)
    (hfa : (f : Germ (codiscreteWithin U) 𝕜) = a) : ∀ x ∈ U, meromorphicOrderAt f x ≠ ⊤ := by
  have hex : ¬ ∀ x ∈ U, meromorphicOrderAt f x = ⊤ := by
    intro h
    exact ha (Subtype.ext (hfa.symm.trans ((coe_eq_zero_iff hf
      (h₁U.preperfect_of_nontrivial h₂U)).2 h)))
  push Not at hex
  exact (hf.exists_meromorphicOrderAt_ne_top_iff_forall_mem ⟨h₂U.nonempty, h₁U⟩).1 hex

/--
On a preconnected set with at least two points, every nonzero meromorphic germ is invertible,
with the pointwise inverse as its inverse.
-/
protected theorem mul_inv_cancel (h₁U : IsPreconnected U) (h₂U : U.Nontrivial)
    {a : germRing 𝕜 U} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  obtain ⟨f, hf, hfa⟩ := mem_germRing_iff.1 a.2
  apply Subtype.ext
  push_cast
  rw [← hfa, ← Germ.coe_inv, ← Germ.coe_mul,
    show (1 : Germ (codiscreteWithin U) 𝕜) = ((1 : 𝕜 → 𝕜) : Germ _ 𝕜) from rfl, Germ.coe_eq]
  exact (hf.eventually_codiscreteWithin_apply_ne_zero
    (finite_order_of_rep_ne_zero h₁U h₂U ha hf hfa)).mono fun _ hz ↦ mul_inv_cancel₀ hz

/--
The field of meromorphic functions on a preconnected set with at least two points: field
instance for the ring of meromorphic germs, with the pointwise inverse.
-/
noncomputable instance instField [h₁U : Fact (IsPreconnected U)] [h₂U : Fact U.Nontrivial] :
    Field (germRing 𝕜 U) where
  __ := (inferInstance : CommRing (germRing 𝕜 U))
  inv := Inv.inv
  div := Div.div
  div_eq_mul_inv _ _ := rfl
  exists_pair_ne := exists_pair_ne _
  mul_inv_cancel _ ha := GermRing.mul_inv_cancel h₁U.out h₂U.out ha
  inv_zero := GermRing.inv_zero
  nnqsmul := _
  qsmul := _

end GermRing

end MeromorphicOn

namespace MeromorphicOn.GermRing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U : Set 𝕜} {f : 𝕜 → 𝕜} {x : 𝕜}

/-- A choice of meromorphic representative of a germ in `germRing 𝕜 U`. -/
noncomputable def out (a : germRing 𝕜 U) : 𝕜 → 𝕜 := (mem_germRing_iff.1 a.2).choose

/-- The chosen representative is meromorphic on `U`. -/
theorem meromorphicOn_out (a : germRing 𝕜 U) : MeromorphicOn (out a) U :=
  (mem_germRing_iff.1 a.2).choose_spec.1

@[simp]
theorem coe_out (a : germRing 𝕜 U) :
    ((out a : 𝕜 → 𝕜) : Germ (codiscreteWithin U) 𝕜) = a :=
  (mem_germRing_iff.1 a.2).choose_spec.2

/-- Any representative of a germ agrees with the chosen one along `codiscreteWithin U`. -/
theorem out_eventuallyEq {a : germRing 𝕜 U}
    (hfa : (f : Germ (codiscreteWithin U) 𝕜) = a) : f =ᶠ[codiscreteWithin U] out a :=
  Germ.coe_eq.1 (by rw [hfa, coe_out])

/-!
### Representatives of Sums, Products, Powers, Inverses and Constants

The chosen representative of a sum, product, power or inverse of germs agrees with the sum,
product, power or inverse of the chosen representatives along `codiscreteWithin U`.
-/

theorem out_zero : out (0 : germRing 𝕜 U) =ᶠ[codiscreteWithin U] 0 :=
  (out_eventuallyEq (by simp)).symm

theorem out_one : out (1 : germRing 𝕜 U) =ᶠ[codiscreteWithin U] 1 :=
  (out_eventuallyEq (by simp)).symm

theorem out_add (a b : germRing 𝕜 U) : out (a + b) =ᶠ[codiscreteWithin U] out a + out b :=
  (out_eventuallyEq (by simp)).symm

theorem out_mul (a b : germRing 𝕜 U) : out (a * b) =ᶠ[codiscreteWithin U] out a * out b :=
  (out_eventuallyEq (by simp)).symm

/-- The ring homomorphism mapping a constant to its germ. -/
def constRingHom (𝕜 : Type*) [NontriviallyNormedField 𝕜] (U : Set 𝕜) : 𝕜 →+* germRing 𝕜 U :=
  ((Germ.coeRingHom _).comp (Pi.constRingHom 𝕜 𝕜)).codRestrict _
    fun c ↦ coe_mem_germRing (const c)

@[simp]
theorem coe_constRingHom (c : 𝕜) :
    ((constRingHom 𝕜 U c : germRing 𝕜 U) : Germ (codiscreteWithin U) 𝕜) =
      ((fun _ ↦ c : 𝕜 → 𝕜) : Germ (codiscreteWithin U) 𝕜) :=
  rfl

/-- The ring of meromorphic germs is a `𝕜`-algebra, with constants acting as scalars. -/
noncomputable instance : Algebra 𝕜 (germRing 𝕜 U) := (constRingHom 𝕜 U).toAlgebra

/-- The chosen representative of a constant germ is the constant function along
`codiscreteWithin U`. -/
theorem out_algebraMap (c : 𝕜) :
    out (algebraMap 𝕜 (germRing 𝕜 U) c) =ᶠ[codiscreteWithin U] fun _ ↦ c :=
  (out_eventuallyEq rfl).symm

/-- The order of a meromorphic germ at a point, defined as the order of the chosen
representative. On preperfect sets, this is the order of any representative, see
`MeromorphicOn.GermRing.orderAt_coe`. -/
noncomputable def orderAt (a : germRing 𝕜 U) (x : 𝕜) : WithTop ℤ :=
  meromorphicOrderAt (out a) x

/-- On preperfect sets, the order of a germ at a point of `U` equals the order of any
meromorphic representative. -/
theorem orderAt_coe (hU : Preperfect U) (hf : MeromorphicOn f U) (hx : x ∈ U)
    {a : germRing 𝕜 U} (hfa : (f : Germ (codiscreteWithin U) 𝕜) = a) :
    orderAt a x = meromorphicOrderAt f x :=
  (meromorphicOrderAt_congr
    ((hf x hx).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      (meromorphicOn_out a x hx) hx hU (out_eventuallyEq hfa))).symm

/-- The order at points of a preperfect set is additive on products of germs. -/
theorem orderAt_mul (hU : Preperfect U) (hx : x ∈ U) (a b : germRing 𝕜 U) :
    orderAt (a * b) x = orderAt a x + orderAt b x := by
  rw [orderAt_coe hU ((meromorphicOn_out a).mul (meromorphicOn_out b)) hx
    (by push_cast [coe_out]; rfl)]
  exact meromorphicOrderAt_mul (meromorphicOn_out a x hx) (meromorphicOn_out b x hx)

/-- On a preconnected set with at least two points, nonzero germs have finite order at every
point of `U`. In particular, `orderAt · x` restricts to a `ℤ`-valued valuation on the field of
meromorphic germs. -/
theorem orderAt_ne_top (h₁U : IsPreconnected U) (h₂U : U.Nontrivial) {a : germRing 𝕜 U}
    (ha : a ≠ 0) (hx : x ∈ U) : orderAt a x ≠ ⊤ := by
  exact finite_order_of_rep_ne_zero h₁U h₂U ha (meromorphicOn_out a) (coe_out a) x hx

/-- On a preperfect set, the order of a germ at a point of `U` equals the order of any
meromorphic function that agrees with the chosen representative along `codiscreteWithin U`. -/
theorem orderAt_eq_of_out_eventuallyEq (hU : Preperfect U) (hx : x ∈ U) {a : germRing 𝕜 U}
    (hf : MeromorphicOn f U) (h : out a =ᶠ[codiscreteWithin U] f) :
    orderAt a x = meromorphicOrderAt f x :=
  orderAt_coe hU hf hx (by rw [← coe_out a]; exact (Germ.coe_eq.2 h).symm)

theorem orderAt_zero (hU : Preperfect U) (hx : x ∈ U) :
    orderAt (0 : germRing 𝕜 U) x = ⊤ := by
  rw [orderAt_eq_of_out_eventuallyEq hU hx (fun z _ ↦ MeromorphicAt.const 0 z) out_zero]
  exact meromorphicOrderAt_eq_top_iff.2 (by simp)

theorem orderAt_one (hU : Preperfect U) (hx : x ∈ U) :
    orderAt (1 : germRing 𝕜 U) x = 0 := by
  classical
  rw [orderAt_eq_of_out_eventuallyEq hU hx (fun z _ ↦ MeromorphicAt.const 1 z) out_one]
  simpa using meromorphicOrderAt_const x (1 : 𝕜)

theorem min_orderAt_le_orderAt_add (hU : Preperfect U) (hx : x ∈ U) (a b : germRing 𝕜 U) :
    min (orderAt a x) (orderAt b x) ≤ orderAt (a + b) x := by
  rw [orderAt_eq_of_out_eventuallyEq hU hx ((meromorphicOn_out a).add (meromorphicOn_out b))
    (out_add a b)]
  exact meromorphicOrderAt_add (meromorphicOn_out a x hx) (meromorphicOn_out b x hx)

/-- The divisor of a meromorphic germ, defined as the divisor of the chosen representative. On
preperfect sets, this is the divisor of any representative, see
`MeromorphicOn.GermRing.divisor_coe`. -/
noncomputable def divisor (a : germRing 𝕜 U) : Function.locallyFinsuppWithin U ℤ :=
  MeromorphicOn.divisor (out a) U

/-- On preperfect sets, the divisor of a germ equals the divisor of any meromorphic
representative. -/
theorem divisor_coe (hU : Preperfect U) (hf : MeromorphicOn f U) {a : germRing 𝕜 U}
    (hfa : (f : Germ (codiscreteWithin U) 𝕜) = a) :
    divisor a = MeromorphicOn.divisor f U :=
  divisor_of_eventuallyEq_codiscreteWithin_preperfect (meromorphicOn_out a) hf hU
    (out_eventuallyEq hfa).symm

/-- The chosen representative of a global meromorphic germ is meromorphic on `ℂ`. -/
theorem meromorphic_out (a : germRing ℂ univ) : Meromorphic (out a) :=
  meromorphicOn_univ.1 (meromorphicOn_out a)

end MeromorphicOn.GermRing

namespace AbcDConjecture.Green

/-- The field of meromorphic functions on `ℂ`, modulo agreement away from a discrete set. -/
noncomputable abbrev Mero := MeromorphicOn.germRing ℂ Set.univ

noncomputable instance : Field Mero := by
  letI : Fact (IsPreconnected (Set.univ : Set ℂ)) := ⟨isPreconnected_univ⟩
  letI : Fact (Set.univ : Set ℂ).Nontrivial := ⟨Set.nontrivial_univ⟩
  exact MeromorphicOn.GermRing.instField

end AbcDConjecture.Green

namespace MeromorphicOn.GermRing

/-- Send a globally meromorphic function to its class in the global meromorphic field. -/
noncomputable abbrev toGerm {f : ℂ → ℂ} (hf : Meromorphic f) : AbcDConjecture.Green.Mero :=
  ⟨↑f, coe_mem_germRing hf.meromorphicOn⟩

@[simp]
theorem coe_toGerm {f : ℂ → ℂ} (hf : Meromorphic f) :
    (toGerm hf : Germ (codiscreteWithin (univ : Set ℂ)) ℂ) =
      (f : Germ (codiscreteWithin (univ : Set ℂ)) ℂ) := rfl

/-- Taking the germ of the chosen representative recovers the original germ. -/
@[simp]
theorem toGerm_out (a : AbcDConjecture.Green.Mero) : toGerm (meromorphic_out a) = a :=
  Subtype.ext (coe_out a)

end MeromorphicOn.GermRing
