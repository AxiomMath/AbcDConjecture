/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Bigness.GenericSections
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.KrullDimension
public import Mathlib.Topology.Sober

/-!
# Riemann spaces in spaces of sections

A nonzero rational frame of a locally free rank-one sheaf sends functions with the prescribed order
bounds to global sections.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]

private theorem isClosed_singleton_of_dim_one {x : X} (hdim : topologicalKrullDim X = 1)
    (h : x ≠ genericPoint X) : IsClosed ({x} : Set X) := by
  let Z (y : X) : IrreducibleCloseds X :=
    ⟨closure ({y} : Set X), (isGenericPoint_closure (x := y)).isIrreducible, isClosed_closure⟩
  have hZ : Z x < Z (genericPoint X) := by
    refine lt_of_le_of_ne ?_ ?_
    · change closure ({x} : Set X) ⊆ closure ({genericPoint X} : Set X)
      rw [(genericPoint_spec X).def]
      exact Set.subset_univ _
    · intro he
      have h' := congrArg (fun T : IrreducibleCloseds X ↦ (T : Set X)) he
      change closure ({x} : Set X) = closure ({genericPoint X} : Set X) at h'
      rw [(genericPoint_spec X).def] at h'
      exact h ((isGenericPoint_def.mpr h').eq (genericPoint_spec X))
  have hmin : IsMin (Z x) :=
    (Order.krullDim_le_one_iff.mp hdim.le _).resolve_right (fun hh ↦ hh.not_lt hZ)
  suffices heq : closure ({x} : Set X) = {x} by rw [← heq]; exact isClosed_closure
  apply Set.Subset.antisymm _ subset_closure
  intro y hy
  have hyx : Z y ≤ Z x := closure_minimal (Set.singleton_subset_iff.mpr hy) isClosed_closure
  have he := congrArg (fun T : IrreducibleCloseds X ↦ (T : Set X)) (hmin.eq_of_le hyx)
  exact Set.mem_singleton_iff.mpr ((isGenericPoint_def.mpr he).eq isGenericPoint_closure)

noncomputable local instance (L : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (L.presheaf.stalk x : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) (M := L.val) x

/-- A rational frame identifies the Riemann space of its divisor with the space of global
sections. The local coefficients and generators need only be supplied at closed points. -/
theorem ell_eq_sections_of_rationalFrame (π : X ⟶ Spec (.of k)) (L : X.Modules)
    (hL : Vojta.IsLocallyFreeOfRank L 1) (hdim : topologicalKrullDim X = 1) :
    letI := Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
    ∀ (D : Divisor k (X.functionField : Type))
      (e : {x : X // IsClosed ({x} : Set X)} ≃ Place k (X.functionField : Type)),
      (∀ p (a : X.functionField), (e p).Reg a ↔
        a ∈ Set.range (algebraMap (X.presheaf.stalk p.1) X.functionField)) →
      ∀ (ω : L.presheaf.stalk (genericPoint X)), ω ≠ 0 →
      (∀ p : {x : X // IsClosed ({x} : Set X)},
        ∃ (c : X.functionField) (w : L.presheaf.stalk p.1),
          c ≠ 0 ∧ ω = c • toGeneric L p.1 w ∧ (e p).ord c = D (e p) ∧
          (∀ u : L.presheaf.stalk p.1, ∃ a : X.presheaf.stalk p.1, u = a • w)) →
      ell D = Vojta.dimensionOfSections π L := by
  let := Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  let := Module.compHom (L.presheaf.stalk (genericPoint X) : Type)
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom
  intro D e hreg ω hω hcoords
  let f : space D →ₗ[k] (L.presheaf.stalk (genericPoint X) : Type) :=
    { toFun := fun g ↦ (g : X.functionField) • ω
      map_add' := fun g h ↦ add_smul (g : X.functionField) h ω
      map_smul' := fun a g ↦ by
        change (a • (g : X.functionField)) • ω = _
        rw [Algebra.smul_def, mul_smul]
        rfl }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    exact Subtype.ext ((smul_eq_zero.mp hg).resolve_right hω)
  have hregular (g : space D) (x : X) : f g ∈ Set.range (toGeneric L x) := by
    by_cases hx : x = genericPoint X
    · subst x
      exact ⟨f g, by rw [toGeneric_genericPoint]; rfl⟩
    let p : {y : X // IsClosed ({y} : Set X)} := ⟨x, isClosed_singleton_of_dim_one hdim hx⟩
    obtain ⟨c, w, hc, heq, ho, _⟩ := hcoords p
    have hr : (e p).Reg ((g : X.functionField) * c) := by
      change 0 ≤ (e p).ord ((g : X.functionField) * c)
      by_cases hg : (g : X.functionField) = 0
      · simp [hg, (e p).ord_zero]
      · rw [(e p).ord_mul hg hc, ho]
        linarith only [(g.property.resolve_left hg) (e p)]
    obtain ⟨a, ha⟩ := (hreg p _).mp hr
    refine ⟨a • w, ?_⟩
    rw [toGeneric_smul, ha, mul_smul]
    exact congrArg ((g : X.functionField) • ·) heq.symm
  obtain ⟨i, hi, hif⟩ := exists_linearLift_of_stalkwise π L hL f hf hregular
  have hG := genericSectionMap_injective π L hL
  have hη (v : L.presheaf.stalk (genericPoint X)) : ∃ a : X.functionField, v = a • ω := by
    obtain ⟨_, hU, _, hB⟩ := hL (genericPoint X)
    obtain ⟨b, _⟩ := hB _ hU
    have hb (u : L.presheaf.stalk (genericPoint X)) : u = b.repr u 0 • b 0 := by
      simpa using (b.sum_repr u).symm
    have ha : b.repr ω 0 ≠ 0 := fun he ↦ hω (by rw [hb ω, he, zero_smul])
    refine ⟨b.repr v 0 / b.repr ω 0, ?_⟩
    calc
      v = b.repr v 0 • b 0 := hb v
      _ = (b.repr v 0 / b.repr ω 0) • (b.repr ω 0 • b 0) := by
        rw [← mul_smul, div_mul_cancel₀ _ ha]
      _ = _ := congrArg (_ • ·) (hb ω).symm
  have hsurj (s : Γ(L, ⊤)) : ∃ g : space D, i g = s := by
    obtain ⟨g, hg⟩ := hη (genericSectionMap π L s)
    have hmem : g ∈ space D := by
      by_cases h0 : g = 0
      · exact Or.inl h0
      refine Or.inr fun P ↦ ?_
      let p := e.symm P
      have hP : e p = P := e.apply_symm_apply P
      obtain ⟨c, w, hc, heq, ho, hgen⟩ := hcoords p
      obtain ⟨a, ha⟩ := hgen (L.presheaf.germ ⊤ p.1 trivial s)
      have hw : toGeneric L p.1 w ≠ 0 := fun hw ↦ hω (by rw [heq, hw, smul_zero])
      have hs : (g * c) • toGeneric L p.1 w =
          algebraMap (X.presheaf.stalk p.1) X.functionField a • toGeneric L p.1 w := by
        rw [mul_smul, ← heq, ← hg, genericSectionMap_apply,
          ← toGeneric_germ L (x := p.1) (U := ⊤) trivial s, ha, toGeneric_smul]
      have hr := (hreg p (g * c)).mpr ⟨a, (smul_left_injective _ hw hs).symm⟩
      change 0 ≤ (e p).ord (g * c) at hr
      rw [(e p).ord_mul h0 hc, ho, hP] at hr
      linarith only [hr]
    refine ⟨⟨g, hmem⟩, hG ?_⟩
    change ((genericSectionMap π L).comp i) ⟨g, hmem⟩ = _
    rw [hif]
    exact hg.symm
  exact (LinearEquiv.ofBijective i ⟨hi, hsurj⟩).finrank_eq

end AbcDConjecture.Plane
