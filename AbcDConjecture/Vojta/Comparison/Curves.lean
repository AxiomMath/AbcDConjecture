/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Length
import Mathlib.Topology.Sheaves.Stalks

/-!
# Isomorphism invariance of vanishing multiplicities and degree

Isomorphic module sheaves on a curve have the same degree, as computed by the lengths of their
quotients at stalks.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {L M : X.Modules}

/-- Isomorphic sheaves give equal lengths of the stalk quotients by corresponding germs. -/
public theorem mult_iso (e : L ≅ M) (s : Γ(L, ⊤)) (x : X) :
    mult L s x = mult M (e.hom.app ⊤ s) x := by
  unfold mult
  refine (Submodule.Quotient.equiv _ _ (stalkEquiv e x) ?_).length_eq
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
  exact congrArg (fun z => Submodule.span (X.presheaf.stalk x) {z})
    (stalkEquiv_germ e (U := ⊤) x trivial s)

/-- Total vanishing multiplicity is preserved by transporting the section. -/
public theorem zeros_iso (e : L ≅ M) (s : Γ(L, ⊤)) :
    zeros L s = zeros M (e.hom.app ⊤ s) := by
  unfold zeros
  exact finsum_congr fun x => congrArg ENat.toNat (mult_iso e s x)

/-- The degree relation is invariant under isomorphism of sheaves. -/
public theorem isDegree_iso (e : L ≅ M) (d : ℤ) : IsDegree L d ↔ IsDegree M d := by
  have transport {A B : X.Modules} (i : A ≅ B) (h : IsDegree A d) : IsDegree B d := by
    obtain ⟨K, hK, s, t, hs, ht, rfl⟩ := h
    let f := tensorCongr i (Iso.refl K)
    refine ⟨K, hK, f.hom.app ⊤ s, t, ?_, ht, ?_⟩
    · exact (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso (f.hom.app ⊤)).injective).mpr hs
    · rw [← zeros_iso f s]
  exact ⟨transport e, transport e.symm⟩

/-- The chosen degree is invariant under isomorphism, even without a degree witness. -/
public theorem degree_iso (e : L ≅ M) : degree L = degree M :=
  congrArg Classical.epsilon (funext fun d => propext (isDegree_iso e d))

/-- Numerical class is invariant under isomorphism, with no dimension or positivity hypothesis. -/
public theorem numClass_iso (e : L ≅ M) : numClass L = numClass M :=
  funext fun c => congrArg Int.cast (degree_iso ((Scheme.Modules.pullback c.i).mapIso e))

/-- Transporting a section and its stalk coordinates preserves the divisor it cuts out. -/
public theorem lineOf_iso {D : X.IdealSheafData} (e : L ≅ M) : LineOf D L ↔ LineOf D M := by
  have transport {A B : X.Modules} (i : A ≅ B) (h : LineOf D A) : LineOf D B := by
    obtain ⟨hA, s, hs⟩ := h
    refine ⟨isLine_iso A B i hA, i.hom.app ⊤ s, fun x => ?_⟩
    obtain ⟨b, hb⟩ := hs x
    refine ⟨(stalkEquiv i x).symm.trans b, ?_⟩
    dsimp only [LinearEquiv.trans_apply]
    rw [← stalkEquiv_germ i (U := ⊤) x trivial s, LinearEquiv.symm_apply_apply]
    exact hb
  exact ⟨transport e, transport e.symm⟩

end AbcDConjecture.Vojta.Comparison
