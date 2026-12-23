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
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Uniqueness for the sheaves defining a canonical bundle

The universal properties give isomorphisms between differential sheaves and between their
exterior powers. These identifications apply directly to the objects in the Vojta statements,
without choosing a presentation by framed line bundles.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Comparison

variable {X S : Scheme.{0}} {M N : X.Modules}

/-- A sheaf representing relative derivations is unique up to isomorphism. -/
public lemma kahler_unique {π : X ⟶ S} (h : IsKaehlerDifferentialSheaf π M)
    (h' : IsKaehlerDifferentialSheaf π N) : Nonempty (M ≅ N) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d', hd'⟩ := h'
  obtain ⟨f, hf⟩ := (hd N).surjective d'
  obtain ⟨g, hg⟩ := (hd' M).surjective d
  dsimp only at hf hg
  refine ⟨⟨f, g, (hd M).injective ?_, (hd' N).injective ?_⟩⟩
  · exact show (d.postcomp f.val).postcomp g.val = d from hf.symm ▸ hg
  · exact show (d'.postcomp g.val).postcomp f.val = d' from hg.symm ▸ hf

private noncomputable def pre {P : X.Modules} {n : ℕ} (f : M ⟶ N) (b : Alt N P n) : Alt M P n where
  app U :=
    let g : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
      { (f.app U).hom with map_smul' := f.app_smul }
    (b.app U).compLinearMap g
  natural {U V} i v := by
    refine (b.natural i (fun j => f.app U (v j))).trans ?_
    exact congrArg (b.app V) (funext fun j =>
      ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op).symm (v j))

private def Factors {P Q : X.Modules} {n : ℕ}
    (a : Alt M P n) (b : Alt M Q n) (f : P ⟶ Q) :=
  ∀ U v, f.app U (a.app U v) = b.app U v

private lemma factor {P Q : X.Modules} {n : ℕ} (i : M ≅ N) {a : Alt M P n} {b : Alt N Q n}
    {f : P ⟶ Q} (hf : Factors a (pre i.hom b) f)
    {g : Q ⟶ P} (hg : Factors b (pre i.inv a) g) :
    Factors a a (f ≫ g) := by
  intro U v
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hf]
  refine (hg U (fun j => i.hom.app U (v j))).trans ?_
  refine congrArg (a.app U) (funext fun j => ?_)
  change (i.hom ≫ i.inv).app U (v j) = _
  rw [Iso.hom_inv_id]; rfl

/-- Exterior powers of isomorphic module sheaves represent the same functor. -/
public lemma exterior_unique {P Q : X.Modules} {n : ℕ}
    (h : IsExteriorPower M P n) (h' : IsExteriorPower N Q n) (i : M ≅ N) :
    Nonempty (P ≅ Q) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  obtain ⟨f, hf⟩ := (ha Q (pre i.hom b)).exists
  obtain ⟨g, hg⟩ := (hb P (pre i.inv a)).exists
  exact ⟨⟨f, g, (ha P a).unique (factor i hf hg) (fun _ _ => rfl),
    (hb Q b).unique (factor i.symm hg hf) (fun _ _ => rfl)⟩⟩

/-- The local rank of a differential sheaf is determined at any one stalk. Consequently two
canonical bundles characterized as top exterior powers are isomorphic. -/
public lemma canonical_unique {k : Type} [Field k] {π : X ⟶ Spec (.of k)} [Nonempty X]
    (h : Canonical π M) (h' : Canonical π N) : Nonempty (M ≅ N) := by
  obtain ⟨_, n, A, kA, lA, mA⟩ := h
  obtain ⟨_, d, B, kB, lB, mB⟩ := h'
  obtain ⟨i⟩ := kahler_unique kA kB
  let x : X := Classical.ofNonempty
  obtain ⟨_, hx, _, ha⟩ := lA x
  obtain ⟨a, _⟩ := ha x hx
  obtain ⟨_, hx, _, hb⟩ := lB x
  obtain ⟨b, _⟩ := hb x hx
  let (L : X.Modules) : Module (X.presheaf.stalk x) (L.presheaf.stalk x : Type) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) (M := L.val) x
  have nd : n = d := by
    simpa using Fintype.card_congr ((a.map (stalkEquiv i x)).indexEquiv b)
  subst d
  exact exterior_unique mA mB i

/-- A simple normal-crossings divisor satisfies the étale-local crossing condition. -/
public lemma normalCrossings_of_simple {D : X.IdealSheafData} (h : HasSimpleNormalCrossings D) :
    HasNormalCrossings D := by
  intro x
  exact ⟨X, 𝟙 X, inferInstance, x, rfl, by simpa using h x⟩

end AbcDConjecture.Vojta.Comparison
