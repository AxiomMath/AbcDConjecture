/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Sum
public import AbcDConjecture.Transcendence.Geo.Cx.HomScalar
public import AbcDConjecture.Transcendence.Geo.QC.BaseChange
public import Mathlib.Data.Finsupp.ToDFinsupp
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.Logic.Function.Basic

/-!
# Cohomological base change

`f.HBC σ` means a semilinear map inducing an isomorphism on cohomology
after (underived) base change. When extending along a free algebra we have
a criterion via direct sums.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Cx

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}
  {X : Cx} {Y : Cx} {Z : Cx}

namespace Hom

structure HBC (f : X ⟶ₖ Y) (σ : R →+* S) [X.Scalar R] [Y.Scalar S] : Prop where
  semi : f.Semilinear σ
  isBC (n : ℤ) : IsBC σ (f.H n)

variable [X.Scalar R] [Y.Scalar S] [Z.Scalar T]
    {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

lemma HBC.comp (hg : g.HBC τ) (hf : f.HBC σ) :
    (g.comp f).HBC (τ.comp σ) where
  semi := by
    have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
    exact hg.semi.comp hf.semi
  isBC n := by
    rw [comp_H]
    exact (hg.isBC n).comp (hf.isBC n)

variable {I : Type*}

/-- Additive comparison on a family of scalars. -/
def expand (f : X ⟶ₖ Y) (b : I → S) : (sum fun _ : I => X) ⟶ₖ Y :=
  sum.desc fun i => b i • f

lemma expand_ι (b : I → S) (i) :
    (f.expand b).comp (sum.ι _ i) = b i • f :=
  sum.desc_ι _ _

lemma expand_square {X' : Cx} {Y' : Cx} [Y'.Scalar S]
    {f' : X' ⟶ₖ Y'} {g : X ⟶ₖ X'} {k : Y ⟶ₖ Y'}
    (sq : k.comp f = f'.comp g) (hk : k.Linear S) (b : I → S) :
    k.comp (f.expand b) = (f'.expand b).comp (sum.map fun _ => g) := by
  apply sum.hom_ext
  intro i
  rw [comp_assoc, expand_ι, hk.comp_smul, sq]
  conv_rhs => rw [comp_assoc,sum.map_ι, ← comp_assoc,expand_ι]
  rfl

open scoped TensorProduct

variable [Algebra R S] (b : Module.Basis I R S)

end Hom

open CategoryTheory

variable {C : Type*} [Category* C] {P : C ⥤ Cx} {Q : C ⥤ Cx} {U : C ⥤ Cx}

namespace NatX

def HBC (a : NatX P Q) (σ : R →+* S) [ScalarF R P] [ScalarF S Q] : Prop :=
  ∀ i, (a.app i).HBC σ

variable [ScalarF R P] [ScalarF S Q] [ScalarF T U] {a : NatX P Q} {b : NatX Q U}

lemma HBC.semi (h : a.HBC σ) : a.Semilinear σ := fun i => (h i).semi

lemma HBC.comp (hb : b.HBC τ) (ha : a.HBC σ) :
    (b.comp a).HBC (τ.comp σ) :=
  fun i => (hb i).comp (ha i)

def expand {I : Type*} (a : NatX P Q) (b : I → S) :
    NatX (sumF fun _ : I => P) Q where
  app i := (a.app i).expand b
  naturality f := Hom.expand_square (a.naturality f) (linear_map Q f) b

end NatX
end AbcDConjecture.Transcendence.Cx
