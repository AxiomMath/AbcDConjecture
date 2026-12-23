/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# The preadditive category of cells

For any category `C`, `X ⟶ℤ Y` denotes the free abelian group on arrows from `X` to `Y`.
`ZArrow.comp` extends composition bilinearly, without requiring `C` to be preadditive.

`Cell C` is the preadditive category of finite formal chain complexes in this additive
setting. Each complex has a finite index type and a degree function; its differential
lowers degree by one. Morphisms are degree-preserving matrices commuting with the
differentials. Their entries are `f.f i j`, and `Cell.comp_f` expands their composition.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace AbcDConjecture.Transcendence

universe v u
variable {C : Type u} [Category.{v} C]

/-- Formal integral sums of arrows. -/
scoped notation:10 X:10 " ⟶ℤ " Y:11 => FreeAbelianGroup (X ⟶ Y)

namespace ZArrow

open FreeAbelianGroup

variable {W X Y Z : C}

/-- Composition of formal arrows, bundled as a bilinear map. -/
def compAdd : (X ⟶ℤ Y) →+ (Y ⟶ℤ Z) →+ (X ⟶ℤ Z) :=
  lift (fun f => map (fun g => f ≫ g))

/-- Composition of formal arrows. -/
def comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) : X ⟶ℤ Z :=
  compAdd f g

@[simp] lemma of_comp_of (f : X ⟶ Y) (g : Y ⟶ Z) :
    comp (of f) (of g) = of (f ≫ g) := by simp [comp, compAdd, map_of_apply]

@[simp] lemma zero_comp (g : Y ⟶ℤ Z) :
    comp (0 : X ⟶ℤ Y) g = 0 := map_zero (compAdd.flip g)

@[simp] lemma comp_zero (g : X ⟶ℤ Y) :
    comp g (0 : Y ⟶ℤ Z) = 0 := map_zero (compAdd g)

@[simp] lemma add_comp (f f' : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (f + f') g = comp f g + comp f' g :=
  map_add (compAdd.flip g) f f'

@[simp] lemma sub_comp (f f' : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (f - f') g = comp f g - comp f' g :=
  map_sub (compAdd.flip g) f f'

@[simp] lemma neg_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (-f) g = -comp f g :=
  map_neg (compAdd.flip g) f

@[simp] lemma nsmul_comp (n : ℕ) (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (n • f) g = n • comp f g :=
  map_nsmul (compAdd.flip g) n f

@[simp] lemma zsmul_comp (n : ℤ) (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (n • f) g = n • comp f g :=
  map_zsmul (compAdd.flip g) n f

lemma sum_comp {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ℤ Y)) (g : Y ⟶ℤ Z) :
    comp (∑ i ∈ s, f i) g = ∑ i ∈ s, comp (f i) g :=
  map_sum (compAdd.flip g) f s

@[simp] lemma comp_add (g : X ⟶ℤ Y) (f f' : Y ⟶ℤ Z) :
    comp g (f + f') = comp g f + comp g f' :=
  map_add (compAdd g) f f'

@[simp] lemma comp_sub (g : X ⟶ℤ Y) (f f' : Y ⟶ℤ Z) :
    comp g (f - f') = comp g f - comp g f' :=
  map_sub (compAdd g) f f'

@[simp] lemma comp_neg (g : X ⟶ℤ Y) (f : Y ⟶ℤ Z) :
    comp g (-f) = -comp g f :=
  map_neg (compAdd g) f

@[simp] lemma comp_nsmul (n : ℕ) (g : X ⟶ℤ Y) (f : Y ⟶ℤ Z) :
    comp g (n • f) = n • comp g f :=
  map_nsmul (compAdd g) n f

@[simp] lemma comp_zsmul (n : ℤ) (g : X ⟶ℤ Y) (f : Y ⟶ℤ Z) :
    comp g (n • f) = n • comp g f :=
  map_zsmul (compAdd g) n f

lemma comp_sum {ι : Type*} (s : Finset ι) (g : X ⟶ℤ Y) (f : ι → (Y ⟶ℤ Z)) :
    comp g (∑ i ∈ s, f i) = ∑ i ∈ s, comp g (f i) :=
  map_sum (compAdd g) f s

@[simp] lemma id_comp (f : X ⟶ℤ Y) : comp (of (𝟙 X)) f = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

@[simp] lemma comp_id (f : X ⟶ℤ Y) : comp f (of (𝟙 Y)) = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma assoc (f : W ⟶ℤ X) (g : X ⟶ℤ Y) (h : Y ⟶ℤ Z) :
    comp (comp f g) h = comp f (comp g h) := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> try solve | simp [-of_comp_of, *]
  rw [of_comp_of]
  induction h using FreeAbelianGroup.induction_on <;> simp_all

/-- Associativity of matrix composition at a fixed source and target. -/
lemma massoc {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → C} {Y : κ → C}
    (f : ∀ i, W ⟶ℤ X i) (g : ∀ i j, X i ⟶ℤ Y j) (h : ∀ j, Y j ⟶ℤ Z) :
    ∑ j, comp (∑ i, comp (f i) (g i j)) (h j) =
      ∑ i, comp (f i) (∑ j, comp (g i j) (h j)) := by
  simp only [sum_comp, comp_sum, assoc]
  rw [Finset.sum_comm]

section Diagonal

variable {ι : Type*} (X : ι → C)

open scoped Classical in
/-- The identity entry on the diagonal and zero off the diagonal. -/
def delta (i j : ι) : X i ⟶ℤ X j :=
  if h : i = j then h ▸ of (𝟙 (X i)) else 0

@[simp] lemma delta_self (i : ι) : delta X i i = of (𝟙 (X i)) := by simp [delta]

@[simp] lemma delta_of_ne {i j : ι} (h : i ≠ j) : delta X i j = 0 := by simp [delta, h]

variable [Fintype ι]

@[simp] lemma delta_comp (f : ∀ i, X i ⟶ℤ Y) (i : ι) :
    ∑ j, comp (delta X i j) (f j) = f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h.symm])]
  simp

@[simp] lemma comp_delta (f : ∀ i, W ⟶ℤ X i) (i : ι) :
    ∑ j, comp (f j) (delta X j i) = f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h])]
  simp

end Diagonal
end ZArrow

open ZArrow

/-- A finite formal chain complex with differential lowering degree by one. -/
structure Cell (C : Type u) [Category.{v} C] where
  /-- The finite index type of the cells. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The chain degree of each cell. -/
  deg : ι → ℤ
  /-- The object at each index. -/
  X : ι → C
  /-- The matrix entries of the differential. -/
  d (i j : ι) : X i ⟶ℤ X j
  d_deg (i j : ι) : deg i ≠ deg j + 1 → d i j = 0
  dd (i k : ι) : ∑ j, comp (d i j) (d j k) = 0

namespace Cell

attribute [instance] fintype
attribute [simp] dd

variable {A B D : Cell C}

/-- A degree-preserving matrix commuting with the differentials. -/
structure Hom (A B : Cell C) where
  /-- The formal arrow at each source and target index. -/
  f (i : A.ι) (j : B.ι) : A.X i ⟶ℤ B.X j
  f_deg (i j) : A.deg i ≠ B.deg j → f i j = 0
  comm (i k) : ∑ j, comp (f i j) (B.d j k) = ∑ j, comp (A.d i j) (f j k)

lemma Hom.f_injective : Function.Injective (f : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : Category.{v} (Cell C) where
  Hom := Hom
  id A :=
    { f := delta A.X
      f_deg := fun _ _ h => delta_of_ne _ (ne_of_apply_ne _ h)
      comm := by intros; rw [delta_comp, comp_delta] }
  comp {A B D} f g :=
    { f := fun i k => ∑ j, comp (f.f i j) (g.f j k)
      f_deg := by
        intro i k h
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h' : A.deg i = B.deg j
        · rw [h'] at h
          simp [g.f_deg _ _ h]
        · simp [f.f_deg _ _ h']
      comm := by
        intro i k
        rw [massoc]
        simp_rw [g.comm]
        rw [← massoc]
        simp_rw [f.comm]
        rw [massoc] }
  id_comp f := Hom.f_injective <| funext fun _ => funext fun _ => delta_comp ..
  comp_id f := Hom.f_injective <| funext fun _ => funext fun _ => comp_delta ..
  assoc _ _ _ := Hom.f_injective <| funext fun _ => funext fun _ => massoc ..

@[ext] lemma Hom.ext {f g : A ⟶ B} (h : ∀ i j, f.f i j = g.f i j) : f = g :=
  Hom.f_injective (funext fun i => funext (h i))

@[simp] lemma id_f (i j : A.ι) : (𝟙 A : A ⟶ A).f i j = delta A.X i j := rfl

lemma comp_f (f : A ⟶ B) (g : B ⟶ D) (i k) :
    (f ≫ g).f i k = ∑ j, comp (f.f i j) (g.f j k) := rfl

section
local instance : Zero (A ⟶ B) := ⟨⟨0, fun _ _ _ => rfl, by simp⟩⟩
local instance : Add (A ⟶ B) := ⟨fun f g => ⟨f.f + g.f,
  fun i j h => by simp [f.f_deg i j h, g.f_deg i j h],
  by simp [Finset.sum_add_distrib, f.comm, g.comm]⟩⟩
local instance : Sub (A ⟶ B) := ⟨fun f g => ⟨f.f - g.f,
  fun i j h => by simp [f.f_deg i j h, g.f_deg i j h],
  by simp [Finset.sum_sub_distrib, f.comm, g.comm]⟩⟩
local instance : Neg (A ⟶ B) := ⟨fun f => ⟨-f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [f.comm]⟩⟩
local instance : SMul ℕ (A ⟶ B) := ⟨fun n f => ⟨n • f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [← Finset.smul_sum, f.comm]⟩⟩
local instance : SMul ℤ (A ⟶ B) := ⟨fun n f => ⟨n • f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [← Finset.smul_sum, f.comm]⟩⟩

instance : Preadditive (Cell C) where
  homGroup A B := Function.Injective.addCommGroup (Hom.f : (A ⟶ B) → _) Hom.f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp A B D f g h := Hom.ext fun i k =>
    show ∑ j, comp (f.f i j + g.f i j) (h.f j k) = _ from
    (by simp only [ZArrow.add_comp, Finset.sum_add_distrib]; rfl)
  comp_add A B D f g h := Hom.ext fun i k =>
    show ∑ j, comp (f.f i j) (g.f j k + h.f j k) = _ from
    (by simp only [ZArrow.comp_add, Finset.sum_add_distrib]; rfl)
end

@[simp] lemma zero_f (i j) : (0 : A ⟶ B).f i j = 0 := rfl
@[simp] lemma add_f (f g : A ⟶ B) (i j) : (f + g).f i j = f.f i j + g.f i j := rfl
@[simp] lemma sub_f (f g : A ⟶ B) (i j) : (f - g).f i j = f.f i j - g.f i j := rfl
@[simp] lemma neg_f (f : A ⟶ B) (i j) : (-f).f i j = -f.f i j := rfl
@[simp] lemma nsmul_f (n : ℕ) (f : A ⟶ B) (i j) : (n • f).f i j = n • f.f i j := rfl
@[simp] lemma zsmul_f (n : ℤ) (f : A ⟶ B) (i j) : (n • f).f i j = n • f.f i j := rfl

/-- The additive projection to a matrix entry of a cell morphism. -/
def entry (i : A.ι) (j : B.ι) : (A ⟶ B) →+ (A.X i ⟶ℤ B.X j) where
  toFun f := f.f i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma entry_apply (i : A.ι) (j : B.ι) (f : A ⟶ B) : entry i j f = f.f i j := rfl

@[simp] lemma sum_f {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) (i j) :
    (∑ a ∈ s, f a).f i j = ∑ a ∈ s, (f a).f i j := map_sum (entry i j) f s

end Cell
end AbcDConjecture.Transcendence
