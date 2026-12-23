/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Actions
public import AbcDConjecture.Transcendence.Geo.Cx.Basic
public import AbcDConjecture.Transcendence.Geo.Cx.Ops
public import AbcDConjecture.Transcendence.Geo.Topos.AbMaps
public import AbcDConjecture.Transcendence.Geo.Topos.AbSingle
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.Linear
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.AbCohom

/-!
# Maps from groups to derived sections
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.AbSh

attribute [local implicit_reducible] Sh.const

variable {S T : Site}
  {G L : Type*} [AddCommGroup G] [AddCommGroup L]
  {U : Sh S} {V : Sh T}

section

variable (A : AbSh S)

/-- Given a map to sections, the induced map of complexes. -/
def fromSectionsOn (m : ℤ) (f : G →+ A.SectionsOn U) :
    Cx.single m G ⟶ₖ (A.single m).cochains U :=
  ((A.single m).intoCochains U).comp
    ((A.singleSections U m).comp (Cx.single.map m f))

theorem fromSectionsOn_mk (m : ℤ) (f : G →+ A.SectionsOn U) (x : G) :
    (A.fromSectionsOn m f).f m (Cx.single.mk m x) =
      ((A.single m).intoCochains U).f m ((single.mk m A).onSection U (f x)) := by
  rw [fromSectionsOn, Cx.Hom.comp_f, Cx.Hom.comp_f, singleSections_f]
  rfl

theorem fromSectionsOn_H (m : ℤ) (f : G →+ A.SectionsOn U) (x : G) :
    (A.fromSectionsOn m f).H m ((Cx.single.HEquiv m G).symm x) =
      A.sectionEquivOn U m (f x) := by
  rw [Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (Cx.single.cycle _),
    fromSectionsOn_mk, sectionEquivOn_apply]

open Function

theorem bijective_fromSectionsOn_H_iff (m : ℤ) (f : G →+ A.SectionsOn U) :
    Bijective ((A.fromSectionsOn m f).H m) ↔ Bijective f := by
  rw [← (Cx.single.HEquiv m G).symm.bijective.of_comp_iff,
    show _ ∘ ⇑(Cx.single.HEquiv m G).symm = _ from funext (A.fromSectionsOn_H m f)]
  exact (A.sectionEquivOn U m).bijective.of_comp_iff' _

theorem qiso_fromSectionsOn_iff (f : G →+ A.SectionsOn U) :
    (A.fromSectionsOn 0 f).Qiso ↔ A.AcyclicOn U ∧ Bijective f := by
  have sub {i : ℤ} (hi : i ≠ 0) : Subsingleton ((Cx.single 0 G).H i) := by
    have := Cx.single.subsingleton (A := G) hi
    infer_instance
  rw [← bijective_fromSectionsOn_H_iff A 0]
  constructor
  · exact fun h => ⟨fun i hi => by
      have := sub hi.ne'
      exact (h i).surjective.subsingleton, h 0⟩
  · rintro ⟨h, h0⟩ i
    by_cases hi : i = 0
    · subst i; exact h0
    exact ⟨fun _ _ _ => (sub hi).elim _ _, fun _ => ⟨0, (h.subsingleton hi).elim _ _⟩⟩

end

variable {A : AbSh S} {B : AbSh T} {A' : AbSh S}

theorem Arrow.fromSectionsOn (u : A.Arrow B) (k : Sh.Piece u.base U V)
    (m : ℤ) (f : G →+ A.SectionsOn U) :
    ((u.single m).onCochains k).comp (A.fromSectionsOn m f) =
      B.fromSectionsOn m ((u.onSection k).comp f) := by
  unfold AbSh.fromSectionsOn
  rw [← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoCochains, Cx.Hom.comp_assoc,
    ← Cx.Hom.comp_assoc ((u.single m).onSection k), singleSections]
  rfl

end AbcDConjecture.Transcendence.AbSh
