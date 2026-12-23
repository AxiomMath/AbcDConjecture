/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Exact
public import AbcDConjecture.Transcendence.MixedTate.Cell.Peel
public import AbcDConjecture.Transcendence.MixedTate.Cell.CohOps

/-!
# Cohomology of a cut

* `c.shortExact`: short exact sequence from a cut.
* `botRestr`: restriction of a cohomology class to any bottom vertex.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace AbcDConjecture.Transcendence.Cell
open Cx ZArrow

variable {C : Type*} [Category* C] {A B : Cell C} {n k : ℤ}

namespace Cut
variable (c : A.Cut) (P : Cᵒᵖ ⥤ Cx)

@[simp] lemma val_pull_incl (x : (A.coh P).E n) (i : c.Lo) (q) :
    ((pull P c.incl).f n x).val i q = x.val i.val q := by
  simp [(c.incl_spot i).toRow.val_pull]

lemma val_pull_proj_hi (x : (c.high.coh P).E n) (i : c.Hi) (q) :
    ((pull P c.proj).f n x).val i.val q = x.val i q := by
  simp [(c.proj_spot i).toRow.val_pull]

lemma val_pull_proj_lo (x : (c.high.coh P).E n) (i : c.Lo) (q) :
    ((pull P c.proj).f n x).val i.val q = 0 := by
  simp [val_pull, Lo.ne]

lemma shortExact : ShortExact (pull P c.proj) (pull P c.incl) where
  inj n _ _ h := by
    ext i q
    rw [← val_pull_proj_hi, ← val_pull_proj_hi, h]
  surj n x := by
    refine ⟨⟨fun i q ↦ if h : c.keep i then x.val ⟨i, h⟩ q else 0, ?_⟩, ?_⟩
    · intro i q h
      split
      · exact x.supp _ _ h
      · rfl
    · ext i q
      simp [i.prop]; rfl
  exact n x := by
    constructor
    · intro h
      refine ⟨⟨fun i ↦ x.val i.val, fun _ ↦ x.supp _⟩, ?_⟩
      ext i q
      obtain ⟨j | j, rfl⟩ := c.equiv.surjective i
      · rw [equiv_inl, val_pull_proj_hi]
      · rw [equiv_inr, val_pull_proj_lo, ← val_pull_incl, h]
        rfl
    · rintro ⟨y, rfl⟩
      rw [← AddMonoidHom.comp_apply, ← Cx.comp_f, ← pull_comp, incl_proj, pull_zero]
      rfl

end Cut

variable (A) (P : Cᵒᵖ ⥤ Cx)

section vertex
variable (i : A.ι)

def atomHEquiv (h : A.deg i + k = n) :
    ((A.atom i).coh P).H n ≃+ (P.obj (op (A.X i))).H k :=
  ((single (A.X i)).HShift P h).trans (isoHEquiv (cohSingleIso P _) _)

variable (hi : A.BotDegree i)

/-- Restriction of a class to a bottom vertex. -/
def botRestr (hi : A.BotDegree i) (h : A.deg i + k = n) :
    (A.coh P).H n →+ (P.obj (op (A.X i))).H k :=
  (A.atomHEquiv P i h).toAddMonoidHom.comp ((pull P (A.botIncl i hi)).H n)

@[simp] lemma val_pull_botIncl (x : (A.coh P).E n) (u : Unit) (q) :
    ((pull P (A.botIncl i hi)).f n x).val u q = x.val i q := by
  simp [(A.botIncl_spot i hi u).toRow.val_pull]

end vertex

variable {A}

end AbcDConjecture.Transcendence.Cell
