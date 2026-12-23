/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.An.LocMap
public import AbcDConjecture.Transcendence.Geo.Analytic.Chart

/-!
# Open immersions as holomorphic charts

An open immersion induces a holomorphic chart whose source is the entire domain and whose
image is the target of the chart. This holds both for absolute complex points and for fibers
over a fixed complex point of the base.
-/

@[expose] public noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open _root_.CategoryTheory Topology Filter AbcDConjecture.Transcendence.Analytic

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{0}} (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

/-- An open immersion gives a holomorphic chart on absolute complex points. -/
def ptOpenChart [IsOpenImmersion f] [Nonempty (X.pt ℂ)] : Chart (X.pt ℂ) (Y.pt ℂ) where
  toOpenPartialHomeomorph := f.isOpenEmbedding_pt.toOpenPartialHomeomorph f.pt
  regOn x _ := f.regAt_pt x
  regOn_symm := by
    let e := f.isOpenEmbedding_pt.toOpenPartialHomeomorph (f.pt : X.pt ℂ → _)
    intro x hx
    exact f.regAt_pt_comp_iff.mp (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))

/-- An open immersion over the base gives a holomorphic chart on relative complex points. -/
def anOpenChart [IsOpenImmersion f] [Nonempty (π.An s)] (w : f ≫ π' = π) :
    Chart (π.An s) (π'.An s) where
  toOpenPartialHomeomorph := (f.isOpenEmbedding_an w).toOpenPartialHomeomorph (f.an w)
  regOn x _ := f.regAt_an w x
  regOn_symm := by
    let e := (f.isOpenEmbedding_an w).toOpenPartialHomeomorph (f.an (s := s) w)
    intro x hx
    exact (f.regAt_an_comp_iff w).mp (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))

variable [IsOpenImmersion f]

section

variable [Nonempty (X.pt ℂ)]

@[simp] theorem ptOpenChart_source : f.ptOpenChart.source = Set.univ := rfl

@[simp] theorem ptOpenChart_target : f.ptOpenChart.target = Set.range f.pt :=
  f.isOpenEmbedding_pt.toOpenPartialHomeomorph_target _

@[simp] theorem coe_ptOpenChart : (f.ptOpenChart : X.pt ℂ → Y.pt ℂ) = f.pt := rfl

end

section

variable [Nonempty (π.An s)] (w : f ≫ π' = π)

@[simp] theorem anOpenChart_source :
    (f.anOpenChart (s := s) w).source = Set.univ := rfl

@[simp] theorem anOpenChart_target :
    (f.anOpenChart (s := s) w).target = Set.range (f.an w) :=
  (f.isOpenEmbedding_an w).toOpenPartialHomeomorph_target _

@[simp] theorem coe_anOpenChart :
    (f.anOpenChart w : π.An s → π'.An s) = f.an w := rfl

end

end AlgebraicGeometry.Scheme.Hom

end AbcDConjecture
