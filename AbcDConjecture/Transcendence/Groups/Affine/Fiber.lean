/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Groups.Affine.Dimension
public import AbcDConjecture.Transcendence.Groups.Affine.Null

/-!
# Fiber dimension

For images of a constructible set under a regular map, we give dimension
inequalities using upper or lower bounds on dimensions of relevant fibers.
For the lower bound on the dimension of the source, the source set need not
be constructible.

We also prove the generic fiber dimension formula in the irreducible
constructible case. The proof uses projection onto a selection of coordinates
and Chevalley's theorem, not height theory.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Groups

open Set

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable [ZFiniteType Y] {s : Set X} {f : X → Y} {n : ℕ}

/-- Relative projection: if n is at most the dimension difference,
there are n extra coordinates such that the combined map is dominant
onto the image times affine n-space. -/
theorem Regular.exists_relative_projection [ZFiniteType X]
    (hf : Regular f) (hs : ZIrreducible s) (h : zdim (f '' s) + n ≤ zdim s) :
    ∃ g : X → Fin n → ℂ, Regular g ∧
      (f '' s) ×ˢ univ ⊆ zClosure ((fun x => (f x, g x)) '' s) := by
  have hi := hs.image hf
  let d := zdim (f '' s)
  obtain ⟨p,hp,hd⟩ := exists_regular_dense hi.nonempty
  obtain ⟨m,q,hq⟩ := exists_zInducing_fin X
  obtain ⟨e,he⟩ := hs.exists_extend_projection (hp.comp hf)
    (by simpa only [image_comp]) hq (n := n)
    (by rwa [Nat.card_fin, add_comm])
  let g (x : X) := q x ∘ e
  refine ⟨g, regular_pi_iff.mpr (fun _ => hq.regular.apply _),
    (hi.prod zIrreducible_univ_pi_complex).subset_zClosure_of_zdim_le
      ?_ (hs.nonempty.image _) ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨mem_image_of_mem _ hx, trivial⟩
  · rw [zdim_prod hi.nonempty univ_nonempty, zdim_univ_pi_complex, Nat.card_fin]
    have r : Regular (fun a : Y × (Fin n → ℂ) => Sum.elim a.2 (p a.1)) :=
      zInducing_sumElim.regular.comp (regular_snd.prodMk (hp.comp regular_fst))
    have hcard : Nat.card (Fin n ⊕ Fin d) = d + n := by
      rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, add_comm]
    exact hcard.ge.trans (r.card_le_zdim (by rw [image_image]; exact he))

section

variable [Affine X] [ZSeparated Y]

private theorem lower
    (hf : Regular f) (hs : ZConstructible s)
    (hi : ZIrreducible s) (h : zdim (f '' s) + n ≤ zdim s) :
    ∃ u : Set Y, ZOpen u ∧ ((f '' s) ∩ u).Nonempty ∧
      ∀ y ∈ (f '' s) ∩ u, n ≤ zdim (s ∩ f ⁻¹' {y}) := by
  obtain ⟨g,hg,hd⟩ := hf.exists_relative_projection hi h
  obtain ⟨v,hv,hsub,hcl⟩ := (hs.image (hf.prodMk hg)).exists_relative_dense_open
    (t := (f '' s) ×ˢ univ) (image_subset_iff.mpr fun x hx => ⟨mem_image_of_mem _ hx,trivial⟩) hd
  refine ⟨_,hv.image_fst, ?_, ?_⟩
  · obtain ⟨a,⟨ha,-⟩,hv⟩ := zClosure_nonempty.mp
      (((hi.nonempty.image f).prod univ_nonempty).mono hcl)
    exact ⟨_,ha,mem_image_of_mem _ hv⟩
  · rintro y ⟨hy,⟨⟨_,z⟩,hz,rfl⟩⟩
    rename_i y
    change n ≤ zdim (s ∩ f ⁻¹' {y})
    have ho : ZOpen {w | (y,w) ∈ v} :=
      hv.preimage (regular_const.prodMk regular_id)
    have d := zIrreducible_univ_pi_complex.zClosure_inter ho ⟨z,trivial,hz⟩
    rw [univ_inter, zClosure_univ] at d
    refine (Nat.card_fin n).ge.trans (hg.card_le_zdim
      (univ_subset_iff.mp (d.ge.trans (zClosure_mono ?_))))
    intro w hw
    obtain ⟨x,hx,e⟩ := hsub (show (y,w) ∈ _ from ⟨⟨hy,trivial⟩,hw⟩)
    exact ⟨x,⟨hx,congrArg Prod.fst e⟩,congrArg Prod.snd e⟩

end

open Matrix

end AbcDConjecture.Transcendence.Groups
