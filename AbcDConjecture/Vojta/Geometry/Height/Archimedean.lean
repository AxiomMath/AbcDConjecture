/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.ModelHeight
public import AbcDConjecture.Vojta.Geometry.Height.Metric
public import AbcDConjecture.Vojta.Geometry.Height.WeilProperties
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Geo.An.Conj
import AbcDConjecture.Transcendence.Geo.An.Separated
import AbcDConjecture.Transcendence.Geo.An.Proper
import AbcDConjecture.Vojta.Geometry.Scheme.Separated
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous Hermitian metrics on a proper scheme over a number field

Local inverse frames give nonnegative continuous metrics supported in trivializing opens.
A finite sum gives a positive metric everywhere, and adding its complex conjugate makes it
invariant. At an adelic center, its price differs by a bounded amount from a local frame.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology NumberField
open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (pt Line Raw)
open AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.Geometry.HermitianMetric

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {L : Line X}

/-- A proper scheme over a number field has compact absolute complex point space. -/
lemma compact (π : X ⟶ Sp K) [IsProper π] : CompactSpace (pt X ℂ) := by
  have : Finite (pt (Sp K) ℂ) := Finite.of_equiv _ Sp.ptEquiv.symm
  exact ⟨(Scheme.Hom.isProperMap_pt π).isCompact_preimage isCompact_univ⟩

private def Good (L : Line X) (w : pt X ℂ → ℝ) :=
  ∀ {y : pt X ℂ} {s : Raw X}, L.RegAt y.support s →
    ContinuousAt (fun z : pt X ℂ => w z * ‖z.eval s‖) y

private lemma local_metric [CompactSpace (pt X ℂ)] [T2Space (pt X ℂ)]
    (L : Line X) (x : pt X ℂ) :
    ∃ w : pt X ℂ → ℝ, Good L w ∧ (∀ y, 0 ≤ w y) ∧ ∀ᶠ y in 𝓝 x, 0 < w y := by
  obtain ⟨t, ht⟩ := (L⁻¹).exists_frame' x.support
  obtain ⟨U, hU, ht⟩ := ht.exists_regOn
  obtain ⟨b, hb, hx, hn⟩ := exists_tsupport_one_of_isOpen_isClosed
    (U.isOpen.preimage pt.continuous_support) isClosed_closure.isCompact
    (show IsClosed {x} from isClosed_singleton) (Set.singleton_subset_iff.mpr hU)
  refine ⟨fun y => b y * ‖y.eval t‖, ?_, fun y => mul_nonneg (hn y).1 (norm_nonneg _), ?_⟩
  · intro y s hs
    by_cases hy : y ∈ tsupport b
    · have hr := (ht (hb hy)).mul hs
      rw [inv_mul_cancel] at hr
      simp only [mul_assoc, ← norm_mul, ← map_mul]
      exact b.continuous.continuousAt.mul (pt.continuousAt_eval hr.scheme).norm
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · have : 0 < b x := (show b x = 1 from hx rfl).symm ▸ zero_lt_one
    filter_upwards [b.continuous.continuousAt.eventually (lt_mem_nhds this)] with y hy
    exact mul_pos hy (norm_pos_iff.mpr (t.isUnit.map y.eval).ne_zero)

/-- Existence of a positive conjugation-invariant continuous metric. -/
lemma exists_metric (π : X ⟶ Sp K) [IsProper π] (L : Line X) :
    Nonempty (HermitianMetric L) := by
  have := compact π
  have := sep_of_sep π
  choose w hw hn hp using local_metric L
  obtain ⟨J, _, hJ⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | 0 < w x y}) (fun x _ => hp x)
  let v (y) := ∑ x ∈ J, w x y
  have pos (y) : 0 < v y :=
    Finset.sum_pos' (fun x _ => hn x y) (by simpa using hJ (Set.mem_univ y))
  have good : Good L v := by
    intro y s hs
    simp only [v, Finset.sum_mul]
    exact tendsto_finsetSum J (fun x _ => hw x hs)
  refine ⟨⟨fun y => v y + v y.conj, fun _ => add_pos (pos _) (pos _), fun y => ?_, ?_⟩⟩
  · change _ + v y.conj.conj = _
    rw [pt.conj_conj]
    exact add_comm ..
  · intro y s hs _
    simp only [add_mul]
    refine (good hs).add ?_
    have hs' : L.RegAt y.conj.support s := by simpa only [pt.support_conj] using hs
    simpa [Function.comp_def, pt.conj, pt.eval_map] using
      (good hs').comp pt.continuous_conj.continuousAt

section

variable {F G : Type} [Field F] [Field G]

/-- Archimedean price of the fiber basis. -/
def price (m : HermitianMetric L) (x : pt X F) (w : InfinitePlace F) : ℝ :=
  -Real.log (m.scale (x.map w.embedding))

lemma price_mk (m : HermitianMetric L) (x : pt X F) (e : F →+* ℂ) :
    m.price x (.mk e) = -Real.log (m.scale (x.map e)) := by
  unfold price
  rcases InfinitePlace.embedding_mk_eq e with h | h
  · rw [h]
  · rw [h, show ComplexEmbedding.conjugate e = (starRingEnd ℂ).comp e from rfl,
      ← pt.map_map, m.conj]

lemma price_map (m : HermitianMetric L) (x : pt X F) (f : F →+* G) (w : InfinitePlace G) :
    m.price (x.map f) w = m.price x (w.comap f) := by
  rw [← w.mk_embedding, InfinitePlace.comap_mk, price_mk, price_mk, pt.map_map]

end

/-- The logarithmic norm of a frame at an archimedean center differs from the price by a
bounded function. -/
lemma frame (S : CenterSpec) (m : HermitianMetric L)
    (π : X ⟶ Sp K) [IsProper π]
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, pt X (F i)) (w : ∀ i, InfinitePlace (F i))
    {c : X} (hc : IsCenter u x (fun i => .inf (w i)) c)
    {s : Raw X} (hs : L.RegAt c s) (hn : IsUnit (s c)) :
    AdNear u (fun i => .inf (w i)) (fun i => m.price (x i) (w i))
      (fun i => Real.log ((Place.inf (w i)).abv ((x i).eval s))) := by
  have := compact π
  have := sep_of_sep π
  let y (i) := (x i).map (w i).embedding
  have eq (i) (t : Raw X) :
      ‖(y i).eval t‖ = (Place.inf (w i)).abv ((x i).eval t) := by
    unfold y
    rw [pt.eval_map, InfinitePlace.norm_embedding_eq]
    rfl
  let z := (u.map y).lim
  have hz : Tendsto y u (𝓝 z) := (u.map y).le_nhds_lim
  have sp : c ⤳ z.support := by
    refine S.specializes hc ?_ ?_
    · simpa only [Function.comp_def, y, pt.support_map] using
        (pt.continuous_support.tendsto z).comp hz
    · intro t ht
      obtain ⟨B, hB⟩ := ((pt.continuousAt_eval ht).tendsto.comp hz).norm.isBoundedUnder_le
      refine ⟨Finsupp.single none (Real.log B), ?_⟩
      change ∀ᶠ i in u, ‖(y i).eval t‖ ≤ B at hB
      filter_upwards [hB] with i hi
      rw [← eq, Place.base_inf, Finsupp.single_eq_same]
      exact hi.trans (Real.le_exp_log B)
  obtain ⟨t, ht⟩ := L.exists_frame' z.support
  have ht' : L.RegAt c (t : Raw X) := (ht.eventually.filter_mono sp).self_of_nhds
  refine AdNear.trans ?_ (hc.change_frame ht' (Pi.isUnit_iff.mp t.isUnit c) hs hn)
  have ne (a : pt X ℂ) : ‖a.eval t‖ ≠ 0 := norm_ne_zero_iff.mpr (t.isUnit.map a.eval).ne_zero
  have cont := m.continuous ht (Pi.isUnit_iff.mp t.isUnit z.support)
  obtain ⟨B, hB⟩ :=
    ((cont.log (mul_ne_zero (m.pos z).ne' (ne z))).tendsto.comp hz).abs.isBoundedUnder_le
  change ∀ᶠ i in u, |Real.log (m.scale (y i) * ‖(y i).eval t‖)| ≤ B at hB
  refine ⟨Finsupp.single none B, ?_⟩
  filter_upwards [hB] with i hi
  rw [price, ← eq, sub_eq_add_neg, ← neg_add, abs_neg,
    ← Real.log_mul (m.pos _).ne' (ne _), Place.base_inf, Finsupp.single_eq_same]
  exact hi

end AbcDConjecture.Vojta.Geometry.HermitianMetric
