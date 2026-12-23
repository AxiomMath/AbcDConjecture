/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# Nonpositive curvature: paths

CAT(0) spaces are described by squared-distance comparison, without assuming completeness or
properness. The chord between two points is unique. There are polarization identities and
projections onto complete geodesically convex subsets.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

/-- CAT(0) comparison: squared distance is strongly convex on chords. -/
class Space (X : Type*) [MetricSpace X] : Prop where
  segment (a b : X) (t : I) : ∃ c : X, ∀ z : X,
    dist z c ^ 2 ≤ (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]

/-- Constant speed geodesic parametrization. -/
def chord (a b : X) (t : I) : X :=
  (Space.segment a b t).choose

theorem cn (a b : X) (t : I) (z : X) :
    dist z (chord a b t) ^ 2 ≤
      (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2 :=
  (Space.segment a b t).choose_spec z

variable {a b z : X} {t : I}

/-- Two upper bounds on distances force incidence. -/
theorem eq_chord (ha : dist z a ≤ t * dist a b)
    (hb : dist z b ≤ (1 - (t : ℝ)) * dist a b) : z = chord a b t := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) le_rfl
  have ha' := pow_le_pow_left₀ dist_nonneg ha 2
  have hb' := pow_le_pow_left₀ dist_nonneg hb 2
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  linear_combination (1 - (t : ℝ)) * ha' + (t : ℝ) * hb'

@[simp] theorem chord_zero (a b : X) : chord a b 0 = a := by
  symm
  exact eq_chord (by simp) (by simp)

@[simp] theorem chord_one (a b : X) : chord a b 1 = b := by
  symm
  exact eq_chord (by simp [dist_comm]) (by simp)

@[simp] theorem chord_same (a : X) (t : I) : chord a a t = a := by
  symm
  exact eq_chord (by simp) (by simp)

private theorem chord_endpoints (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b ∧
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ha : dist (chord a b t) a ≤ t * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self]
    exact le_of_eq (by ring)
  have hb : dist (chord a b t) b ≤ (1 - (t : ℝ)) * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self, dist_comm b a]
    exact le_of_eq (by ring)
  constructor
  · linarith [dist_triangle_left a b (chord a b t)]
  · linarith [dist_triangle_left a b (chord a b t)]

@[simp] theorem dist_chord_left (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b := (chord_endpoints a b t).1

@[simp] theorem dist_chord_right (a b : X) (t : I) :
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := (chord_endpoints a b t).2

@[simp] theorem chord_symm (a b : X) (t : I) :
    chord a b (σ t) = chord b a t := by
  apply eq_chord
  · rw [dist_chord_right, unitInterval.coe_symm_eq, sub_sub_cancel, dist_comm a b]
  · rw [dist_chord_left, unitInterval.coe_symm_eq, dist_comm a b]

theorem map_chord {f : X → Y} (hf : Isometry f) (a b : X) (t : I) :
    f (chord a b t) = chord (f a) (f b) t := by
  apply eq_chord <;> simp [hf.dist_eq]

@[simp] theorem dist_chord_time (a b : X) (s t : I) :
    dist (chord a b s) (chord a b t) = dist s t * dist a b := by
  rw [Subtype.dist_eq, Real.dist_eq]
  apply le_antisymm
  · refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_chord_left, dist_chord_right, mul_pow |(s : ℝ) - t|, sq_abs]
    exact le_of_eq (by ring)
  · have h := abs_dist_sub_le (chord a b s) (chord a b t) a
    rwa [dist_chord_left, dist_chord_left, ← sub_mul, abs_mul,
      abs_of_nonneg (dist_nonneg (x := a) (y := b))] at h

theorem dist_chord_tip (a b c : X) (t : I) :
    dist (chord a b t) (chord a c t) ≤ t * dist b c := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
  rw [dist_chord_left, dist_comm _ c]
  have h := cn a b t c
  rw [dist_comm c a, dist_comm c b] at h
  linear_combination (t : ℝ) * h

theorem dist_chord_le (a b c d : X) (t : I) :
    dist (chord a b t) (chord c d t) ≤ (1 - (t : ℝ)) * dist a c + t * dist b d := by
  refine (dist_triangle _ (chord c b t) _).trans (add_le_add ?_ (dist_chord_tip c b d t))
  simpa only [chord_symm, unitInterval.coe_symm_eq] using dist_chord_tip b a c (σ t)

theorem tendsto_chord {α : Type*} {l : Filter α}
    {f g : α → X} {r : α → I}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hr : Tendsto r l (𝓝 t)) :
    Tendsto (fun i => chord (f i) (g i) (r i)) l (𝓝 (chord a b t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h :
      Tendsto (fun i => ((1 - (r i : ℝ)) * dist (f i) a + r i * dist (g i) b) +
        dist (r i) t * dist a b) l (𝓝 0) := by
    have hr' := (continuous_subtype_val.tendsto t).comp hr
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hr').mul
      (tendsto_iff_dist_tendsto_zero.mp hf) |>.add
      (hr'.mul (tendsto_iff_dist_tendsto_zero.mp hg))).add
      ((tendsto_iff_dist_tendsto_zero.mp hr).mul_const (dist a b))
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro i
  exact (dist_triangle _ (chord a b (r i)) _).trans
    (add_le_add (dist_chord_le _ _ _ _ _) (dist_chord_time a b (r i) t).le)

@[fun_prop] theorem continuous_chord {α : Type*} [TopologicalSpace α]
    {f g : α → X} {r : α → I}
    (hf : Continuous f) (hg : Continuous g) (hr : Continuous r) :
    Continuous (fun i => chord (f i) (g i) (r i)) :=
  continuous_iff_continuousAt.mpr fun x =>
    tendsto_chord (hf.tendsto x) (hg.tendsto x) (hr.tendsto x)

def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem coe_halfTime : (halfTime : ℝ) = 1 / 2 := rfl
@[simp] theorem symm_halfTime : σ halfTime = halfTime := by ext; simp; norm_num

theorem chord_halfTime_symm (a b : X) : chord a b halfTime = chord b a halfTime := by
  simpa only [symm_halfTime] using chord_symm a b halfTime

/-- Closed under geodesic segments. -/
def Geoconvex (s : Set X) : Prop :=
  ∀ ⦃a : X⦄, a ∈ s → ∀ ⦃b : X⦄, b ∈ s → ∀ t, chord a b t ∈ s

namespace Geoconvex

variable {s u : Set X}

theorem closure (hs : Geoconvex s) : Geoconvex (closure s) := by
  intro a ha b hb t
  refine map_mem_closure₂ (f := fun x y => chord x y t) ?_ ha hb (fun _ hx _ hy => hs hx hy t)
  unfold Function.uncurry
  fun_prop

theorem closedBall (x : X) (r : ℝ) : Geoconvex (Metric.closedBall x r) := by
  intro a ha b hb t
  rw [Metric.mem_closedBall] at *
  have h := dist_chord_le a b x x t
  rw [chord_same] at h
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_sub_nonneg t
  linear_combination h + (1 - (t : ℝ)) * ha + (t : ℝ) * hb

theorem equalizer {f g : X → Y} (hf : Isometry f) (hg : LipschitzWith 1 g) :
    Geoconvex {x | f x = g x} := by
  intro a ha b hb t
  simp only [Set.mem_ofPred_eq] at *
  rw [map_chord hf]
  symm
  apply eq_chord
  · rw [hf.dist_eq, ha]
    simpa using hg.dist_le_mul (chord a b t) a
  · rw [hf.dist_eq, hb]
    simpa using hg.dist_le_mul (chord a b t) b

theorem fixed {f : X → X} (hf : LipschitzWith 1 f) :
    Geoconvex {x | f x = x} := by
  simpa [eq_comm] using equalizer isometry_id hf

end Geoconvex

/-- Polarization on two directed chords. -/
def cross (a b c d : X) : ℝ :=
  (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

omit [Space X] in
theorem cross_neg (a b c d : X) : cross a b d c = -cross a b c d := by
  simp only [cross]; ring

omit [Space X] in
@[simp] theorem cross_self (a b : X) : cross a b a b = dist a b ^ 2 := by
  simp only [cross, dist_self, dist_comm b a]
  ring

theorem cn_joint (a b c d : X) (t : I) :
    dist (chord a c t) (chord b d t) ^ 2 ≤
    (1 - (t : ℝ)) ^ 2 * dist a b ^ 2 + (t : ℝ) ^ 2 * dist c d ^ 2 +
      2 * (1 - (t : ℝ)) * t * cross a b c d := by
  refine (cn _ _ _ _).trans ?_
  rw [dist_comm _ b, dist_comm _ d]
  have hb := cn a c t b
  have hd := cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a, dist_comm d c] at hd
  unfold cross
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_sub_nonneg t
  linear_combination (1 - (t : ℝ)) * hb + (t : ℝ) * hd

private theorem polar {A B c : ℝ} (a : 0 < A) (b : 0 < B)
    (h : ∀ t : I, 0 ≤ (1 - (t : ℝ)) ^ 2 * A ^ 2 + (t : ℝ) ^ 2 * B ^ 2 +
      2 * (1 - (t : ℝ)) * t * -c) : c ≤ A * B := by
  let t : I := ⟨A / (A+B), unitInterval.div_mem a.le (by positivity) (by linarith)⟩
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  linear_combination h

theorem cross_le (a b c d : X) : cross a b c d ≤ dist a b * dist c d := by
  by_cases hab : a = b
  · subst b; simp only [cross, dist_self]; exact le_of_eq (by ring)
  by_cases hcd : c = d
  · subst d; simp only [cross, dist_self]; exact le_of_eq (by ring)
  refine polar (dist_pos.mpr hab) (dist_pos.mpr hcd) ?_
  intro t
  rw [dist_comm c d, ← cross_neg]
  exact (sq_nonneg _).trans (cn_joint _ _ _ _ _)

/-- Same chord inequality as squared distance. -/
def Quad (s : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ t : I,
    f (chord a b t) ≤ (1 - (t : ℝ)) * f a + t * f b -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {s : Set X} {f : X → ℝ}

theorem Quad.variance (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) :
    f a + dist a b ^ 2 ≤ f b := by
  suffices f a + (1 - 0) * dist a b ^ 2 ≤ f b by simpa using this
  refine le_of_tendsto (show Tendsto (fun t : ℝ => f a + (1 - t) * dist a b ^ 2)
    (𝓝[>] 0) (𝓝 (f a + (1 - 0) * dist a b ^ 2)) from
    (Continuous.continuousWithinAt (by fun_prop))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
  let t' : I := ⟨t, (show 0 < t from ht).le, ht'⟩
  have hh := (h (hs ha hb t')).trans (hf ha hb t')
  apply le_of_mul_le_mul_left _ (show 0 < t from ht)
  dsimp [t'] at hh
  linear_combination hh

theorem Quad.unique (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) (hle : f b ≤ f a) : b = a := by
  symm
  apply dist_le_zero.mp
  nlinarith [hf.variance hs ha h hb]

/-- Pythagorean projection. -/
structure Projects (s : Set X) (x p : X) : Prop where
  mem : p ∈ s
  sq_le : ∀ ⦃y⦄, y ∈ s → dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2

omit [Space X] in
theorem Projects.unique {x p y : X} (h : Projects s x p) (hy : y ∈ s)
    (hle : dist x y ≤ dist x p) : y = p := by
  symm
  apply dist_le_zero.mp
  nlinarith [h.sq_le hy, dist_nonneg (x:=x) (y:=y)]

/-- Defaults to the input if no strong projection exists. -/
def project (s : Set X) (x : X) : X := by
  classical
  exact if h : ∃ p, Projects s x p then h.choose else x

end AbcDConjecture.Transcendence.Schanuel.CAT

namespace Isometry

export AbcDConjecture.Transcendence.Schanuel.CAT (map_chord)

end Isometry
