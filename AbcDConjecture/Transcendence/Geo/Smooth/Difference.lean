/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Smooth.Affine
public import AbcDConjecture.Transcendence.Geo.Smooth.NilLift
public import AbcDConjecture.Transcendence.Geo.Smooth.Tangent

/-! # Finite differences and partial derivatives in étale coordinates; critical points

Given a regular function `g` on `X`, on `X ×_S X`, locally along the diagonal,

  `g(x₁) - g(x₂) = ∑ i, (zᵢ(x₁) - zᵢ(x₂)) uᵢ(x₁,x₂)`

for étale coordinates `z` over `S`. Restricting `uᵢ` to the diagonal gives the `i`th partial
derivative, proving regularity of the stalkwise partial derivatives.

The critical point and nondegenerate critical point conditions are expressed on tangent
vectors. They are compatible with base change and étale maps, and have coordinate descriptions
on a chart.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory Limits Filter Topology

universe u

namespace RingHom

open _root_.RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]
  {ι : Type*} {f : R →+* A} {z : ι → A}

open Classical in
/-- Partial derivative in the chart `z`, or 0 outside the formal chart case. -/
def partDeriv (f : R →+* A) (z : ι → A) (i : ι) : f.Tangent (RingHom.id A) :=
  if h : f.FormalChart z then
    ((h.bijective_evalPi (RingHom.id A)).2 (fun j ↦ if i = j then 1 else 0)).choose
  else 0

lemma FormalChart.partDeriv_coord [inst : DecidableEq ι] (h : f.FormalChart z) (i j : ι) :
    f.partDeriv z i (z j) = if i = j then 1 else 0 := by
  rw [partDeriv, dite_eq_left h]
  obtain rfl : inst = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim ..
  exact congrFun ((h.bijective_evalPi (RingHom.id A)).2
    (fun j ↦ @ite _ (i = j) (Classical.propDecidable _) 1 0)).choose_spec j

def partDir (f : R →+* A) (x : A →+* k) (z : ι → A) (i : ι) : f.Tangent x :=
  Tangent.map x (f.partDeriv z i)

lemma partDir_apply (x : A →+* k) (i : ι) (a : A) :
    f.partDir x z i a = x (f.partDeriv z i a) := rfl

lemma FormalChart.partDir_coord [DecidableEq ι] (h : f.FormalChart z) (x : A →+* k) (i j : ι) :
    f.partDir x z i (z j) = if i = j then 1 else 0 := by
  rw [partDir_apply, h.partDeriv_coord]
  split <;> simp

lemma FormalChart.sum_smul_partDir [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) : ∑ i, v (z i) • f.partDir x z i = v := by
  classical
  exact h.unramCoord.ext_tangent fun i ↦ by simp [h.partDir_coord]

lemma FormalChart.tangent_eq_sum [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) (a : A) :
    v a = ∑ i, v (z i) * x (f.partDeriv z i a) := by
  simpa only [Tangent.sum_apply, Tangent.smul_apply, partDir_apply] using
    DFunLike.congr_fun (h.sum_smul_partDir v).symm a

lemma FormalChart.partDeriv_map {S B : Type*} [CommRing S] [CommRing B] {g : S →+* B}
    (h : f.FormalChart z) (a : R →+* S) (b : A →+* B) (sq : b.comp f = g.comp a)
    (hg : g.FormalChart (b ∘ z)) (i : ι) (c : A) :
    g.partDeriv (b ∘ z) i (b c) = b (f.partDeriv z i c) := by
  classical
  have : Tangent.push a b sq (RingHom.id_comp b) (g.partDeriv (b ∘ z) i) =
      f.partDir b z i :=
    h.unramCoord.ext_tangent fun j ↦ (hg.partDeriv_coord i j).trans (h.partDir_coord b i j).symm
  exact DFunLike.congr_fun this c

lemma Tangent.apply_eq_zero_of_mem_sq {x : A →+* k} (v : f.Tangent x)
    {a : A} (h : a ∈ RingHom.ker x ^ 2) : v a = 0 := by
  rw [sq] at h
  refine Submodule.smul_induction_on h (fun b hb c hc ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
  rw [smul_eq_mul, Tangent.leibniz, RingHom.mem_ker.mp hb, RingHom.mem_ker.mp hc]
  simp

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type*} {x : X}
  {A : Type u} [CommRing A] [IsLocalRing A] {p : X.pt A}

namespace Tangent

variable (v : f.Tangent p)

lemma raw_congr {s t : X.Raw} (h : s p.support = t p.support) :
    v.raw s = v.raw t := congrArg v h

@[simp] lemma raw_neg (s : X.Raw) : v.raw (-s) = -v.raw s := map_neg v (s _)

@[simp] lemma raw_sum (s : Finset ι) (t : ι → X.Raw) :
    v.raw (∑ i ∈ s, t i) = ∑ i ∈ s, v.raw (t i) := by simp [raw]

end Tangent

/-- Raw partial derivative as a derivation of raw rings. Useful on
the locus where `z` gives a chart. -/
def derivRaw (f : X ⟶ S) (z : ι → X.Raw) (i : ι) :
    f.rawMap.Tangent (RingHom.id X.Raw) :=
  .mk (fun g x ↦ ((f.stalkMap x).hom).partDeriv (fun j ↦ z j x) i (g x))
    (fun g h ↦ funext fun x ↦ map_add _ (g x) (h x))
    (fun g h ↦ funext fun x ↦ RingHom.Tangent.leibniz _ (g x) (h x))
    (fun r ↦ funext fun x ↦ RingHom.Tangent.base _ (r (f x)))

variable (f) (z : ι → X.Raw)

lemma derivRaw_apply (i : ι) (g : X.Raw) (x : X) :
    f.derivRaw z i g x = ((f.stalkMap x).hom).partDeriv (fun j ↦ z j x) i (g x) := rfl

/-- Tangent along a coordinate direction (if `z` gives a chart). -/
def coordDir (p : X.pt A) (i : ι) : f.Tangent p :=
  ((f.stalkMap p.support).hom).partDir p.evalOs (fun j ↦ z j p.support) i

lemma coordDir_raw (p : X.pt A) (i : ι) (g : X.Raw) :
    (f.coordDir z p i).raw g = p.eval (f.derivRaw z i g) := rfl

variable {f}

namespace Chart

lemma coordDir_raw_coord [DecidableEq ι]
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i j : ι) :
    (f.coordDir z p i).raw (z j) = if i = j then 1 else 0 :=
  c.formal.partDir_coord p.evalOs i j

variable {Y T : Scheme.{u}} {f' : Y ⟶ T} {y : Y}

end Chart

/-! ## Finite differences -/

open Scheme.pt

lemma Chart.eval_sub_mem (c : f.Chart x (fun i ↦ z i x))
    {B : Type u} [CommRing B] [IsLocalRing B] {r : A →+* B} [IsLocalHom r]
    {p q : X.pt A} (hx : p.support = x)
    (hr : p.map r = q.map r) (e : f.pt p = f.pt q) (g : X.Raw) :
    p.eval g - q.eval g ∈ Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i)) := by
  let I := Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i))
  have le : I ≤ RingHom.ker r := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
    apply RingHom.mem_ker.mpr
    rw [map_sub, ← eval_map, ← eval_map, hr, sub_self])
  let r' := Ideal.Quotient.lift I r (fun _ ha ↦ le ha)
  have := r'.domain_nontrivial
  let π := Ideal.Quotient.mk I
  have surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π surj
  have := IsLocalRing.of_surjective π surj
  have : IsLocalHom r' := ⟨by
    rintro a ha
    obtain ⟨b, rfl⟩ := surj a
    exact (IsUnit.of_map r b ha).map π⟩
  have : p.map π = q.map π := c.ext_local (p := r') z
    ((support_map ..).trans hx) (by rw [Scheme.pt.map_map, Scheme.pt.map_map]; exact hr)
    (by rw [pt_map, pt_map, e]) fun i ↦ by
      rw [eval_map, eval_map]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply Ideal.Quotient.eq.mp
  rw [← eval_map, ← eval_map, this]

variable {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}

lemma Chart.diff_mem (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    a.rawMap g (d x) - b.rawMap g (d x) ∈
      Ideal.span (Set.range fun i ↦ a.rawMap (z i) (d x) - b.rawMap (z i) (d x)) := by
  simpa only [eval_pt, eval_ptOs] using
    c.eval_sub_mem z (p := a.pt (W.ptOs (d x))) (q := b.pt (W.ptOs (d x))) (r := (d.stalkMap x).hom)
      (by rw [support_pt, support_ptOs, ← comp_apply, da]; rfl)
      (by rw [← pt_map, ← pt_map, ← pt_ptOs, ← pt_comp, ← pt_comp, da, db])
      (by rw [← pt_comp, ← pt_comp, e]) g

section fintype

variable [Fintype ι]

/-- Finite-difference identity at `y` expressing `g(a) - g(b)` as a linear
combination of the `zᵢ(a) - zᵢ(b)`. -/
def DifferenceAt (a b : W ⟶ X) (y : W) (z : ι → X.Raw) (g : X.Raw) (u : ι → W.Raw) : Prop :=
  a.rawMap g y - b.rawMap g y =
    ∑ i, (a.rawMap (z i) y - b.rawMap (z i) y) * u i y

lemma Chart.exists_difference (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    ∃ u : ι → W.Raw, (∀ i, W.RegAt (d x) (u i)) ∧ DifferenceAt a b (d x) z g u := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (W.presheaf.stalk (d x))).mp
    (c.diff_mem z e da db g)
  choose u hu eu using fun i ↦ W.exists_regAt (v i)
  refine ⟨u, hu, hv.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [smul_eq_mul, mul_comm, eu]

variable {z} {g : X.Raw} {u : ι → W.Raw}

lemma differenceAt_iff {y : W} : DifferenceAt a b y z g u ↔
    (a.rawMap g - b.rawMap g) y =
      (∑ i, (a.rawMap (z i) - b.rawMap (z i)) * u i) y := by
  simp [DifferenceAt]

lemma DifferenceAt.eventually {y : W} (h : DifferenceAt a b y z g u)
    (ha : a y = x) (hb : b y = x)
    (hz : ∀ i, X.RegAt x (z i)) (hg : X.RegAt x g) (hu : ∀ i, W.RegAt y (u i)) :
    ∀ᶠ y' in 𝓝 y, DifferenceAt a b y' z g u := by
  have reg {t} (ht : X.RegAt x t) : W.RegAt y (a.rawMap t - b.rawMap t) :=
    .sub (.map a y (ha.symm ▸ ht)) (.map b y (hb.symm ▸ ht))
  simp only [differenceAt_iff]
  refine (reg hg).eventuallyEq ?_ (differenceAt_iff.mp h)
  exact (W.regAtSubring y).sum_mem fun i _ ↦ (reg (hz i)).mul (hu i)

lemma DifferenceAt.raw_eq_sum (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (v : f.Tangent p) :
    v.raw g = ∑ i, v.raw (z i) * q.eval (u i) := by
  obtain ⟨w, hw⟩ := (bijective_prod_relD sq rfl sq.w.symm ha hb).2 (v, 0)
  obtain ⟨hwa, hwb⟩ := Prod.mk.inj hw
  have raw (t) : w.raw (a.rawMap t - b.rawMap t) = v.raw t := by
    rw [Tangent.raw_sub, ← relD_raw a (g := f) rfl ha,
      ← relD_raw b sq.w.symm hb, hwa, hwb, Tangent.zero_raw, sub_zero]
  rw [← raw, w.raw_congr (differenceAt_iff.mp h), Tangent.raw_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Tangent.raw_mul, map_sub, ← eval_pt, ← eval_pt, ha, hb, sub_self, zero_mul, zero_add,
      raw, mul_comm]

lemma DifferenceAt.eval_eq (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i : ι) :
    q.eval (u i) = p.eval (f.derivRaw z i g) := by
  classical
  rw [← coordDir_raw, h.raw_eq_sum sq ha hb]
  simp [c.coordDir_raw_coord z]

lemma DifferenceAt.diag_eq (sq : IsPullback a b f f)
    (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X)
    (h : DifferenceAt a b (d x) z g u)
    (c : f.Chart x (fun i ↦ z i x)) (i : ι) :
    d.rawMap (u i) x = f.derivRaw z i g x := by
  simpa only [eval_pt, eval_ptOs] using
    DifferenceAt.eval_eq (z := z) (g := g) (u := u) sq
      (q := d.pt (X.ptOs x)) (p := X.ptOs x)
      (by rw [← pt_comp, da, pt_id]) (by rw [← pt_comp, db, pt_id])
      (by rwa [support_pt, support_ptOs]) (by rwa [support_ptOs]) i

end fintype

lemma Chart.regAt_derivRaw [Finite ι] (c : f.Chart x (fun i ↦ z i x))
    (hz : ∀ i, X.RegAt x (z i)) {g : X.Raw} (hg : X.RegAt x g) (i : ι) :
    X.RegAt x (f.derivRaw z i g) := by
  let := Fintype.ofFinite ι
  suffices ∀ {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}, IsPullback a b f f →
      d ≫ a = 𝟙 X → d ≫ b = 𝟙 X → X.RegAt x (f.derivRaw z i g) from
    this (.of_hasPullback f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f)
  intro W a b d sq da db
  obtain ⟨u, hu, h⟩ := c.exists_difference z sq.w da db g
  refine ((hu i).map d x).congr ?_
  have ha : a (d x) = x := by rw [← comp_apply, da]; rfl
  have hb : b (d x) = x := by rw [← comp_apply, db]; rfl
  filter_upwards [c.eventually z hz, (d.continuous.tendsto x).eventually
    (h.eventually ha hb hz hg hu)] with y cy hy
  exact hy.diag_eq sq da db cy i

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {A : Type u} [CommRing A] [IsLocalRing A] {ι : Type*}

/-- Critical point (relative to `f`). For `f` smooth, this says that all
partial derivatives of `g` in local coordinates vanish at `p`. -/
def Critical (f : X ⟶ S) (p : X.pt A) (g : X.Raw) : Prop :=
  ∀ v : f.Tangent p, v.raw g = 0

/-- Nondegenerate critical point (relative to `f`). Intended for
field-valued points in the smooth locus of `f`; then the second condition
means the Hessian has trivial kernel. -/
@[mk_iff] structure Morse (f : X ⟶ S) (p : X.pt A) (g : X.Raw) : Prop where
  critical : f.Critical p g
  eq_zero (v : f.Tangent p) : f.Critical v.dualPt g → v = 0

variable {f : X ⟶ S} {p : X.pt A} {g g' : X.Raw}

lemma critical_congr (f : X ⟶ S) (e : g p.support = g' p.support) :
    f.Critical p g ↔ f.Critical p g' :=
  forall_congr' fun v ↦ by rw [v.raw_congr e]

lemma Critical.congr (h : f.Critical p g) (e : g p.support = g' p.support) :
    f.Critical p g' :=
  (f.critical_congr e).mp h

lemma Critical.add (h : f.Critical p g) (h' : f.Critical p g') :
    f.Critical p (g + g') :=
  fun v ↦ by rw [Tangent.raw_add, h v, h' v, zero_add]

lemma Critical.neg (h : f.Critical p g) : f.Critical p (-g) :=
  fun v ↦ by rw [Tangent.raw_neg, h v, neg_zero]

@[simp] lemma critical_neg : f.Critical p (-g) ↔ f.Critical p g :=
  ⟨fun h ↦ by simpa using h.neg, .neg⟩

@[simp] lemma critical_add_base (r : S.Raw) :
    f.Critical p (g + f.rawMap r) ↔ f.Critical p g := by
  simp [Critical]

lemma Morse.congr (h : f.Morse p g) (e : g p.support = g' p.support) :
    f.Morse p g' :=
  ⟨h.critical.congr e, fun v hv ↦ h.eq_zero v (hv.congr (by rw [v.support_dualPt, e]))⟩

lemma Morse.neg (h : f.Morse p g) : f.Morse p (-g) :=
  ⟨h.critical.neg, fun v hv ↦ h.eq_zero v (critical_neg.mp hv)⟩

@[simp] lemma morse_neg : f.Morse p (-g) ↔ f.Morse p g :=
  ⟨fun h ↦ by simpa using h.neg, .neg⟩

@[simp] lemma morse_add_base (r : S.Raw) :
    f.Morse p (g + f.rawMap r) ↔ f.Morse p g := by
  simp [morse_iff]

section map

variable {Y T : Scheme.{u}} {f' : Y ⟶ T} {p' : Y.pt A}

lemma Critical.map (h : f.Critical p g)
    (a : Y ⟶ X) (b : T ⟶ S) (sq : a ≫ f = f' ≫ b) (hp : a.pt p' = p) :
    f'.Critical p' (a.rawMap g) :=
  fun v ↦ by rw [← dPt_raw a b sq hp]; exact h _

variable {a : Y ⟶ X} {b : T ⟶ S}

variable {q : Y ⟶ S}

end map

end AlgebraicGeometry.Scheme.Hom

end AbcDConjecture
