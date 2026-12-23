/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.Clean
public import AbcDConjecture.Transcendence.Geo.Resolution.IdealFiltration
import AbcDConjecture.Transcendence.Geo.Smooth.RingTangentDefs
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BoundedOrder.Lattice
import Mathlib.Order.Defs.Lattice
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

/-! # Order in a clean flag

Order along a clean center is measured by ideal powers modulo the ideal of the ambient clean
subspace. The Euler identity detects sharp order by derivations; this implies additivity of
order under multiplication and yields the transversality criterion for clean sections.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

open AbcDConjecture
open scoped BigOperators

section Ideals

variable {R : Type*} [CommRing R] {H C I : Ideal R} {a : R} {n m : ℕ}

/-- The ideal defining the ambient subspace lies in every step of the filtration. -/
lemma le_fil : H ≤ fil H C n := le_sup_left

/-- Powers of the center lie in the corresponding filtration step. -/
lemma pow_le_fil : C ^ n ≤ fil H C n := le_sup_right

/-- The filtration is trivial if the ideal of the ambient subspace is the unit ideal. -/
lemma fil_top_left : fil ⊤ C n = ⊤ := top_sup_eq _

/-- Induction on a filtration step using a family generating the center modulo `H`. -/
lemma fil_gen_induction {ι : Type*} {v : ι → R} (he : H ⊔ Ideal.span (Set.range v) = C)
    {p : R → Prop} (base : ∀ x ∈ H, p x) (step : ∀ i x, x ∈ fil H C n → p (v i * x))
    (add : ∀ x y, p x → p y → p (x + y)) (ha : a ∈ fil H C (n + 1)) : p a := by
  rw [fil_succ] at ha
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
  refine add _ _ (base x hx) (Submodule.smul_induction_on hy ?_ add)
  intro r hr t ht
  rw [← he] at hr
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hr
  rw [smul_eq_mul, add_mul]
  refine add _ _ (base _ (H.mul_mem_right _ hu)) ?_
  revert t
  refine Submodule.span_induction (R := R)
    (p := fun w _ => ∀ t ∈ fil H C n, p (w * t)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨i, rfl⟩
    exact step i
  · intro t _
    rw [zero_mul]
    exact base _ H.zero_mem
  · intro a b _ _ ha hb t ht
    rw [add_mul]
    exact add _ _ (ha t ht) (hb t ht)
  · intro s b _ hb t ht
    rw [smul_eq_mul, mul_comm s, mul_assoc]
    exact hb _ (Ideal.mul_mem_left _ _ ht)

/-- The filtration modulo `H` is separated in a Noetherian local ring when the center is proper. -/
lemma fil_sep [IsLocalRing R] [IsNoetherianRing R] (ne : C ≠ ⊤)
    (ha : ∀ n, a ∈ fil H C n) : a ∈ H := by
  by_cases he : H = ⊤
  · rw [he]; trivial
  have : Nontrivial (R ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr he
  have : IsLocalRing (R ⧸ H) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk H) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hp : C.map (Ideal.Quotient.mk H) ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.map_maximalIdeal_lt_top (Ideal.Quotient.mk H)).ne
      (Ideal.map_mono (IsLocalRing.le_maximalIdeal ne))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hp]
  refine Ideal.mem_iInf.mpr fun n => ?_
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk H) (ha n)
  rwa [fil, Ideal.map_sup, Ideal.map_quotient_self, Ideal.map_pow, bot_sup_eq] at this

/-- Every element outside `H` has exact order along a proper center. -/
lemma exists_sharp [IsLocalRing R] [IsNoetherianRing R] (ne : C ≠ ⊤) (ha : a ∉ H) :
    ∃ n, Sharp H C n a := by
  by_contra! hn
  apply ha
  apply fil_sep ne
  intro n
  induction n with
  | zero => rw [fil_zero]; trivial
  | succ n ih => by_contra hm; exact hn n ⟨ih, hm⟩

/-- An ideal has exact order `n` if it lies in the `n`th filtration step but not the next. -/
structure Grade (H C : Ideal R) (n : ℕ) (I : Ideal R) : Prop where
  /-- Every element has order at least `n`. -/
  le : I ≤ fil H C n
  /-- Not every element has order at least `n + 1`. -/
  not_le : ¬ I ≤ fil H C (n + 1)

lemma Grade.exists_sharp (g : Grade H C n I) :
    ∃ a ∈ I, Sharp H C n a := by
  by_contra! hn
  apply g.not_le
  intro x hx
  by_contra hx'
  exact hn x hx ⟨g.le hx, hx'⟩

lemma Sharp.grade (ha : Sharp H C n a) (hi : I ≤ fil H C n) (hm : a ∈ I) :
    Grade H C n I :=
  ⟨hi, fun h => ha.notMem (h hm)⟩

lemma Grade.le_fil_iff (g : Grade H C n I) :
    I ≤ fil H C m ↔ m ≤ n :=
  ⟨fun h => not_lt.mp fun hn => g.not_le (h.trans (fil_anti hn)),
    fun h => g.le.trans (fil_anti h)⟩

lemma Grade.unique (g : Grade H C n I) (g' : Grade H C m I) : n = m :=
  (g'.le_fil_iff.mp g.le).antisymm (g.le_fil_iff.mp g'.le)

lemma Grade.not_le_left (g : Grade H C n I) : ¬ I ≤ H :=
  fun h => g.not_le (h.trans le_fil)

lemma Grade.sup_left (g : Grade H C n I) : Grade H C n (H ⊔ I) :=
  ⟨sup_le le_fil g.le, fun h => g.not_le (le_sup_right.trans h)⟩

/-- The order of a principal ideal is the order of its generator. -/
lemma grade_span_singleton : Grade H C n (Ideal.span {a}) ↔ Sharp H C n a := by
  constructor
  · intro g
    exact ⟨(Ideal.span_singleton_le_iff_mem _).mp g.le,
      mt (Ideal.span_singleton_le_iff_mem _).mpr g.not_le⟩
  · intro h
    exact h.grade ((Ideal.span_singleton_le_iff_mem _).mpr h.mem) (Ideal.mem_span_singleton_self _)

lemma grade_zero_iff (le : H ≤ C) : Grade H C 0 I ↔ ¬ I ≤ C := by
  conv_rhs => rw [← fil_one le]
  exact ⟨Grade.not_le, fun h => ⟨by rw [fil_zero]; exact le_top, h⟩⟩

lemma grade_top (le : H ≤ C) (ne : C ≠ ⊤) : Grade H C 0 ⊤ :=
  (grade_zero_iff le).mpr (mt top_unique ne)

lemma exists_grade [IsLocalRing R] [IsNoetherianRing R] (ne : C ≠ ⊤) (hn : ¬ I ≤ H) :
    ∃ n, Grade H C n I := by
  by_contra! bad
  have le (n) : I ≤ fil H C n := by
    induction n with
    | zero => rw [fil_zero]; exact le_top
    | succ n ih => by_contra hi; exact bad n ⟨ih, hi⟩
  exact hn fun a ha => fil_sep ne fun n => le n ha

lemma exists_grade_of_not_le [IsLocalRing R] [IsNoetherianRing R] (hi : ¬ I ≤ fil H C n) :
    ∃ m < n, Grade H C m I := by
  have ne : C ≠ ⊤ := fun e => hi (by rw [e, fil_top_right]; exact le_top)
  obtain ⟨m, g⟩ := exists_grade ne (show ¬ I ≤ H from fun h => hi (h.trans le_fil))
  exact ⟨m, not_le.mp (mt g.le_fil_iff.mpr hi), g⟩

end Ideals

variable {k : Type} [Field k] [CharZero k]
variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A} {n m : ℕ}

/-- A clean flag consists of two nested neat ideals. -/
structure Flag (H C : Ideal P.A) : Prop where
  /-- The ambient subspace is neat. -/
  left : Neat H
  /-- The center is neat. -/
  right : Neat C
  /-- The ideal of the ambient subspace is contained in the ideal of the center. -/
  le : H ≤ C

private lemma diff_mem_pow (δ : P.Diff) (ha : a ∈ C ^ (n + 1)) : δ a ∈ C ^ n := by
  induction n generalizing a with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ'] at ha
    refine Submodule.smul_induction_on ha (fun b hb c hc => ?_)
      (fun _ _ hb hc => by rw [map_add]; exact Ideal.add_mem _ hb hc)
    rw [smul_eq_mul, RingHom.Tangent.leibniz]
    simp only [RingHom.id_apply]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ hc)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hb (ih hc)

/-- A derivation preserving `H` lowers the filtration index by at most one. -/
lemma Logs.fil {δ : P.Diff} (h : Logs δ H)
    (ha : a ∈ fil H C (n + 1)) : δ a ∈ Resolution.fil H C n := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add]
  exact Ideal.add_mem _ (le_fil (h hx)) (pow_le_fil (diff_mem_pow δ hy))

lemma Neat.flag_m (h : Neat H) (ne : H ≠ ⊤) : Flag H P.m :=
  ⟨h, P.neat_m, IsLocalRing.le_maximalIdeal ne⟩

/-- A proper clean flag admits coordinates generating `H` and extending to generators of `C`. -/
lemma Flag.coords (h : Flag H C) (ne : C ≠ ⊤) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (z : ι → P.A) (v : κ → P.A),
      Ideal.span (Set.range z) = H ∧ H ⊔ Ideal.span (Set.range v) = C ∧ P.Coord (Sum.elim z v) := by
  obtain ⟨⟨_, hh⟩, ⟨_, hc⟩, le⟩ := h
  obtain ⟨z, hz, rfl⟩ := hh (ne_top_of_le_ne_top ne le)
  obtain ⟨κ, _, v, _, he, he'⟩ := hc.extend ne hz le
  exact ⟨_, _, inferInstance, inferInstance, z, v, rfl, he, he'⟩

/-! ## Euler's identity -/

/-- The Euler derivation acts by multiplication by `n` modulo the next filtration step. -/
lemma euler {ι : Type} {v : ι → P.A} (he : H ⊔ Ideal.span (Set.range v) = C)
    (E : P.Diff) (hl : Logs E H) (hE : ∀ x, E x ∈ C) (hv : ∀ i, E (v i) = v i)
    (ha : a ∈ fil H C n) :
    E a - n * a ∈ fil H C (n + 1) := by
  have le : H ≤ C := le_sup_left.trans he.le
  induction n generalizing a with
  | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero, fil_one le] using hE a
  | succ n ih =>
    refine fil_gen_induction he
      (p := fun a => E a - ((n + 1 : ℕ) : P.A) * a ∈ fil H C (n + 1 + 1)) ?_ ?_ ?_ ha
    · intro x hx
      exact le_fil (H.sub_mem (hl hx) (H.mul_mem_left _ hx))
    · intro i x hx
      have : E (v i * x) - ((n + 1 : ℕ) : P.A) * (v i * x) = (E x - n * x) * v i := by
        rw [RingHom.Tangent.leibniz, hv]
        simp only [RingHom.id_apply, Nat.cast_succ]
        ring
      rw [this]
      refine mul_mem_fil (ih hx) ?_
      rw [fil_one le, ← he]
      exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))
    · intro x y hx hy
      rw [map_add, mul_add, add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

/-- Differential detection of symbols, using the Euler field. -/
lemma Flag.detect (h : Flag H C) (ha : Sharp H C (n + 1) a) :
    ∃ δ : P.Diff, Logs δ H ∧ Sharp H C n (δ a) := by
  classical
  by_contra! bad
  obtain ⟨ι, κ, _, _, z, v, rfl, he, hv⟩ := h.coords ha.proper
  let := Fintype.ofFinite κ
  choose d hd using fun i : κ => hv.diff (Sum.elim 0 (fun j => if i = j then 1 else 0))
  have dl (i) : Logs (d i) (Ideal.span (Set.range z)) :=
    logs_gen fun j => by
      rw [show d i (z j) = 0 from hd i (.inl j)]
      exact Ideal.zero_mem _
  have vc (i) : v i ∈ C := he ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))
  let E : P.Diff := ∑ i, v i • d i
  have eq (x) : E x = ∑ i, v i * d i x := by simp [E]
  have ea : E a ∈ fil (Ideal.span (Set.range z)) C (n + 1 + 1) := by
    rw [eq]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [mul_comm]
    refine mul_mem_fil ?_ (by rw [fil_one h.le]; exact vc i)
    by_contra hn
    exact bad _ (dl i) ⟨(dl i).fil ha.mem, hn⟩
  apply ha.notMem
  apply (Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero n))).mp
  suffices E a - ((n + 1 : ℕ) : P.A) * a ∈ fil (Ideal.span (Set.range z)) C (n + 1 + 1) by
    simpa using Ideal.sub_mem _ ea this
  refine euler he E ?_ ?_ ?_ ha.mem
  · intro x hx; rw [eq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (dl i hx)
  · intro x; rw [eq]
    exact C.sum_mem fun i _ => C.mul_mem_right _ (vc i)
  · intro j
    have this (i) : d i (v j) = if i = j then 1 else 0 := hd i (.inr j)
    simp [eq, this]

/-! ## Products

Very roughly, a symbol killed in a product can be squared so as to
kill a derivative of the other factor, whose degree is lower.
Iterating, some power kills a nonzero scalar, so must vanish
(we check multiplication by scalars separately). This reduces to
excluding nilpotents, which we also do by induction.
-/

private lemma scalar_mul (h : Flag H C) (hc : C.IsPrime)
    (ha : a ∉ C) (hb : Sharp H C n b) :
    Sharp H C n (a * b) := by
  induction n generalizing b with
  | zero =>
    rw [sharp_zero_iff h.le] at *
    exact fun hm => (hc.mem_or_mem hm).elim ha hb
  | succ n ih =>
    refine ⟨Ideal.mul_mem_left _ _ hb.mem, fun hm => ?_⟩
    obtain ⟨δ, hl, hd⟩ := h.detect hb
    apply (ih hd).notMem
    have := hl.fil hm
    rw [RingHom.Tangent.leibniz] at this
    simpa only [RingHom.id_apply, Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hb.mem)]
      using this

private def reduced_sym (H C : Ideal P.A) (n : ℕ) (a : P.A) : Prop :=
  ∀ r, Sharp H C (r * n) (a ^ r)

private lemma reduced_mul (h : Flag H C) (hc : C.IsPrime)
    (hr : reduced_sym H C n a) (hb : Sharp H C m b) :
    Sharp H C (n + m) (a * b) := by
  have ha : Sharp H C n a := by simpa only [one_mul, pow_one] using hr 1
  induction m generalizing a b n with
  | zero =>
    rw [add_zero, mul_comm]
    exact scalar_mul h hc ((sharp_zero_iff h.le).mp hb) ha
  | succ m ih =>
    cases n with
    | zero =>
      rw [zero_add]
      exact scalar_mul h hc ((sharp_zero_iff h.le).mp ha) hb
    | succ n =>
      refine ⟨mul_mem_fil ha.mem hb.mem, fun hm => ?_⟩
      obtain ⟨δ, hl, hd⟩ := h.detect hb
      have hr' : reduced_sym H C (2 * (n + 1)) (a ^ 2) := by
        intro r
        rw [← pow_mul, ← mul_assoc, mul_comm r 2]
        exact hr _
      apply (ih hr' hd (hr 2)).notMem
      have e : a ^ 2 * δ b = a * δ (a * b) - a * b * δ a := by
        rw [RingHom.Tangent.leibniz]
        simp only [RingHom.id_apply]
        ring
      rw [e]
      apply Ideal.sub_mem
      · exact fil_mem_weaken (by omega) (mul_mem_fil ha.mem (hl.fil hm))
      · exact fil_mem_weaken (by omega) (mul_mem_fil hm (hl.fil ha.mem))

private lemma reduced_of_sharp (h : Flag H C) (hc : C.IsPrime)
    (ha : Sharp H C n a) :
    reduced_sym H C n a := by
  induction n generalizing a with
  | zero =>
    intro r
    rw [mul_zero, sharp_zero_iff h.le]
    exact fun hm => ((sharp_zero_iff h.le).mp ha) (hc.mem_of_pow_mem _ hm)
  | succ n ih =>
    obtain ⟨δ, hl, hd⟩ := h.detect ha
    intro r
    induction r with
    | zero =>
      rw [zero_mul, pow_zero, sharp_zero_iff h.le]
      exact fun hm => hc.ne_top (C.eq_top_iff_one.mpr hm)
    | succ r hr =>
      refine ⟨pow_mem_fil ha.mem _, fun hm => ?_⟩
      apply (reduced_mul h hc (ih hd) hr).notMem
      have hmem := hl.fil hm
      rwa [δ.pow_step, mul_assoc, Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero r)),
        mul_comm _ (δ a), show (r + 1) * (n + 1) = n + r * (n + 1) + 1 by ring] at hmem

private lemma sharp_product (h : Flag H C) (hc : C.IsPrime)
    (ha : Sharp H C n a) (hb : Sharp H C m b) :
    Sharp H C (n + m) (a * b) :=
  reduced_mul h hc (reduced_of_sharp h hc ha) hb

/-- A proper neat ideal is prime. -/
lemma Neat.isPrime (h : Neat H) (ne : H ≠ ⊤) : H.IsPrime := by
  refine ⟨ne, fun {a b} hm => ?_⟩
  by_contra! hn
  obtain ⟨n, ha⟩ := exists_sharp (IsLocalRing.maximalIdeal.isMaximal P.A).ne_top hn.1
  obtain ⟨m, hb⟩ := exists_sharp (IsLocalRing.maximalIdeal.isMaximal P.A).ne_top hn.2
  exact (sharp_product (h.flag_m ne) inferInstance ha hb).notMem (le_fil hm)

/-- The local ring of a place is a domain, since the zero ideal is neat and proper. -/
instance : IsDomain P.A :=
  have : (⊥ : Ideal P.A).IsPrime := neat_bot.isPrime bot_ne_top
  IsDomain.of_bot_isPrime P.A

/-- Sharp orders along a clean flag add under multiplication. -/
lemma Flag.product (h : Flag H C) (ha : Sharp H C n a) (hb : Sharp H C m b) :
    Sharp H C (n + m) (a * b) :=
  sharp_product h (h.right.isPrime ha.proper) ha hb

lemma Flag.pow (h : Flag H C) (ha : Sharp H C n a) (r : ℕ) :
    Sharp H C (r * n) (a ^ r) :=
  reduced_of_sharp h (h.right.isPrime ha.proper) ha r

lemma Flag.extract (h : Flag H C) (ha : Sharp H C n a)
    (hm : a * b ∈ fil H C (n + m)) :
    b ∈ fil H C m := by
  by_cases hb : b ∈ H
  · exact le_fil hb
  obtain ⟨_, hb⟩ := exists_sharp ha.proper hb
  exact fil_mem_weaken (Nat.le_of_add_le_add_left ((h.product ha hb).le_of_mem hm)) hb.mem

lemma Grade.mul (g : Grade H C n I) (h : Flag H C) (g' : Grade H C m J) :
    Grade H C (n + m) (I * J) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  obtain ⟨b, hb, ht⟩ := g'.exists_sharp
  exact (h.product hs ht).grade (mul_le_fil g.le g'.le) (Ideal.mul_mem_mul ha hb)

lemma Grade.pow (g : Grade H C n I) (h : Flag H C) (r : ℕ) :
    Grade H C (r * n) (I ^ r) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  exact (h.pow hs r).grade (power_le_fil g.le r) (Ideal.pow_mem_pow ha r)

lemma Flag.pow_le_iff (h : Flag H C) {r : ℕ} (hr : 0 < r) :
    I ^ r ≤ fil H C (r * n) ↔ I ≤ fil H C n := by
  refine ⟨fun hi => ?_, fun hi => power_le_fil hi _⟩
  by_contra hn
  obtain ⟨m, hm, g⟩ := exists_grade_of_not_le hn
  exact not_lt_of_ge ((g.pow h r).le_fil_iff.mp hi) (Nat.mul_lt_mul_of_pos_left hm hr)

lemma Grade.mul_le_iff (g : Grade H C n I) (h : Flag H C) :
    I * J ≤ fil H C m ↔ J ≤ fil H C (m - n) := by
  constructor
  · intro hi
    by_contra hn
    obtain ⟨r, hr, g'⟩ := exists_grade_of_not_le hn
    have := (g.mul h g').le_fil_iff.mp hi
    omega
  · intro hj
    exact (mul_le_fil g.le hj).trans (fil_anti (by omega))

/-! ## Order one -/

lemma sharp_one_of_diff (le : H ≤ C) (ha : a ∈ C)
    {δ : P.Diff} (hl : Logs δ H) (hd : δ a ∉ C) :
    Sharp H C 1 a := by
  refine ⟨by rw [fil_one le]; exact ha, fun hn => hd ?_⟩
  have := hl.fil hn
  rwa [fil_one le] at this

lemma Clean.sharp_section {c : ℕ} (h : Clean H c)
    (hs : Clean (H ⊔ Ideal.span {a}) (c + 1)) (le : H ≤ C) (ne : C ≠ ⊤) (ha : a ∈ C) :
    Sharp H C 1 a := by
  obtain ⟨δ, hl, hd⟩ := h.diff_section hs
    (ne_top_of_le_ne_top ne (sup_le le ((Ideal.span_singleton_le_iff_mem _).mpr ha)))
  refine sharp_one_of_diff le ha hl ?_
  rw [hd]
  exact mt C.eq_top_iff_one.mpr ne

lemma Clean.of_sharp_one {c : ℕ} (h : Clean H c) (hs : Sharp H P.m 1 a) :
    Clean (H ⊔ Ideal.span {a}) (c + 1) := by
  by_cases he : H = ⊤
  · rw [he, top_sup_eq]; exact clean_top
  obtain ⟨δ, hl, hd⟩ := (h.neat.flag_m he).detect hs
  apply h.section_of_diff _ hl
  exact not_not.mp ((sharp_zero_iff (IsLocalRing.le_maximalIdeal he)).mp hd)

/-- A clean section is cut out by an element outside the second maximal-ideal filtration step. -/
lemma Clean.section_iff {c : ℕ} (h : Clean H c) (ne : H ≠ ⊤) :
    Clean (H ⊔ Ideal.span {a}) (c + 1) ↔ a ∉ fil H P.m 2 := by
  have hle : H ≤ P.m := IsLocalRing.le_maximalIdeal ne
  constructor
  · intro hs ha
    exact (h.sharp_section hs hle (IsLocalRing.maximalIdeal.isMaximal P.A).ne_top
      (fil_le hle (by decide) ha)).notMem ha
  · intro ha
    by_cases he : IsUnit a
    · rw [Ideal.span_singleton_eq_top.mpr he, sup_top_eq]; exact clean_top
    exact h.of_sharp_one ⟨by rw [fil_one hle]; exact he, ha⟩

lemma Flag.grade_one (h : Flag H I) (hlt : H ≠ I) (le : I ≤ C) (ne : C ≠ ⊤) :
    Grade H C 1 I := by
  have hf : I ≤ fil H C 1 := by rw [fil_one (h.le.trans le)]; exact le
  obtain ⟨ι, κ, _, _, z, v, rfl, he, hv⟩ := h.coords (ne_top_of_le_ne_top ne le)
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    rw [Set.range_eq_empty v, Ideal.span_empty, sup_bot_eq] at he
    exact (hlt he).elim
  | inr hk =>
    obtain ⟨j⟩ := hk
    have hvj : v j ∈ I := he ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self j))
    obtain ⟨δ, hd⟩ := hv.diff (Sum.elim 0 1)
    have hl := logs_gen (z := z) (δ := δ) fun i => by
      rw [show δ (z i) = 0 from hd (.inl i)]
      exact Ideal.zero_mem _
    refine (sharp_one_of_diff (h.le.trans le) (le hvj) hl ?_).grade hf hvj
    rw [show δ (v j) = 1 from hd (.inr j)]
    exact mt C.eq_top_iff_one.mpr ne

end AbcDConjecture.Transcendence.Resolution
