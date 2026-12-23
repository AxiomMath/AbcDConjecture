/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.Basic
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.Localization
import Mathlib.Topology.Sheaves.Stalks

/-! # Ideals of finite type and effective Cartier divisors
* `IdealSheafData.fg_iff`: finite generation over affines is local.
* `IdealSheafData.FGAt`: local predicate on families of ideals,
  with methods such as `FGAt.eventually_eq` for spreading out equality.
* `IdealSheafData.isCartier_iff`: criterion by local equations.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Topology

open _root_.AlgebraicGeometry

namespace AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData

open _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData
  AbcDConjecture.AlgebraicGeometry.Scheme
open AbcDConjecture.AlgebraicGeometry.Scheme
  (Raw RegAt RegOn rawOf rawOf_apply regOn_rawOf exists_regAt)
open AbcDConjecture.AlgebraicGeometry.Scheme.RegOn (germ_sectionOf)

universe u
variable {X Y : Scheme.{u}} {x : X} {U : X.Opens}

section FGAt

variable {I J : IdealFamily X}

/-- A family of ideals is quasi-coherent of finite type at `x`. -/
def FGAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (K : Ideal Γ(X, U)), K.FG ∧ Represents I K

lemma FGAt.qcAt (h : FGAt x I) : QCAt x I := by
  obtain ⟨W, hx, K, -, h⟩ := h
  exact ⟨W, hx, K, h⟩

lemma FGAt.fg (h : FGAt x I) : (I x).FG := by
  obtain ⟨W, hx, K, hK, h⟩ := h
  rw [← h x hx]
  exact Ideal.FG.map hK _

lemma FGAt.eventually (h : FGAt x I) : ∀ᶠ y in 𝓝 x, FGAt y I := by
  obtain ⟨W, hx, K, hK, h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W, hy, K, hK, h⟩

lemma FGAt.exists_affine_nhds (h : FGAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (K : Ideal Γ(X, U)), K.FG ∧ Represents I K := by
  obtain ⟨W, hx, K, hK, h⟩ := h
  obtain ⟨V, hx, hV⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨V, hx, fun y hy ↦ (hV y hy).2, _, Ideal.FG.map hK _,
    h.res (homOfLE fun y hy ↦ (hV y hy).1)⟩

lemma FGAt.congr (h : FGAt x I) (e : ∀ᶠ y in 𝓝 x, I y = J y) : FGAt x J := by
  obtain ⟨W, hx, e, K, hK, h⟩ := h.exists_affine_nhds e
  exact ⟨W, hx, K, hK, fun y hy ↦ (h y hy).trans (e y hy)⟩

lemma FGAt.exists_span (h : FGAt x I) :
    ∃ (n : ℕ) (s : Fin n → Raw X), (∀ i, RegAt X x (s i)) ∧
      ∀ᶠ y in 𝓝 x, I y = Ideal.span (Set.range fun i ↦ s i y) := by
  obtain ⟨W, hx, K, hK, h⟩ := h
  obtain ⟨n, t, e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  refine ⟨n, fun i ↦ rawOf X W (t i), fun i ↦ regOn_rawOf X W (t i) x hx, ?_⟩
  change Ideal.span _ = K at e
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  simp only [rawOf_apply X _ hy, ← h y hy, ← e, Ideal.map_span, ← Set.range_comp,
    Function.comp_def]

lemma fgAt_span {ι : Sort*} [Finite ι] {s : ι → Raw X} (h : ∀ i, RegAt X x (s i)) :
    FGAt x (fun y ↦ Ideal.span (Set.range fun i ↦ s i y)) := by
  obtain ⟨W, hx, hW⟩ := exists_affine_nhds (eventually_all.mpr fun i ↦ (h i).eventually)
  have hreg i : RegOn X W (s i) := fun y hy ↦ hW y hy i
  refine ⟨W, hx, Ideal.span (Set.range fun i ↦ (hreg i).sectionOf),
    Submodule.fg_span (Set.finite_range _), fun y hy ↦ ?_⟩
  simp only [Ideal.map_span, ← Set.range_comp, Function.comp_def, germ_sectionOf]

lemma fgAt_span_singleton {s : Raw X} (h : RegAt X x s) :
    FGAt x (fun y ↦ Ideal.span {s y}) := by
  simpa only [Set.range_const] using
    (fgAt_span (s := fun _ : Unit ↦ s) fun _ ↦ h)

lemma FGAt.eventually_le (h : FGAt x I) (h' : QCAt x J) (hle : I x ≤ J x) :
    ∀ᶠ y in 𝓝 x, I y ≤ J y := by
  obtain ⟨n, s, hs, e⟩ := h.exists_span
  rw [e.self_of_nhds, Ideal.span_le] at hle
  filter_upwards [e, eventually_all.mpr fun i ↦ h'.eventually_mem (hs i) (hle ⟨i, rfl⟩)]
    with y he hy
  rw [he, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact hy i

lemma FGAt.eventually_eq (h : FGAt x I) (h' : FGAt x J) (he : I x = J x) :
    ∀ᶠ y in 𝓝 x, I y = J y :=
  ((h.eventually_le h'.qcAt he.le).and (h'.eventually_le h.qcAt he.ge)).mono
    fun _ hy ↦ le_antisymm hy.1 hy.2

lemma FGAt.comap (f : Y ⟶ X) (y : Y) (h : FGAt (f y) I) :
    FGAt y (fun z ↦ (I (f z)).map (f.stalkMap z).hom) := by
  obtain ⟨W, hy, K, hK, h⟩ := h
  exact ⟨f ⁻¹ᵁ W, hy, _, Ideal.FG.map hK _, h.comap f⟩

lemma QCAt.fgAt [IsLocallyNoetherian X] (h : QCAt x I) : FGAt x I := by
  obtain ⟨W, hx, -, K, h⟩ := h.exists_affine_nhds (eventually_true _)
  have := IsLocallyNoetherian.component_noetherian W
  exact ⟨W, hx, K, IsNoetherian.noetherian _, h⟩

lemma FGAt.exists₂ (h : FGAt x I) (h' : FGAt x J) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (K L : Ideal Γ(X, U)),
      K.FG ∧ Represents I K ∧ L.FG ∧ Represents J L := by
  obtain ⟨W, hx, K, hK, h⟩ := h
  obtain ⟨V, hx, hV, L, hL, h'⟩ := h'.exists_affine_nhds (W.isOpen.eventually_mem hx)
  exact ⟨V, hx, _, L, Ideal.FG.map hK _, h.res (homOfLE fun y ↦ hV y), hL, h'⟩

lemma fgAt_top (x : X) : FGAt x (fun _ ↦ ⊤) :=
  ⟨⊤, trivial, ⊤, Ideal.fg_top _, fun _ _ ↦ Ideal.map_top _⟩

lemma fgAt_bot (x : X) : FGAt x (fun _ ↦ ⊥) :=
  ⟨⊤, trivial, ⊥, Submodule.fg_bot, fun _ _ ↦ Ideal.map_bot⟩

lemma FGAt.sup (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y ⊔ J y) := by
  obtain ⟨W, hx, K, L, hK, h, hL, h'⟩ := h.exists₂ h'
  refine ⟨W, hx, K ⊔ L, Submodule.FG.sup hK hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_sup, h y hy, h' y hy]

lemma FGAt.mul (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y * J y) := by
  obtain ⟨W, hx, K, L, hK, h, hL, h'⟩ := h.exists₂ h'
  refine ⟨W, hx, K * L, hK.mul hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_mul, h y hy, h' y hy]

lemma FGAt.pow (h : FGAt x I) (n : ℕ) : FGAt x (fun y ↦ I y ^ n) := by
  induction n with
  | zero => simpa using fgAt_top x
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

end FGAt

lemma exists_fg_subideal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (K : Ideal R) (h : (K.map φ).FG) :
    ∃ L : Ideal R, L ≤ K ∧ L.FG ∧ K.map φ ≤ L.map φ := by
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := S)
    (φ '' (K : Set R))).mp h
  change K.map φ = Ideal.span (s : Set S) at e
  choose a ha hφ using fun i : s => hs i.2
  refine ⟨Ideal.span (Set.range a), Ideal.span_le.mpr ?_,
    Submodule.fg_span (Set.finite_range _), ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ha i
  · rw [e, Ideal.map_span]
    exact Ideal.span_mono fun x hx ↦ ⟨_, ⟨⟨x, hx⟩, rfl⟩, hφ ⟨x, hx⟩⟩

lemma Represents.fg {I : IdealFamily X} (hU : IsAffineOpen U) {K : Ideal Γ(X, U)}
    (h : Represents I K) (hfg : ∀ x ∈ U, FGAt x I) :
    K.FG := by
  classical
  let T := {L : Ideal Γ(X, U) // L ≤ K ∧ L.FG}
  have : Nonempty T := ⟨⟨⊥, bot_le, Submodule.fg_bot⟩⟩
  let p (L : T) (x : X) := ∀ hx : x ∈ U, I x ≤ L.1.map (X.presheaf.germ U x hx).hom
  have hd : Directed (· ≤ ·) p := by
    have hm (L M : T) (hle : L.1 ≤ M.1) : p L ≤ p M :=
      fun _ h hx ↦ (h hx).trans (Ideal.map_mono hle)
    intro L M
    exact ⟨⟨_, sup_le L.2.1 M.2.1, Submodule.FG.sup L.2.2 M.2.2⟩,
      hm _ _ le_sup_left, hm _ _ le_sup_right⟩
  have cov (x : X) (hx : x ∈ U) : ∃ L, ∀ᶠ y in 𝓝 x, p L y := by
    obtain ⟨L, hL, hf, e⟩ := exists_fg_subideal (X.presheaf.germ U x hx).hom K
      (by rw [h x hx]; exact (hfg x hx).fg)
    let J y := if hy : y ∈ U then L.map (X.presheaf.germ U y hy).hom else ⊥
    have hJ : QCAt x J := ⟨U, hx, L, fun y hy ↦ by simp [J, hy]⟩
    rw [h x hx] at e
    refine ⟨⟨L, hL, hf⟩, ((hfg x hx).eventually_le hJ (by simpa [J, hx])).mono fun y hy hys ↦ ?_⟩
    simpa [J, hys] using hy
  obtain ⟨L, hL⟩ := compact_directed hU.isCompact p hd cov
  have e : K = L.1 :=
    ideal_ext hU fun x hx ↦ le_antisymm
      ((h x hx).le.trans (hL x hx hx)) (Ideal.map_mono L.2.1)
  rw [e]
  exact L.2.2

section FG

variable {I J : X.IdealSheafData}

lemma FG.fgAt (h : FG I) (x : X) : FGAt x (stalk I) := by
  obtain ⟨W, hx⟩ := exists_mem_affine x
  exact ⟨W, hx, _, h W, represents_ideal I W⟩

lemma fg_iff : FG I ↔ ∀ x, FGAt x (stalk I) :=
  ⟨FG.fgAt, fun h W ↦ (represents_ideal I W).fg W.2 fun x _ ↦ h x⟩

lemma fg (I : X.IdealSheafData) [IsLocallyNoetherian X] : FG I :=
  fg_iff.mpr fun x ↦ (qcAt_stalk I x).fgAt

lemma FG.fg_stalk (h : FG I) (x : X) : (stalk I x).FG :=
  (h.fgAt x).fg

lemma FG.eventually_stalk_le (h : FG I) (hle : stalk I x ≤ stalk J x) :
    ∀ᶠ y in 𝓝 x, stalk I y ≤ stalk J y :=
  (h.fgAt x).eventually_le (qcAt_stalk J x) hle

lemma FG.eventually_stalk_eq (h : FG I) (h' : FG J) (e : stalk I x = stalk J x) :
    ∀ᶠ y in 𝓝 x, stalk I y = stalk J y :=
  (h.fgAt x).eventually_eq (h'.fgAt x) e

lemma FG.comap (h : FG I) (f : Y ⟶ X) : FG (I.comap f) :=
  fg_iff.mpr fun y ↦ ((h.fgAt _).comap f y).congr (.of_forall fun _ ↦ (stalk_comap I _ _).symm)

lemma fg_top : FG (⊤ : X.IdealSheafData) := fun _ ↦ Ideal.fg_top _

lemma fg_bot : FG (⊥ : X.IdealSheafData) := fun _ ↦ Submodule.fg_bot

lemma FG.sup (h : FG I) (h' : FG J) : FG (I ⊔ J) :=
  fun U ↦ Submodule.FG.sup (h U) (h' U)

lemma fgAt_iSup {ι : Type*} [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, FGAt x (stalk (D i))) : FGAt x (stalk (iSup D)) := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (p := fun I : X.IdealSheafData => FGAt x (stalk I)) ?_
    (fun _ a _ b => ?_) (fun i _ => h i)
  · exact (fgAt_bot x).congr (Filter.Eventually.of_forall fun _ ↦ (stalk_bot _).symm)
  · exact (a.sup b).congr (Filter.Eventually.of_forall fun _ ↦ (stalk_sup ..).symm)

lemma fg_iSup {ι : Type*} [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, FG (D i)) : FG (iSup D) :=
  fg_iff.mpr fun _ ↦ fgAt_iSup fun i ↦ (h i).fgAt _

lemma FG.mul (h : FG I) (h' : FG J) : FG (I * J) :=
  fun U ↦ (h U).mul (h' U)

lemma FG.pow (h : FG I) (n : ℕ) : FG (I ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact fg_top
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma fg_ideal_iff (W : X.affineOpens) :
    (I.ideal W).FG ↔ ∀ x ∈ W.1, FGAt x (stalk I) :=
  ⟨fun h _ hx ↦ ⟨W, hx, _, h, represents_ideal I W⟩,
    (represents_ideal I W).fg W.2⟩

lemma fg_iff_of_isAffine [IsAffine X] :
    FG I ↔ (I.ideal ⟨⊤, isAffineOpen_top _⟩).FG :=
  ⟨fun h ↦ h _, fun h ↦ fg_iff.mpr fun x ↦ (fg_ideal_iff _).mp h x trivial⟩

lemma fgAt_comap_iff (I : X.IdealSheafData) (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) :
    FGAt y (stalk (I.comap f)) ↔ FGAt (f y) (stalk I) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comap f y).congr
    (.of_forall fun _ ↦ (stalk_comap I _ _).symm)⟩
  obtain ⟨W, hy, hW⟩ := exists_affine_nhds h.eventually
  let V : X.affineOpens := ⟨f ''ᵁ W.1, W.2.image_of_isOpenImmersion f⟩
  refine (fg_ideal_iff V).mp ?_ (f y) ⟨y, hy, rfl⟩
  have h' := (fg_ideal_iff W).mpr hW
  rw [ideal_comap_of_isOpenImmersion] at h'
  rw [← Ideal.map_comap_of_surjective (f.appIso W).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso W).inv).2 (I.ideal V)]
  exact Ideal.FG.map h' _

end FG

open scoped nonZeroDivisors

section principal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A principal ideal defined by a nonzerodivisor. -/
def PrincipalCartier (I : Ideal R) : Prop :=
  ∃ a ∈ R⁰, I = Ideal.span {a}

namespace PrincipalCartier
variable {I J : Ideal R}

lemma of_le_span (h : PrincipalCartier I) {a : R} (hle : I ≤ Ideal.span {a}) : a ∈ R⁰ := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨c, rfl⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  exact (mul_mem_nonZeroDivisors.mp hb).1

lemma top : PrincipalCartier (⊤ : Ideal R) :=
  ⟨1, one_mem _, Ideal.span_singleton_one.symm⟩

lemma mul (h : PrincipalCartier I) (h' : PrincipalCartier J) : PrincipalCartier (I * J) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  exact ⟨_, mul_mem ha hb, Ideal.span_singleton_mul_span_singleton _ _⟩

lemma pow (h : PrincipalCartier I) (n : ℕ) : PrincipalCartier (I ^ n) := by
  induction n with
  | zero => simpa using top (R := R)
  | succ n ih => rw [pow_succ]; exact ih.mul h

end PrincipalCartier

lemma nonZeroDivisors_flat (φ : R →+* S) (hφ : φ.Flat) {a : R}
    (ha : a ∈ R⁰) : φ a ∈ S⁰ := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  have h : IsSMulRegular R a := fun _ _ ↦ (mul_cancel_left_mem_nonZeroDivisors ha).mp
  have h' : IsSMulRegular S (φ a) := IsSMulRegular.of_flat (S := S) h
  rw [mem_nonZeroDivisors_iff_left]
  exact fun _ e ↦ h' (e.trans (mul_zero _).symm)

lemma PrincipalCartier.map {I : Ideal R} (h : PrincipalCartier I) (φ : R →+* S)
    (hφ : φ.Flat) : PrincipalCartier (I.map φ) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨φ a, nonZeroDivisors_flat φ hφ ha, by rw [Ideal.map_span, Set.image_singleton]⟩

lemma PrincipalCartier.of_map {I : Ideal R} (φ : R →+* S) (hφ : Function.Bijective φ)
    (h : PrincipalCartier (I.map φ)) : PrincipalCartier I := by
  let e := RingEquiv.ofBijective φ hφ
  have h' := h.map e.symm.toRingHom (RingHom.Flat.of_bijective e.symm.bijective)
  have he : e.symm.toRingHom.comp φ = RingHom.id _ :=
    RingHom.ext fun x ↦ e.symm_apply_apply x
  rwa [Ideal.map_map, he, Ideal.map_id] at h'

end principal

lemma nonZeroDivisors_of_germOs (s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ U), (X.presheaf.germ U x hx).hom s ∈ (X.presheaf.stalk x)⁰) :
    s ∈ (Γ(X, U))⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro a ha
  refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun y hy ↦ ?_
  let g := (X.presheaf.germ U y hy).hom
  change g a = g 0
  apply (mul_cancel_left_mem_nonZeroDivisors (h y hy)).mp
  rw [← g.map_mul, ← g.map_mul, ha, mul_zero]

lemma flat_germOs (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.Flat := by
  let := (X.presheaf.germ U x hx).hom.toAlgebra
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization p.primeCompl (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.flat _ p.primeCompl

section Cartier

variable {I J : X.IdealSheafData}

lemma IsCartier.principal (h : IsCartier I) (x : X) : PrincipalCartier (stalk I x) :=
  h.exists_stalk x

lemma IsCartier.exists_span (h : IsCartier I) (x : X) :
    ∃ s, RegAt X x s ∧ ∀ᶠ y in 𝓝 x, stalk I y = Ideal.span {s y} ∧ s y ∈ (X.presheaf.stalk y)⁰ := by
  obtain ⟨a, -, e⟩ := h.exists_stalk x
  obtain ⟨s, hs, rfl⟩ := exists_regAt X a
  exact ⟨s, hs, ((h.fg.fgAt x).eventually_eq (fgAt_span_singleton hs) e).mono fun y hy ↦
    ⟨hy, (h.principal y).of_le_span hy.le⟩⟩

lemma isCartier_of_exists_span (h : ∀ x : X,
    ∃ s, RegAt X x s ∧ ∀ᶠ y in 𝓝 x, stalk I y = Ideal.span {s y} ∧ s y ∈ (X.presheaf.stalk y)⁰) :
    IsCartier I := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨s, hs, e⟩ := h x
    exact (fgAt_span_singleton hs).congr (e.mono fun _ hy ↦ hy.1.symm)
  · obtain ⟨s, -, e⟩ := h x
    exact ⟨s x, e.self_of_nhds.2, e.self_of_nhds.1⟩

lemma IsCartier.exists_affine_nhds (h : IsCartier I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  obtain ⟨s, hs, e⟩ := h.exists_span x
  obtain ⟨W, hx, hW⟩ := IdealSheafData.exists_affine_nhds ((hp.and hs.eventually).and e)
  have hr : RegOn X W s := fun y hy ↦ (hW y hy).1.2
  obtain ⟨a, ha⟩ := hr.exists_section
  refine ⟨W, hx, fun y hy ↦ (hW y hy).1.1, a, nonZeroDivisors_of_germOs a (fun y hy ↦ ?_),
    ideal_ext W.2 fun y hy ↦ ?_⟩
  · rw [ha]; exact (hW y hy).2.2
  · rw [map_germOs_ideal, Ideal.map_span, Set.image_singleton, ha]
    exact (hW y hy).2.1

lemma isCartier_iff : IsCartier I ↔
    ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  constructor
  · intro h x
    obtain ⟨W, hx, -, a, ha⟩ := h.exists_affine_nhds (x := x) (eventually_true _)
    exact ⟨W, hx, a, ha⟩
  · intro h
    refine isCartier_of_exists_span fun x ↦ ?_
    obtain ⟨W, hx, a, ha, e⟩ := h x
    refine ⟨_, regOn_rawOf X W a x hx, (W.1.isOpen.eventually_mem hx).mono fun y hy ↦ ?_⟩
    rw [rawOf_apply X a hy, ← map_germOs_ideal I W y hy, e,
      Ideal.map_span, Set.image_singleton]
    exact ⟨rfl, nonZeroDivisors_flat _ (flat_germOs W.2 y hy) ha⟩

lemma isCartier_top : IsCartier (⊤ : X.IdealSheafData) := by
  refine ⟨fg_top, fun x ↦ ?_⟩
  rw [stalk_top]
  exact PrincipalCartier.top

lemma IsCartier.mul (h : IsCartier I) (h' : IsCartier J) : IsCartier (I * J) := by
  refine ⟨h.fg.mul h'.fg, fun x ↦ ?_⟩
  rw [stalk_mul]
  exact (h.principal x).mul (h'.principal x)

lemma IsCartier.pow (h : IsCartier I) (n : ℕ) : IsCartier (I ^ n) := by
  refine ⟨h.fg.pow n, fun x ↦ ?_⟩
  rw [stalk_pow]
  exact (h.principal x).pow n

lemma IsCartier.comap (h : IsCartier I) (f : Y ⟶ X) [Flat f] :
    IsCartier (I.comap f) := by
  refine ⟨h.fg.comap f, fun y ↦ ?_⟩
  rw [stalk_comap]
  exact (h.principal _).map (f.stalkMap y).hom (Flat.stalkMap f y)

lemma isCartier_of_openImmersion (h : ∀ x : X,
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : IsOpenImmersion f),
      x ∈ Set.range f ∧ IsCartier (I.comap f)) : IsCartier I := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨Y, f, hf, ⟨y, rfl⟩, h⟩ := h x
    exact (fgAt_comap_iff I f y).mp (h.fg.fgAt y)
  · obtain ⟨Y, f, hf, ⟨y, rfl⟩, h⟩ := h x
    have h' := h.principal y
    rw [stalk_comap] at h'
    exact PrincipalCartier.of_map (f.stalkMap y).hom
      (ConcreteCategory.bijective_of_isIso (f.stalkMap y)) h'

end Cartier

end AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
