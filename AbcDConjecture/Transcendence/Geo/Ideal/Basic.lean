/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.Defs
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.Localization.Ideal

/-! # Stalks of ideal sheaves
* `Scheme.IdealSheafData.map_germOs_ideal`: on affine opens the stalk is
  obtained by extending the ideal of sections.
* `le_iff_stalk`: stalks detect inclusion of ideals (in particular equality).
* `ofStalk` constructor from locally presented stalks of ideals.
* Formula `stalk_comap` for stalks of pullbacks. Kernel formulas.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Topology

open _root_.AlgebraicGeometry

namespace AbcDConjecture.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.AlgebraicGeometry.Scheme
  (Raw RegAt RegOn regAt_zero regAt_one exists_regAt regOn_rawOf rawOf_apply)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (rawMap stalkMapAt)

universe u
variable {X Y : Scheme.{u}}

namespace IdealSheafData

lemma exists_affine_nhds {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ y ∈ U.1, p y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, h⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp h
  exact ⟨⟨U, hU⟩, hx, fun _ hy ↦ h hy⟩

lemma exists_mem_affine (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨U, hx, -⟩ := exists_affine_nhds (x := x) (eventually_true _)
  exact ⟨U, hx⟩

section affineAux

lemma map_germOs_res {U V : X.Opens} (i : V ⟶ U) (J : Ideal Γ(X, U))
    (x : X) (hx : x ∈ V) :
    (J.map (X.presheaf.map i.op).hom).map (X.presheaf.germ V x hx).hom =
      J.map (X.presheaf.germ U x (i.le hx)).hom := by
  rw [Ideal.map_map, RingHom.ext (f := RingHom.comp _ _) (X.presheaf.germ_res_apply i x hx)]

lemma ideal_ext {U : X.Opens} (hU : IsAffineOpen U) {J K : Ideal Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      J.map (X.presheaf.germ U x hx).hom = K.map (X.presheaf.germ U x hx).hom) : J = K :=
  hU.ideal_ext_iff.mpr h

lemma mem_ideal_of_germs {U : X.Opens} (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    {s : Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      (X.presheaf.germ U x hx).hom s ∈ J.map (X.presheaf.germ U x hx).hom) : s ∈ J :=
  hU.mem_ideal_iff.mpr h

private lemma isLocalization_germ {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    letI := (X.presheaf.germ U x hx).hom.toAlgebra
    IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
  hU.isLocalization_stalk ⟨x, hx⟩

end affineAux

section stalk

variable (I J : X.IdealSheafData) {U : X.affineOpens} {x : X}

@[simp]
lemma map_germOs_ideal (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    (I.ideal U).map (X.presheaf.germ U x hx).hom = stalk I x := by
  unfold stalk
  refine le_antisymm (le_iSup₂_of_le U hx le_rfl)
    (iSup₂_le fun V hx' ↦ ?_)
  obtain ⟨W, hx'', h⟩ := exists_affine_nhds
    ((U.1.isOpen.eventually_mem hx).and (V.1.isOpen.eventually_mem hx'))
  have i : W ≤ U := fun y hy ↦ (h y hy).1
  have j : W ≤ V := fun y hy ↦ (h y hy).2
  rw [← map_germOs_res (homOfLE i) _ x hx'', ← map_germOs_res (homOfLE j) _ x hx'']
  have hi : (I.ideal U).map (X.presheaf.map (homOfLE i : W.1 ⟶ U.1).op).hom = I.ideal W :=
    I.map_ideal i
  have hj : (I.ideal V).map (X.presheaf.map (homOfLE j : W.1 ⟶ V.1).op).hom = I.ideal W :=
    I.map_ideal j
  rw [hi, hj]

lemma mem_ideal_iff {s : Γ(X, U)} :
    s ∈ I.ideal U ↔ ∀ (x : X) (hx : x ∈ U.1), (X.presheaf.germ U x hx).hom s ∈ stalk I x := by
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ mem_ideal_of_germs U.2 fun x hx ↦ ?_⟩
  · rw [← map_germOs_ideal I U x hx]
    exact Ideal.mem_map_of_mem _ hs
  · rw [map_germOs_ideal I]
    exact h x hx

lemma germOs_mem_stalk {s : Γ(X, U)} (hs : s ∈ I.ideal U) (x : X) (hx : x ∈ U.1) :
    (X.presheaf.germ U x hx).hom s ∈ stalk I x :=
  (mem_ideal_iff I).mp hs x hx

lemma ideal_le_iff :
    I.ideal U ≤ J.ideal U ↔ ∀ x ∈ U.1, stalk I x ≤ stalk J x := by
  constructor
  · intro h y hy
    rw [← map_germOs_ideal I U y hy, ← map_germOs_ideal J U y hy]
    exact Ideal.map_mono h
  · intro h s hs
    exact (mem_ideal_iff J).mpr fun y hy ↦ h y hy (germOs_mem_stalk I hs y hy)

lemma le_iff_stalk : I ≤ J ↔ ∀ x, stalk I x ≤ stalk J x := by
  constructor
  · intro h y
    obtain ⟨V, hy⟩ := exists_mem_affine y
    exact (ideal_le_iff I J).mp (h V) y hy
  · intro h V
    exact (ideal_le_iff I J).mpr fun y _ ↦ h y

lemma stalk_mono : Monotone (stalk (X := X)) := fun _ _ h ↦ (le_iff_stalk _ _).mp h

lemma ext_stalk {I J : X.IdealSheafData} (h : ∀ x, stalk I x = stalk J x) : I = J :=
  le_antisymm ((le_iff_stalk _ _).mpr fun x ↦ (h x).le)
    ((le_iff_stalk _ _).mpr fun x ↦ (h x).ge)

lemma mem_support_iff_stalk_le :
    x ∈ I.support ↔ stalk I x ≤ IsLocalRing.maximalIdeal _ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  rw [mem_support_iff_of_mem hx, mem_zeroLocus_iff,
    ← map_germOs_ideal I V x hx, Ideal.map_le_iff_le_comap]
  exact ⟨fun h s hs ↦ mt (X.mem_basicOpen s x hx).mpr (h s hs),
    fun h s hs ↦ mt (X.mem_basicOpen s x hx).mp (h hs)⟩

lemma mem_support_iff_stalk_ne_top :
    x ∈ I.support ↔ stalk I x ≠ ⊤ :=
  (mem_support_iff_stalk_le I).trans ⟨fun h ↦ ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top h, IsLocalRing.le_maximalIdeal⟩

variable (x)

@[simp] lemma stalk_top : stalk ⊤ x = ⊤ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_top _

@[simp] lemma stalk_bot : stalk ⊥ x = ⊥ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_bot

@[simp] lemma stalk_sup : stalk (I ⊔ J) x = stalk I x ⊔ stalk J x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_sup ..

@[simp] lemma stalk_mul : stalk (I * J) x = stalk I x * stalk J x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_mul ..

@[simp] lemma stalk_pow (n : ℕ) : stalk (I ^ n) x = stalk I x ^ n := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_pow ..

@[simp] lemma stalk_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData) :
    stalk (∏ i ∈ s, I i) x = ∏ i ∈ s, stalk (I i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.prod_insert h, stalk_mul, ih]

@[simp] lemma stalk_iSup {ι : Sort*} (I : ι → X.IdealSheafData) :
    stalk (⨆ i, I i) x = ⨆ i, stalk (I i) x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx, IdealSheafData.gci.gc.l_iSup,
    iSup_apply, Ideal.map_iSup]

@[simp] lemma stalk_inf :
    stalk (I ⊓ J) x = stalk I x ⊓ stalk J x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.presheaf.germ V x hx).hom.toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_inf (V.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I.ideal V) (J.ideal V)

@[simp] lemma stalk_radical :
    stalk I.radical x = (stalk I x).radical := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.presheaf.germ V x hx).hom.toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_radical (V.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I.ideal V)

end stalk

/-- An arbitrary family of ideals of stalks. -/
abbrev IdealFamily (X : Scheme.{u}) := (x : X) → Ideal (X.presheaf.stalk x)

section QC

variable {x : X} {I I' : IdealFamily X} {U V : X.Opens}

/-- A family of ideals is generated on `U` by sections of `J`. -/
def Represents (I : IdealFamily X) {U : X.Opens} (J : Ideal Γ(X, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U), J.map (X.presheaf.germ U x hx).hom = I x

/-- A family of ideals is quasi-coherent at `x`. -/
def QCAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (J : Ideal Γ(X, U)), Represents I J

lemma represents_ideal (K : X.IdealSheafData) (U : X.affineOpens) :
    Represents (stalk K) (K.ideal U) :=
  map_germOs_ideal K U

lemma qcAt_stalk (K : X.IdealSheafData) (x : X) : QCAt x (stalk K) := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  exact ⟨V, hx, _, represents_ideal K V⟩

lemma Represents.res {J : Ideal Γ(X, U)} (h : Represents I J)
    (i : V ⟶ U) :
    Represents I (J.map (X.presheaf.map i.op).hom) :=
  fun y hy ↦ (map_germOs_res i J y hy).trans (h y (i.le hy))

lemma QCAt.eventually (h : QCAt x I) : ∀ᶠ y in 𝓝 x, QCAt y I := by
  obtain ⟨W, hx, J, h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W, hy, J, h⟩

lemma QCAt.exists_affine_nhds (h : QCAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (J : Ideal Γ(X, U)), Represents I J := by
  obtain ⟨W, hx, J, h⟩ := h
  obtain ⟨U, hx, hU⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨U, hx, fun y hy ↦ (hU y hy).2, _, h.res (homOfLE fun y hy ↦ (hU y hy).1)⟩

lemma QCAt.congr (h : QCAt x I) (e : ∀ᶠ y in 𝓝 x, I y = I' y) : QCAt x I' := by
  obtain ⟨W, hx, e, J, h⟩ := h.exists_affine_nhds e
  exact ⟨W, hx, J, fun y hy ↦ (h y hy).trans (e y hy)⟩

private def persist (I : IdealFamily X) (x : X) : Ideal (X.presheaf.stalk x) where
  carrier := {a | ∃ s, RegAt X x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, s y ∈ I y}
  zero_mem' := ⟨_, regAt_zero X x, rfl, .of_forall fun y ↦ (I y).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, rfl, h₁⟩ ⟨t, ht, rfl, h₂⟩
    exact ⟨_, hs.add ht, rfl, (h₁.and h₂).mono fun y hy ↦ (I y).add_mem hy.1 hy.2⟩
  smul_mem' := by
    rintro b _ ⟨t, ht, rfl, h₂⟩
    obtain ⟨s, hs, rfl⟩ := exists_regAt X b
    exact ⟨_, hs.mul ht, rfl, h₂.mono fun y hy ↦ (I y).mul_mem_left (s y) hy⟩

private lemma le_persist (h : QCAt x I) : I x ≤ persist I x := by
  obtain ⟨W, hx, J, h⟩ := h
  rw [← h x hx, Ideal.map_le_iff_le_comap]
  intro t ht
  refine ⟨_, regOn_rawOf X W t x hx, rawOf_apply X t hx, ?_⟩
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [rawOf_apply X t hy, ← h y hy]
  exact Ideal.mem_map_of_mem _ ht

lemma QCAt.eventually_mem (h : QCAt x I) {s : Raw X} (hs : RegAt X x s)
    (hx : s x ∈ I x) : ∀ᶠ y in 𝓝 x, s y ∈ I y := by
  obtain ⟨t, ht, e, h⟩ := le_persist h hx
  filter_upwards [ht.eventuallyEq hs e, h] with y e hy
  rwa [← e]

lemma eventually_mem_stalk (I : X.IdealSheafData) {s : Raw X} (hs : RegAt X x s)
    (hx : s x ∈ stalk I x) : ∀ᶠ y in 𝓝 x, s y ∈ stalk I y :=
  (qcAt_stalk I x).eventually_mem hs hx

lemma QCAt.eventually_top (h : QCAt x I) (hx : I x = ⊤) :
    ∀ᶠ y in 𝓝 x, I y = ⊤ :=
  (h.eventually_mem (regAt_one X x) (hx.ge Submodule.mem_top)).mono
    fun _ hy ↦ (Ideal.eq_top_iff_one _).mpr hy

lemma Represents.comap {J : Ideal Γ(X, U)} (h : Represents I J) (f : Y ⟶ X) :
    Represents (fun y ↦ (I (f y)).map (f.stalkMap y).hom) (J.map (f.app U).hom) := by
  intro y hy
  dsimp only
  rw [← h (f y) hy, Ideal.map_map, Ideal.map_map]
  exact congrArg J.map (RingHom.ext fun t ↦ (f.germ_stalkMap_apply U y hy t).symm)

lemma QCAt.comap (f : Y ⟶ X) (y : Y) (h : QCAt (f y) I) :
    QCAt y (fun z ↦ (I (f z)).map (f.stalkMap z).hom) := by
  obtain ⟨W, hy, J, h⟩ := h
  exact ⟨f ⁻¹ᵁ W, hy, _, h.comap f⟩

lemma compact_directed {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsCompact s)
    {ι : Type*} [Nonempty ι] (p : ι → Z → Prop)
    (hd : Directed (· ≤ ·) p) (cov : ∀ z ∈ s, ∃ i, ∀ᶠ y in 𝓝 z, p i y) :
    ∃ i, ∀ z ∈ s, p i z := by
  obtain ⟨i, hi⟩ := hs.elim_directed_cover (fun i ↦ interior {z | p i z})
    (fun _ ↦ isOpen_interior) (by
      intro z hz
      obtain ⟨i, h⟩ := cov z hz
      exact Set.mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr h⟩)
    (fun i j ↦ by
      obtain ⟨k, h₁, h₂⟩ := hd i j
      exact ⟨k, interior_mono (fun z ↦ h₁ z), interior_mono (fun z ↦ h₂ z)⟩)
  exact ⟨i, fun _ hz ↦ interior_subset (hi hz)⟩

/-- Ideal defined by requiring membership in a family of ideals at every stalk in an open. -/
def sections (I : IdealFamily X) (U : X.Opens) : Ideal Γ(X, U) :=
  ⨅ (x : X) (hx : x ∈ U), (I x).comap (X.presheaf.germ U x hx).hom

lemma mem_sections {s : Γ(X, U)} :
    s ∈ sections I U ↔ ∀ (x : X) (hx : x ∈ U), (X.presheaf.germ U x hx).hom s ∈ I x := by
  simp only [sections, Ideal.mem_iInf, Ideal.mem_comap]

lemma Represents.sections_eq (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) : sections I U = J := by
  refine le_antisymm (fun s hs ↦ mem_ideal_of_germs hU fun y hy ↦ ?_)
    (fun s hs ↦ mem_sections.mpr fun y hy ↦ ?_)
  · rw [h y hy]
    exact mem_sections.mp hs y hy
  · rw [← h y hy]
    exact Ideal.mem_map_of_mem _ hs

private lemma Represents.exists_power (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit ((X.presheaf.germ U x hx).hom f) → (X.presheaf.germ U x hx).hom s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let i := homOfLE (X.basicOpen_le f)
  have hm : X.presheaf.map i.op s ∈ J.map (X.presheaf.map i.op).hom := by
    rw [← (h.res i).sections_eq (hU.basicOpen f)]
    refine mem_sections.mpr fun y hy ↦ ?_
    change X.presheaf.germ (X.basicOpen f) y hy (X.presheaf.map i.op s) ∈ I y
    rw [X.presheaf.germ_res_apply i y hy]
    exact hs y _ ((X.mem_basicOpen f y _).mp hy)
  have := hU.isLocalization_basicOpen f
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (.powers f) Γ(X, X.basicOpen f) J s).mp hm
  rw [h.sections_eq hU]
  exact ⟨n, hn⟩

lemma exists_power_mem_sections (hc : IsCompact (U : Set X)) (h : ∀ x ∈ U, QCAt x I)
    (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit ((X.presheaf.germ U x hx).hom f) → (X.presheaf.germ U x hx).hom s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let p (n : ℕ) (x : X) := ∀ hx : x ∈ U, (X.presheaf.germ U x hx).hom (f ^ n * s) ∈ I x
  suffices ∃ n, ∀ x ∈ U, p n x by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, mem_sections.mpr fun x hx ↦ hn x hx hx⟩
  refine compact_directed hc p (Monotone.directed_le ?_) ?_
  · intro m n hm y hy hy'
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, map_mul]
    exact (I y).mul_mem_left _ (hy hy')
  · intro y hy
    obtain ⟨W, hy, r, J, hJ⟩ := (h y hy).exists_affine_nhds (U.isOpen.eventually_mem hy)
    let i : W.1 ⟶ U := homOfLE fun z ↦ r z
    obtain ⟨n, hn⟩ := hJ.exists_power W.2 (X.presheaf.map i.op s) (X.presheaf.map i.op f)
      (fun z hz ↦ by
        change IsUnit (X.presheaf.germ W z hz (X.presheaf.map i.op f)) →
          X.presheaf.germ W z hz (X.presheaf.map i.op s) ∈ I z
        rw [X.presheaf.germ_res_apply i z hz, X.presheaf.germ_res_apply i z hz]
        exact hs z _)
    refine ⟨n, (W.1.isOpen.eventually_mem hy).mono fun z hz hzU ↦ ?_⟩
    change X.presheaf.germ U z hzU (f ^ n * s) ∈ I z
    rw [← X.presheaf.germ_res_apply i z hz]
    change (X.presheaf.germ W z hz).hom ((X.presheaf.map i.op).hom (f ^ n * s)) ∈ I z
    rw [map_mul, map_pow]
    exact mem_sections.mp hn z hz

lemma germ_fraction (hU : IsAffineOpen U) (hx : x ∈ U) (a : X.presheaf.stalk x) :
    ∃ (b : X.presheaf.stalk x) (s : Γ(X, U)),
      IsUnit b ∧ b * a = (X.presheaf.germ U x hx).hom s := by
  let := (X.presheaf.germ U x hx).hom.toAlgebra
  have := isLocalization_germ hU x hx
  obtain ⟨⟨s, t⟩, h⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl a
  exact ⟨_, s, IsLocalization.map_units _ t, (mul_comm ..).trans h⟩

lemma represents_sections (hU : IsAffineOpen U) (h : ∀ x ∈ U, QCAt x I) :
    Represents I (sections I U) := by
  intro x hx
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ hs ↦ mem_sections.mp hs x hx) ?_
  intro a ha
  obtain ⟨b, s, hb, e⟩ := germ_fraction hU hx a
  rw [← Ideal.unit_mul_mem_iff_mem _ hb, e] at ha ⊢
  have he := (h x hx).eventually_mem (regOn_rawOf X U s x hx)
    (by rwa [rawOf_apply X s hx])
  obtain ⟨W, hx', hW⟩ := exists_affine_nhds he
  obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le (V := W.1) ⟨x, hx'⟩ hx
  obtain ⟨n, hn⟩ := exists_power_mem_sections hU.isCompact h s f
    (fun y hy hu ↦ by
      rw [← rawOf_apply X s hy]
      exact hW y (hf ((X.mem_basicOpen f y hy).mpr hu)))
  have hu : IsUnit ((X.presheaf.germ U x hx).hom f) := (X.mem_basicOpen f x hx).mp hxf
  rw [← Ideal.unit_mul_mem_iff_mem _ (hu.pow n), ← map_pow, ← map_mul]
  exact Ideal.mem_map_of_mem _ hn

/-- Construct a quasi-coherent ideal from stalks that are locally generated by sections. -/
def ofStalk (I : IdealFamily X) (h : ∀ x, QCAt x I) : X.IdealSheafData where
  ideal W := sections I W
  map_ideal_basicOpen W f :=
    (((represents_sections W.2 (fun y _ ↦ h y)).res
      (homOfLE (X.basicOpen_le f))).sections_eq (W.2.basicOpen f)).symm

lemma ofStalk_ideal (h : ∀ x, QCAt x I) (W : X.affineOpens) :
    (ofStalk I h).ideal W = sections I W := rfl

@[simp] lemma stalk_ofStalk (h : ∀ x, QCAt x I) : stalk (ofStalk I h) = I := by
  funext y
  obtain ⟨W, hy⟩ := exists_mem_affine y
  rw [← map_germOs_ideal _ W y hy, ofStalk_ideal]
  exact represents_sections W.2 (fun z _ ↦ h z) y hy

@[simp] lemma sections_stalk (I : X.IdealSheafData) (W : X.affineOpens) :
    sections (stalk I) W = I.ideal W :=
  (represents_ideal I W).sections_eq W.2

end QC

end IdealSheafData

open IdealSheafData

namespace Hom

variable (f : X ⟶ Y)

private lemma mem_ker_app_iff (U : Y.Opens) (t : Γ(Y, U)) :
    t ∈ RingHom.ker (f.app U).hom ↔
      ∀ (x : X) (hx : f x ∈ U),
        (Y.presheaf.germ U (f x) hx).hom t ∈ RingHom.ker (f.stalkMap x).hom := by
  constructor
  · intro h x hx
    have h : f.app U t = 0 := RingHom.mem_ker.mp h
    rw [RingHom.mem_ker]
    change f.stalkMap x (Y.presheaf.germ U (f x) hx t) = 0
    rw [f.germ_stalkMap_apply, h]
    exact map_zero (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom
  · intro h
    apply RingHom.mem_ker.mpr
    change f.app U t = 0
    refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x hx ↦ ?_
    change X.presheaf.germ (f ⁻¹ᵁ U) x hx (f.app U t) = X.presheaf.germ (f ⁻¹ᵁ U) x hx 0
    rw [← f.germ_stalkMap_apply U x hx]
    exact (RingHom.mem_ker.mp (h x hx)).trans
      (map_zero (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom).symm

lemma stalk_ker_le (x : X) : stalk f.ker (f x) ≤ RingHom.ker (f.stalkMap x).hom := by
  obtain ⟨U, hx⟩ := exists_mem_affine (f x)
  rw [← map_germOs_ideal f.ker U _ hx, Ideal.map_le_iff_le_comap]
  intro t ht
  exact (mem_ker_app_iff f U t).mp (f.ideal_ker_le U ht) x hx

lemma le_ker_iff_stalk (I : Y.IdealSheafData) :
    I ≤ f.ker ↔ ∀ x, stalk I (f x) ≤ RingHom.ker (f.stalkMap x).hom := by
  refine ⟨fun h x ↦ (stalk_mono h _).trans (stalk_ker_le f x), fun h ↦ ?_⟩
  exact le_ofIdeals_iff.mpr fun U t ht ↦ (mem_ker_app_iff f U t).mpr fun x hx ↦
    h x (germOs_mem_stalk I ht _ hx)

lemma mem_stalk_ker_iff [QuasiCompact f] {y : Y} {s : Raw Y}
    (hs : RegAt Y y s) :
    s y ∈ stalk f.ker y ↔ ∀ᶠ x in Filter.comap f (𝓝 y), rawMap f s x = 0 := by
  constructor
  · intro h
    exact ⟨{z | s z ∈ stalk f.ker z}, eventually_mem_stalk f.ker hs h,
      fun x hx ↦ RingHom.mem_ker.mp (stalk_ker_le f x hx)⟩
  · rintro ⟨V, hV, h⟩
    obtain ⟨U, hy, hU⟩ := exists_affine_nhds ((show ∀ᶠ z in 𝓝 y, z ∈ V from hV).and hs.eventually)
    have hreg : RegOn Y U s := fun z hz ↦ (hU z hz).2
    obtain ⟨t, ht⟩ := hreg.exists_section
    rw [← ht y hy]
    refine germOs_mem_stalk f.ker (U := U) ?_ y hy
    rw [f.ker_apply, mem_ker_app_iff f]
    intro x hx
    rw [ht _ hx]
    exact RingHom.mem_ker.mpr (@h x (hU _ hx).1)

lemma stalk_ker_of_isInducing [QuasiCompact f] (hf : IsInducing f) (x : X) :
    stalk f.ker (f x) = RingHom.ker (f.stalkMap x).hom := by
  refine le_antisymm (stalk_ker_le f x) ?_
  intro a ha
  obtain ⟨s, hs, rfl⟩ := exists_regAt Y a
  rw [mem_stalk_ker_iff f hs, ← hf.nhds_eq_comap]
  exact (hs.map f x).eventuallyEq (regAt_zero X x) (RingHom.mem_ker.mp ha)

lemma stalk_ker [IsClosedImmersion f] (x : X) :
    stalk f.ker (f x) = RingHom.ker (f.stalkMap x).hom :=
  stalk_ker_of_isInducing f f.isClosedEmbedding.isInducing x

end Hom

namespace IdealSheafData

lemma ker_mapOs_subschemeι (I : X.IdealSheafData) (x : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap x).hom = stalk I (I.subschemeι x) := by
  rw [← Hom.stalk_ker I.subschemeι, ker_subschemeι]

variable (I : Y.IdealSheafData) (f : X ⟶ Y)

lemma comap_le_iff_stalk (J : X.IdealSheafData) :
    I.comap f ≤ J ↔ ∀ x, (stalk I (f x)).map (f.stalkMap x).hom ≤ stalk J x := by
  rw [← le_map_iff_comap_le, _root_.AlgebraicGeometry.Scheme.IdealSheafData.map,
    Hom.le_ker_iff_stalk]
  have e (y : J.subscheme) :
      stalk I ((J.subschemeι ≫ f) y) ≤ RingHom.ker ((J.subschemeι ≫ f).stalkMap y).hom ↔
      (stalk I (f (J.subschemeι y))).map (f.stalkMap (J.subschemeι y)).hom ≤
        stalk J (J.subschemeι y) := by
    rw [Ideal.map_le_iff_le_comap, ← ker_mapOs_subschemeι, RingHom.comap_ker,
      CommRingCat.hom_ext_iff.mp (J.subschemeι.stalkMap_comp f y)]
    rfl
  refine ⟨fun h x ↦ ?_, fun h y ↦ (e y).mpr (h _)⟩
  by_cases hx : stalk J x = ⊤
  · exact le_top.trans hx.ge
  obtain ⟨y, rfl⟩ := J.range_subschemeι.ge ((mem_support_iff_stalk_ne_top J).mpr hx)
  exact (e y).mp (h y)

@[simp] lemma stalk_comap (x : X) :
    stalk (I.comap f) x = (stalk I (f x)).map (f.stalkMap x).hom := by
  refine le_antisymm ?_ ((comap_le_iff_stalk I f _).mp le_rfl x)
  have h y := (qcAt_stalk I _).comap f y
  have hle : I.comap f ≤ ofStalk _ h :=
    (comap_le_iff_stalk I f _).mpr fun y ↦ by rw [stalk_ofStalk]
  have := stalk_mono hle x
  rw [stalk_ofStalk] at this
  exact this

lemma comap_eq_bot_iff : I.comap f = ⊥ ↔ I ≤ f.ker := by
  rw [← le_bot_iff, ← le_map_iff_comap_le, _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_bot]

@[simp] lemma comap_mul (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    (I * J).comap f = I.comap f * J.comap f :=
  ext_stalk fun _ ↦ by simp [Ideal.map_mul]

@[simp] lemma comap_pow (n : ℕ) :
    (I ^ n).comap f = I.comap f ^ n :=
  ext_stalk fun _ ↦ by simp [Ideal.map_pow]

@[simp] lemma comap_prod {ι : Type*} (s : Finset ι) (I : ι → Y.IdealSheafData) :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_top]
  | @insert i s h ih => simp only [Finset.prod_insert h, comap_mul, ih]

end IdealSheafData

end AbcDConjecture.AlgebraicGeometry.Scheme
