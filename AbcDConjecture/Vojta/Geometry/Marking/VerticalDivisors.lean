/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Geometry.Marking.GenericInclusions
public import AbcDConjecture.Vojta.Geometry.Marking.TotalSpace
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Proj.Bertini
import AbcDConjecture.Transcendence.Geo.Proj.LineExtension
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Birational.Existence
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.Birational.Resolution
import AbcDConjecture.Vojta.Geometry.Exceptional.Comparison
import AbcDConjecture.Vojta.Geometry.Exceptional.ResolutionIndependence
import AbcDConjecture.Vojta.Geometry.LineBundle.BaseChange
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
import AbcDConjecture.Vojta.Geometry.Logarithmic.Discrepancy
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.Marking.Bertini
import AbcDConjecture.Vojta.Geometry.Marking.ProjectiveModels
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sober

/-!
# Marking the total space

A line that is big on the generic fibre becomes big on the total space after twisting by
an ample power from the base. A general section of that power adds a vertical divisor without
spoiling simple normal crossings. The log canonical line on the generic fibre is the restriction
of the original log canonical line, since the factor from the base is trivial there.
-/

public noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory Limits Filter
open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.Transcendence.LineBundle
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open TopologicalSpace (Closeds)

namespace AbcDConjecture.Vojta.Geometry.Mark

variable {X Y S : Scheme.{0}} {K : Type} [Field K]

private lemma extend_eff [CompactSpace X] [QuasiSeparatedSpace X]
    {L M : X.Line} {s : X.Raw} (hs : M.Reg s)
    (j : Y ⟶ X) [IsOpenImmersion j] (hr : Set.range j = X.unitOpen s)
    (h : Eff (j.lineMap L)) :
    ∀ᶠ n : ℕ in atTop, Eff (M ^ n * L) := by
  obtain ⟨_, ht', y, hy⟩ := h
  obtain ⟨t, ht, rfl⟩ := exists_of_reg_pull j ht'
  rw [hr] at ht
  have hx : j y ∈ X.unitOpen s := hr.le (Set.mem_range_self _)
  filter_upwards [hs.eventually_extend ht] with n hn
  obtain ⟨w, hw, e, -⟩ := hn
  refine ⟨w, hw, j y, ?_⟩
  rw [e _ hx]
  exact ((hs.mem_unitOpen.mp hx).pow _).mul ((isUnit_map_iff (j.stalkMap y).hom _).mp hy)

section Vertical

variable {i : Sp K ⟶ S} [Flat i] {f : X ⟶ S} [IsProjective f]
    {j : Y ⟶ X} {p : Y ⟶ Sp K}

private lemma eff_restrict
    (sq : IsPullback j p f i) {L : X.Line}
    (h : Eff (j.lineMap L))
    {R : CommRingCat} (a : Spec R ⟶ S) [IsOpenImmersion a]
    (ha : Set.range i ⊆ Set.range a) :
    Eff ((pullback.fst f a).lineMap L) := by
  obtain ⟨σ, hσ⟩ := Spec.map_surjective (IsOpenImmersion.lift a i ha)
  have eq : Spec.map σ ≫ a = i := hσ ▸ IsOpenImmersion.lift_fac _ _ ha
  have hf : Flat (Spec.map σ) :=
    Flat.isStableUnderBaseChange.hasOfPostcompProperty_monomorphisms.of_postcomp
      (Spec.map σ) a (inferInstanceAs (Mono a)) (eq.symm ▸ inferInstanceAs (Flat i))
  let b : Y ⟶ pullback f a := pullback.lift j (p ≫ Spec.map σ) (by rw [sq.w, Category.assoc, eq])
  have hb : b ≫ pullback.fst f a = j := pullback.lift_fst ..
  obtain ⟨_, hA⟩ := IsProjective.exists_isAmple (pullback.snd f a)
  have := hA.compactSpace
  have := hA.isSeparated
  apply Eff.of_flat (p := p) (b := b) (p₀ := pullback.snd f a) _ _ (Flat.SpecMap_iff.mp hf)
  · rwa [← MonoidHom.comp_apply, ← AbcDConjecture.AlgebraicGeometry.Scheme.Hom.comp_lineMap, hb]
  · change IsPullback b p (pullback.snd f a) (Spec.map σ)
    exact .of_right (by rw [eq, hb]; exact sq) (pullback.lift_snd ..) (.of_hasPullback f a)

/-- A line that is big on the generic fibre becomes big after a twist from the base. -/
lemma vertical_big [IrreducibleSpace X] [IrreducibleSpace Y]
    {A : X.Line} (hA : A.IsAmple) (sq : IsPullback j p f i)
    {L : X.Line} (h : Big (j.lineMap L))
    {M : S.Line} (hM : M.IsAmple) :
    ∃ q : ℕ, (M ^ q).GloballyGenerated ∧ Big (L * f.lineMap (M ^ q)) := by
  have := hA.compactSpace
  have := hA.isSeparated
  have : IsProjective p := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨_, ha⟩ := IsProjective.exists_isAmple p
  have := ha.compactSpace
  have := ha.isSeparated
  obtain ⟨m, hm, he⟩ := h.exists_eff_div (j.lineMap A)
  rw [← map_pow, ← map_div] at he
  let x : Sp K := Classical.ofNonempty
  obtain ⟨d, _, s, hs, hx, hu⟩ := hM.exists_affine (i x)
  have hr := eff_restrict sq he hu.fromSpec (by
    rw [hu.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x]
    exact hs.mem_unitOpen.mpr hx)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (extend_eff (hs.pull f) _ (by
    rw [← hs.preimage_unitOpen, _root_.AlgebraicGeometry.Scheme.Pullback.range_fst,
      hu.range_fromSpec]
    rfl) hr)
  obtain ⟨q, hq, gg⟩ := ((eventually_ge_atTop n).and hM.eventually_globallyGenerated).exists
  refine ⟨d * q, by rw [mul_comm, pow_mul]; exact gg.pow d, ?_⟩
  apply (big_iff_exists_eff_div hA.big).mpr
  refine ⟨m, hm, ?_⟩
  rw [mul_comm L, mul_pow, pow_mul, map_pow, ← pow_mul, mul_div_assoc]
  exact hn _ (hq.trans (Nat.le_mul_of_pos_right q hm))

omit [IsProjective f] in
private lemma exists_mark {k : Type} [Field k] [CharZero k] [CompactSpace S]
    {c : S ⟶ Sp k} [QuasiCompact (f ≫ c)]
    {ι : Type} {D : ι → X.IdealSheafData} (snc : (f ≫ c).SNC D)
    {M : S.Line} (gg : M.GloballyGenerated) :
    ∃ (s : S.Raw) (J : X.IdealSheafData), M.Reg s ∧
      (∀ x, J.stalk x = Ideal.span {f.rawMap s x}) ∧
      (f ≫ c).SNC (Option.elim · J D) := by
  obtain ⟨σ, _, t, ht⟩ := gg.exists_generates
  let := Fintype.ofFinite σ
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  obtain ⟨a, J, eq, h⟩ := (snc.bertiniCharZero (reg_zero _)
    (fun i => (ht.reg i).pull f) (fun x => by
      obtain ⟨i, hi⟩ := ht.exists_isUnit (f x)
      exact ⟨i, hi.map (f.stalkMap x).hom⟩)).exists
  refine ⟨_, J, c.reg_sum_spCoord ht.reg a, ?_, h⟩
  simpa only [map_sum, map_mul, zero_add,
    AbcDConjecture.AlgebraicGeometry.Scheme.Hom.comp_spCoord] using eq

/-- Add a vertical boundary to make the total log canonical line big, assuming that its
restriction to the generic fibre is big. -/
lemma vertical {k : Type} [Field k] [CharZero k] [IrreducibleSpace X] [IrreducibleSpace Y]
    {c : S ⟶ Sp k} [IsProjective c]
    {D : Set X} (snc : SNC (f ≫ c) D) (sq : IsPullback j p f i)
    (h : Big (j.lineMap (logCanonical (f ≫ c) D))) :
    ∃ B : Set S, IsClosed B ∧ B ≠ Set.univ ∧
      SNC (f ≫ c) (D ∪ f ⁻¹' B) ∧ Big (logCanonical (f ≫ c) (D ∪ f ⁻¹' B)) := by
  obtain ⟨_, hA⟩ := IsProjective.exists_isAmple (f ≫ c)
  obtain ⟨M, hM⟩ := IsProjective.exists_isAmple c
  have := hM.compactSpace
  have := IsProjective.isProper (f ≫ c)
  obtain ⟨q, gg, hb⟩ := vertical_big hA sq h hM
  obtain ⟨ι, E, hE, he⟩ := snc
  obtain ⟨s, J, hs, hj, snc⟩ := exists_mark hE gg
  let B : Set S := (S.unitOpen s : Set S)ᶜ
  have cut : Cuts J (f.lineMap (M ^ q)) (f.rawMap s) := ⟨hs.pull f, hj⟩
  have e x : x ∈ D ∪ f ⁻¹' B ↔ ∃ i : Option ι, x ∈ (i.elim J E).support := by
    rw [Set.mem_union, he, or_comm, Option.exists]
    apply or_congr _ Iff.rfl
    change f x ∉ S.unitOpen s ↔ x ∈ J.support
    rw [hs.mem_unitOpen, ← AbcDConjecture.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap f,
      cut.isUnit_iff, not_not]
  have plus : SNC (f ≫ c) (D ∪ f ⁻¹' B) := ⟨_, _, snc, e⟩
  refine ⟨B, (S.unitOpen s).isOpen.isClosed_compl, ?_, plus, ?_⟩
  · obtain ⟨x, hx⟩ := plus.dense_compl.nonempty
    exact fun hB => hx (Or.inr (show f x ∈ B from hB.symm ▸ Set.mem_univ _))
  apply hb.of_isomorphic
  unfold logCanonical
  rw [mul_assoc]
  refine Isomorphic.mul (Isomorphic.refl _) ?_
  have old : SNC (f ≫ c) D := ⟨_, _, hE, he⟩
  have hcut := (cuts_boundary old.isCartier).mul cut
  have := hE.finite
  let := Fintype.ofFinite ι
  have eq : vanishingIdeal (Closeds.closure D) * J =
      vanishingIdeal (Closeds.closure (D ∪ f ⁻¹' B)) := by
    rw [boundaryIdeal_eq_prod hE he, boundaryIdeal_eq_prod snc e, Fintype.prod_option, mul_comm]
    rfl
  rw [eq] at hcut
  exact hcut.isomorphic (cuts_boundary plus.isCartier) plus.isCartier

end Vertical

private lemma line_spec (L : (Sp K).Line) : L.Isomorphic 1 := by
  let x : Sp K := Classical.ofNonempty
  obtain ⟨u, hu⟩ := L.exists_frame' x
  have reg : L.Reg (u : (Sp K).Raw) := fun y => (Subsingleton.elim x y) ▸ hu
  exact Isomorphic.symm ⟨u, (mul_one _).trans reg.eq_principal.symm⟩

/-- The pullback of the log canonical line to the generic fibre is its log canonical line;
the pulled-back boundary is again simple normal crossings. -/
lemma generic_log {k : Type} [Field k] [CharZero k]
    [IsIntegral X] [IsIntegral S] [IsIntegral Y]
    {c : S ⟶ Sp k} [Smooth c] {f : X ⟶ S} [LocallyOfFiniteType f]
    {D : Set X} (snc : SNC (f ≫ c) D)
    {i : Sp K ⟶ S} (hi : IsGenericInclusion i)
    {j : Y ⟶ X} {p : Y ⟶ Sp K} (sq : IsPullback j p f i) :
    SNC p (j ⁻¹' D) ∧
      (j.lineMap (logCanonical (f ≫ c) D)).Isomorphic (logCanonical p (j ⁻¹' D)) := by
  have := snc.smooth
  have old := snc.isCartier
  obtain ⟨ι, E, hE, hD⟩ := snc
  have := hE.finite
  let U : X.Opens := ⟨{x | f.SNCAt x E}, AbcDConjecture.AlgebraicGeometry.Scheme.Hom.isOpen_sncAt⟩
  have good (y : Y) : f.SNCAt (j y) E := generic_sncAt c
    (by rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, sq.w,
      _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, hi.apply_eq]) (hE.sncAt _)
  have hp : p.SNC (fun k => (E k).comap j) :=
    AbcDConjecture.AlgebraicGeometry.Scheme.Hom.snc_iff.mpr fun y => (good y).baseChange sq
  have plus : SNC p (j ⁻¹' D) := ⟨_, _, hp, supports_comap hD j⟩
  unfold logCanonical
  rw [map_mul]
  refine ⟨plus, Isomorphic.mul ?_ (boundaryLine_comap_of_eq j old plus.isCartier
    (boundaryIdeal_preimage hE hD hp)).symm⟩
  obtain ⟨v, hv⟩ : ∃ v, v ≫ U.ι = j :=
    ⟨_, IsOpenImmersion.lift_fac U.ι j
      (by rw [_root_.AlgebraicGeometry.Scheme.Opens.range_ι]; rintro _ ⟨y, rfl⟩; exact good y)⟩
  have : Nonempty U := Nonempty.map v inferInstance
  have sq' : IsPullback v p (U.ι ≫ f) i := by
    let upper : IsPullback v (𝟙 Y) U.ι j := .of_vert_isIso_mono ⟨by simp [hv]⟩
    simpa using upper.paste_vert sq
  have : Smooth (U.ι ≫ f) := ((AbcDConjecture.AlgebraicGeometry.Scheme.Hom.snc_iff_on
    (D := E) U).mpr (fun _ hx => hx)).smooth
  rw [← hv, AbcDConjecture.AlgebraicGeometry.Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  apply ((canonicalSpec.canonical_precomp U.ι (constRdim (f ≫ c))).symm.pull v).trans
  rw [← Category.assoc]
  apply ((canonicalSpec.canonical_comp (constRdim (U.ι ≫ f)) (constRdim c)).pull v).trans
  rw [map_mul, ← MonoidHom.comp_apply, ← AbcDConjecture.AlgebraicGeometry.Scheme.Hom.comp_lineMap,
    sq'.w, AbcDConjecture.AlgebraicGeometry.Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  simpa using (canonicalSpec.canonical_baseChange sq' (constRdim _)).symm.mul
    ((line_spec (i.lineMap (canonical c))).pull p)

private lemma logCanonical_big_iff_pair {k : Type} [Field k] [CharZero k]
    {p : X ⟶ Sp k} [IsProjective p] [GeometricallyIntegral p]
    {D : Set X} (hD : IsClosed D) (hne : D ≠ Set.univ) {g : Y ⟶ X} (hg : Resolves p D g) :
    Big (logCanonical (g ≫ p) (g ⁻¹' D)) ↔ Pair p D := by
  have := IsProjective.isProper p
  rw [Comparison.logGeneralTypePair_iff p hD, canonicalSpec.geom_iff hD hne,
    canonicalSpec.logGeneral_iff hg]

/-- Mark the projective closure using a projective log resolution and a vertical divisor. -/
theorem marking : TotalSpaceMarking := by
  intro k K _ _ _ _ C _ c _ _ hc i hi X p _ hp D hD hne hlog
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have := (Comparison.projective_iff c).mp hc
  have := (Comparison.projective_iff p).mp hp
  obtain ⟨Z, π, j, F, hπ, hZ, hj, sq, hF, rfl⟩ := geom_model c hi p hD
  have hF' : F ≠ Set.univ := by rintro rfl; exact hne rfl
  have := GeometricallyIntegral.isIntegral_of_subsingleton (π ≫ c)
  have := GeometricallyIntegral.isIntegral_of_subsingleton p
  obtain ⟨Y, g, ⟨hy, hproj, bir, snc⟩, -⟩ := exists_resolves_projective (π ≫ c) hF hF'
  have : IsProper (π ≫ c) := IsProjective.isProper (π ≫ c)
  have := IsProjective.of_comp g (π ≫ c)
  have := IsProjective.isProper (g ≫ π)
  rw [← Category.assoc] at snc
  -- The resolution restricts to a projective log resolution of the generic fibre.
  let a := pullback.fst g j
  let b := pullback.snd g j
  have sq₀ : IsPullback a b g j := .of_hasPullback _ _
  have sq' := sq₀.paste_vert sq
  have := hi.flat
  have := hi.isPreimmersion
  have : QuasiCompact i := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have : Flat j := MorphismProperty.of_isPullback sq.flip inferInstance
  have bir' := bir.baseChange sq₀
  have := bir'.isDominant
  have := b.denseRange.nonempty
  have : Flat a := MorphismProperty.of_isPullback sq'.flip inferInstance
  have : IsPreimmersion a := MorphismProperty.of_isPullback sq'.flip inferInstance
  have : QuasiCompact a := MorphismProperty.of_isPullback sq'.flip inferInstance
  have := isIntegral_of_flatMono a
  obtain ⟨snc', iso⟩ := generic_log snc hi sq'
  have eq : a ⁻¹' (g ⁻¹' F) = b ⁻¹' (j ⁻¹' F) :=
    congrArg (fun (t : pullback g j ⟶ Z) => t ⁻¹' F) sq₀.w
  rw [eq] at snc' iso
  have res : Resolves p (j ⁻¹' F) b := ⟨inferInstance, inferInstance, bir', snc'⟩
  have big := iso.big_iff.mpr ((logCanonical_big_iff_pair hD hne res).mpr hlog)
  obtain ⟨J, hJ, hJ', sncPlus, bigPlus⟩ := vertical snc sq' big
  let B := F ∪ π ⁻¹' J
  have eqB : j ⁻¹' B = j ⁻¹' F := by
    have hnot : genericPoint C ∉ J := fun h => hJ'
      (Set.eq_univ_of_forall (fun y => (genericPoint_specializes y).mem_closed hJ h))
    ext x
    change j x ∈ F ∨ π (j x) ∈ J ↔ _
    rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, sq.w,
      _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, hi.apply_eq, or_iff_left hnot]
    rfl
  have hB : IsClosed B := hF.union (hJ.preimage π.continuous)
  have hB' : B ≠ Set.univ := fun e => hne (by rw [← eqB, e]; rfl)
  refine ⟨Z, π, j, B, (Comparison.projective_iff π).mpr hπ, hZ, hj, sq, hB, hB', eqB, ?_⟩
  have eqg : g ⁻¹' F ∪ (g ≫ π) ⁻¹' J = g ⁻¹' B := rfl
  rw [eqg, Category.assoc] at sncPlus bigPlus
  exact (logCanonical_big_iff_pair hB hB' ⟨hy, hproj, bir, sncPlus⟩).mp bigPlus

end AbcDConjecture.Vojta.Geometry.Mark
