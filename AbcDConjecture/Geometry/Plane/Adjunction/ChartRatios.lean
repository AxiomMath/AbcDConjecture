/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Geometry.Plane.Adjunction.HomogeneousSections
public import AbcDConjecture.Geometry.Plane.SurfaceCharts
import AbcDConjecture.Geometry.Plane.Smooth.Cover
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Opposites
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.Tactic.Ring

/-! # Coordinate ratios as sections on standard chart overlaps -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization MvPolynomial

namespace AbcDConjecture.Plane.Adjunction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ)

local notation "B" => signedSurfaceGrading n a
local notation "t" => coordClass n a

/-- The standard open `Xᵢ ≠ 0` of the signed surface. -/
abbrev chartOpen (i : Fin 4) : (signedSurface n a).Opens := Proj.basicOpen B (t i)

/-- The ratio `Xⱼ/Xᵢ`, as a section of the structure sheaf on chart `i`. -/
@[expose] def chartCoordinate (i j : Fin 4) : Γ(signedSurface n a, chartOpen n a i) :=
  Proj.awayToSection B (t i) (chartRatio n a i j)

/-- The distinguished ratio `Xᵢ/Xᵢ` is one. -/
@[simp] theorem chartCoordinate_self (i : Fin 4) : chartCoordinate n a i i = 1 := by
  have h : chartRatio n a i i = 1 := by
    apply val_injective (Submonoid.powers (t i))
    simp [chartRatio_eq_mk]
  change (Proj.awayToSection B (t i)).hom (chartRatio n a i i) = 1
  rw [h, map_one]

private theorem chartRatio_awayMap_mul (i h j : Fin 4) :
    let I := awayMap B (coordClass_mem (n := n) (a := a) h) (show t i * t h = t i * t h from rfl)
    let H := awayMap B (coordClass_mem (n := n) (a := a) i) (mul_comm (t i) (t h))
    I (chartRatio n a i j) = I (chartRatio n a i h) * H (chartRatio n a h j) := by
  dsimp only
  apply val_injective (Submonoid.powers (t i * t h))
  rw [val_mul]
  simp only [chartRatio_eq_mk, awayMap_mk, Away.val_mk, pow_one]
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp
  ring

private theorem map_chartCoordinate_mul (i h j : Fin 4) :
    let V := Proj.basicOpen B (t i * t h)
    let li : V ⟶ chartOpen n a i := homOfLE (Proj.basicOpen_mono _ _ _ ⟨_, rfl⟩)
    let lh : V ⟶ chartOpen n a h := homOfLE (Proj.basicOpen_mono _ _ _ ⟨_, mul_comm (t i) (t h)⟩)
    (signedSurface n a).presheaf.map li.op (chartCoordinate n a i j) =
      (signedSurface n a).presheaf.map li.op (chartCoordinate n a i h) *
        (signedSurface n a).presheaf.map lh.op (chartCoordinate n a h j) := by
  let V := Proj.basicOpen B (t i * t h)
  let li : V ⟶ Proj.basicOpen B (t i) := homOfLE (Proj.basicOpen_mono _ _ _ ⟨_, rfl⟩)
  let lh : V ⟶ Proj.basicOpen B (t h) :=
    homOfLE (Proj.basicOpen_mono _ _ _ ⟨_, mul_comm (t i) (t h)⟩)
  let I : Away B (t i) →+* Away B (t i * t h) := awayMap B (coordClass_mem h) rfl
  let H : Away B (t h) →+* Away B (t i * t h) := awayMap B (coordClass_mem i) (mul_comm (t i) (t h))
  have hi : Proj.awayToSection B (t i) ≫ (Proj B).presheaf.map li.op =
      CommRingCat.ofHom I ≫ Proj.awayToSection B (t i * t h) :=
    (Proj.awayMap_awayToSection B (coordClass_mem h) (show t i * t h = t i * t h from rfl)).symm
  have hh : Proj.awayToSection B (t h) ≫ (Proj B).presheaf.map lh.op =
      CommRingCat.ofHom H ≫ Proj.awayToSection B (t i * t h) :=
    (Proj.awayMap_awayToSection B (coordClass_mem i) (mul_comm (t i) (t h))).symm
  change (Proj.awayToSection B (t i) ≫ (Proj B).presheaf.map li.op) (chartRatio n a i j) =
    (Proj.awayToSection B (t i) ≫ (Proj B).presheaf.map li.op) (chartRatio n a i h) *
      (Proj.awayToSection B (t h) ≫ (Proj B).presheaf.map lh.op) (chartRatio n a h j)
  rw [hi, hh]
  have hm : I (chartRatio n a i j) = I (chartRatio n a i h) * H (chartRatio n a h j) :=
    chartRatio_awayMap_mul n a i h j
  let s : Away B (t i * t h) →+* Γ(Proj B, V) := (Proj.awayToSection B (t i * t h)).hom
  change s (I (chartRatio n a i j)) = s (I (chartRatio n a i h)) * s (H (chartRatio n a h j))
  rw [hm, map_mul]

/-- The coordinate ratios on a chart are obtained from those on a second chart by multiplication
by `Xₕ/Xᵢ` on the overlap. -/
theorem chartCoordinate_overlap (i h j : Fin 4) :
    let l := Opens.infLELeft (chartOpen n a i) (chartOpen n a h)
    let r := Opens.infLERight (chartOpen n a i) (chartOpen n a h)
    (signedSurface n a).presheaf.map l.op (chartCoordinate n a i j) =
      (signedSurface n a).presheaf.map l.op (chartCoordinate n a i h) *
        (signedSurface n a).presheaf.map r.op (chartCoordinate n a h j) := by
  let U := chartOpen n a i
  let W := chartOpen n a h
  have H (V : (signedSurface n a).Opens) (li : V ⟶ U) (lh : V ⟶ W)
      (hV : Proj.basicOpen B (t i * t h) = V) :
      (signedSurface n a).presheaf.map li.op (chartCoordinate n a i j) =
        (signedSurface n a).presheaf.map li.op (chartCoordinate n a i h) *
          (signedSurface n a).presheaf.map lh.op (chartCoordinate n a h j) := by
    subst V
    exact map_chartCoordinate_mul n a i h j
  exact H _ _ _ (Proj.basicOpen_mul _ _ _)

/-- The standard open on the signed surface is the spectrum of the affine equation algebra. -/
def chartSpecIso (i : Fin 4) : (chartOpen n a i).toScheme ≅
    Spec (.of (SurfaceChartRing n a i)) :=
  (Proj.basicOpenIsoSpec B (t i) (coordClass_mem i) (by decide)) ≪≫
    (Scheme.Spec.mapIso (canonicalChart n a i).equiv.toCommRingCatIso.op).symm

private theorem chartSpecIso_inv_factor (i : Fin 4) :
    let e : (Proj.basicOpen B (t i)).toScheme ≅ Spec (.of (SurfaceChartRing n a i)) :=
      chartSpecIso n a i
    e.inv = Spec.map (CommRingCat.ofHom (canonicalChart n a i).equiv.toRingHom) ≫
      (Proj.basicOpenIsoSpec B (t i) (coordClass_mem i) Nat.one_pos).inv := by
  let I := Proj.basicOpenIsoSpec B (t i) (coordClass_mem i) Nat.one_pos
  let E := Scheme.Spec.mapIso (canonicalChart n a i).equiv.toCommRingCatIso.op
  change (I ≪≫ E.symm).inv = _
  rw [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Iso.op_hom,
    RingEquiv.toCommRingCatIso_hom]
  rfl

/-- The inverse chart isomorphism followed by the open inclusion is the canonical chart map. -/
theorem chartSpecIso_inv_comp (i : Fin 4) :
    (chartSpecIso n a i).inv ≫ (chartOpen n a i).ι = (canonicalChart n a i).ι := by
  let U := Proj.basicOpen B (t i)
  let e : U.toScheme ≅ Spec (.of (SurfaceChartRing n a i)) := chartSpecIso n a i
  let f : Spec (.of (SurfaceChartRing n a i)) ⟶ Proj B := (canonicalChart n a i).ι
  change e.inv ≫ U.ι = f
  have he : e.inv = Spec.map (CommRingCat.ofHom (canonicalChart n a i).equiv.toRingHom) ≫
      (Proj.basicOpenIsoSpec B (t i) (coordClass_mem i) Nat.one_pos).inv :=
    chartSpecIso_inv_factor n a i
  rw [he, Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  rfl

/-- Dehomogenization identifies standard chart functions with the affine equation algebra. -/
def chartAlgebraIso (i : Fin 4) :
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ (signedSurfaceToSpec n a).appTop ≫
        (signedSurface n a).presheaf.map (homOfLE (le_top : chartOpen n a i ≤ ⊤)).op).hom.toAlgebra
    Γ(signedSurface n a, chartOpen n a i) ≃ₐ[K] SurfaceChartRing n a i := by
  let := ((Scheme.ΓSpecIso (.of K)).inv ≫ (signedSurfaceToSpec n a).appTop ≫
    (signedSurface n a).presheaf.map (homOfLE (le_top : chartOpen n a i ≤ ⊤)).op).hom.toAlgebra
  let U := chartOpen n a i
  let T := CommRingCat.of (SurfaceChartRing n a i)
  let e : U.toScheme ≅ Spec T := chartSpecIso n a i
  let pullback : Γ(U.toScheme, ⊤) ≅ Γ(Spec T, ⊤) := Scheme.Γ.mapIso e.symm.op
  let q : Γ(signedSurface n a, U) ≅ T := U.topIso.symm ≪≫ pullback ≪≫ Scheme.ΓSpecIso T
  let c : CommRingCat.of K ⟶ T := CommRingCat.ofHom (algebraMap K (SurfaceChartRing n a i))
  refine { q.commRingCatIsoToRingEquiv with commutes' := fun b ↦ ?_ }
  have hf : e.inv ≫ U.ι ≫ signedSurfaceToSpec n a = Spec.map c := by
    rw [← Category.assoc, chartSpecIso_inv_comp, canonicalChart_toSpec]
  let ρ := (signedSurface n a).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  have hr : U.ι.appTop = ρ ≫ U.topIso.inv := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
    let P := (signedSurface n a).presheaf
    let j : U.ι ''ᵁ ⊤ ⟶ U := homOfLE U.ι_image_top.le
    let i : U ⟶ ⊤ := homOfLE le_top
    calc
      _ = P.map (i.op ≫ j.op) := congrArg P.map (Subsingleton.elim _ _)
      _ = _ := P.map_comp _ _
  have hPullback : pullback.hom = e.inv.appTop := by
    change (Scheme.Γ.mapIso e.symm.op).hom = _
    rw [Functor.mapIso_hom, Iso.op_hom, Scheme.Γ_map_op, Iso.symm_hom]
  have hq : q.hom = U.topIso.inv ≫ e.inv.appTop ≫ (Scheme.ΓSpecIso T).hom := by
    dsimp only [q]
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, hPullback]
  have h : (signedSurfaceToSpec n a).appTop ≫ U.ι.appTop ≫ e.inv.appTop =
      (Spec.map c).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, Category.assoc, hf]
  have H : (Scheme.ΓSpecIso (.of K)).inv ≫ (signedSurfaceToSpec n a).appTop ≫ ρ ≫ q.hom = c := by
    calc
      _ = (Scheme.ΓSpecIso (.of K)).inv ≫
          ((signedSurfaceToSpec n a).appTop ≫ U.ι.appTop ≫ e.inv.appTop) ≫
            (Scheme.ΓSpecIso T).hom := by simp only [hr, hq, Category.assoc]
      _ = c := by
        rw [h, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun f : CommRingCat.of K ⟶ T ↦ f b) H

/-- Inverse dehomogenization sends an affine chart function to its pullback along the
standard open's isomorphism with the spectrum of the chart ring. -/
theorem chartAlgebraIso_symm_toRingHom (i : Fin 4) :
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ (signedSurfaceToSpec n a).appTop ≫
      (signedSurface n a).presheaf.map (homOfLE (le_top : chartOpen n a i ≤ ⊤)).op).hom.toAlgebra
    CommRingCat.ofHom (chartAlgebraIso n a i).symm.toRingEquiv.toRingHom =
      (Scheme.ΓSpecIso (.of (SurfaceChartRing n a i))).inv ≫ (chartSpecIso n a i).hom.appTop ≫
        (chartOpen n a i).topIso.hom := by
  exact CommRingCat.hom_ext rfl

/-- Dehomogenization sends a nondistinguished coordinate ratio to its corresponding variable. -/
theorem chartAlgebraIso_coordinate (i : Fin 4) (j : {j : Fin 4 // j ≠ i}) :
    chartAlgebraIso n a i (chartCoordinate n a i j) = Ideal.Quotient.mk _ (X j) := by
  let U := Proj.basicOpen B (t i)
  let e : U.toScheme ≅ Spec (.of (SurfaceChartRing n a i)) := chartSpecIso n a i
  let R := CommRingCat.of (Away B (t i))
  let T := CommRingCat.of (SurfaceChartRing n a i)
  let ev : R ⟶ T := CommRingCat.ofHom (canonicalChart n a i).equiv.toRingHom
  let p : U.toScheme ⟶ Spec R := Proj.basicOpenToSpec B (t i)
  have hp : e.inv ≫ p = Spec.map ev := by
    let I : U.toScheme ≅ Spec R := Proj.basicOpenIsoSpec B (t i) (coordClass_mem i) Nat.one_pos
    have he : e.inv = Spec.map ev ≫ I.inv := chartSpecIso_inv_factor n a i
    have hI : I.hom = p := Proj.basicOpenIsoSpec_hom B (t i) (coordClass_mem i) Nat.one_pos
    rw [he, ← hI, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h : p.appTop ≫ e.inv.appTop = (Spec.map ev).appTop := by
    rw [← Scheme.Hom.comp_appTop, hp]
  have hpTop : p.appTop = (Scheme.ΓSpecIso R).hom ≫ Proj.awayToSection B (t i) ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top B (t i)
  have he : Proj.awayToSection B (t i) ≫ U.topIso.inv ≫ e.inv.appTop ≫
      (Scheme.ΓSpecIso T).hom = ev := by
    calc
      _ = (Scheme.ΓSpecIso R).inv ≫ (p.appTop ≫ e.inv.appTop) ≫ (Scheme.ΓSpecIso T).hom := by
        rw [hpTop]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = ev := by rw [h, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  change (Proj.awayToSection B (t i) ≫ U.topIso.inv ≫ e.inv.appTop ≫
    (Scheme.ΓSpecIso T).hom) (chartRatio n a i j) = _
  rw [he]
  exact (canonicalChart n a i).ratio j

/-- The triangular family of monomials in `X₁/X₀` and `X₂/X₀` is independent on chart zero. -/
theorem chartMonomials_independent (hn : 0 < n) (D : ℕ) :
    let U := chartOpen n a 0
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ (signedSurfaceToSpec n a).appTop ≫
        (signedSurface n a).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra
    LinearIndependent K (fun d : MonomialIndex D ↦
      chartCoordinate n a 0 1 ^ (exponents d).1 * chartCoordinate n a 0 2 ^ (exponents d).2) := by
  let U := chartOpen n a 0
  let := ((Scheme.ΓSpecIso (.of K)).inv ≫ (signedSurfaceToSpec n a).appTop ≫
    (signedSurface n a).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra
  let i : {j : Fin 4 // j ≠ 0} := ⟨1, by decide⟩
  let j : {j : Fin 4 // j ≠ 0} := ⟨2, by decide⟩
  let m : {j : Fin 4 // j ≠ 0} := ⟨3, by decide⟩
  let φ := chartAlgebraIso n a 0
  have h := diagonal_monomials_independent (d := m) (i := i) (j := j)
    (by decide) (by decide) (by decide) (fun j ↦ (a j : K)) (a 0 : K) hn (a 3).ne_zero D
  apply LinearIndependent.of_comp φ.toLinearMap
  convert h using 1
  funext d
  change φ (chartCoordinate n a 0 i.val ^ _ * chartCoordinate n a 0 j.val ^ _) = _
  rw [map_mul, map_pow, map_pow, chartAlgebraIso_coordinate, chartAlgebraIso_coordinate,
    map_mul, map_pow, map_pow]

/-- The four standard opens cover the signed surface. -/
theorem chartOpen_cover : ⊤ ≤ ⨆ i, chartOpen n a i := by
  have h : (⨆ i : Fin 4, (canonicalChart n a i).ι.opensRange) = ⊤ :=
    (signedSurfaceChartCover (canonicalChart n a)).iSup_opensRange
  have hRange (i : Fin 4) : (canonicalChart n a i).ι.opensRange = chartOpen n a i := by
    apply SetLike.coe_injective
    change Set.range (canonicalChart n a i).ι = (chartOpen n a i : Set (signedSurface n a))
    rw [← chartSpecIso_inv_comp]
    exact congrArg SetLike.coe <| (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
      (chartOpen n a i).opensRange_ι
  simpa only [hRange] using h.ge

end

end AbcDConjecture.Plane.Adjunction
