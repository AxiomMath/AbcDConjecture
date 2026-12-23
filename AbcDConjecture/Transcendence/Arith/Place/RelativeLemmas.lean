/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Relative
public import AbcDConjecture.Transcendence.Arith.Place.Product
import Mathlib.RingTheory.DedekindDomain.Different

/-! # Basic facts on places in extensions -/

@[expose] public section
noncomputable section

open NumberField Function Filter Topology

namespace AbcDConjecture.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}

/-- Fibre over a place. -/
abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}

instance (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype
instance (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩

lemma finrank_eq (h : w.comap i = v) :
    letI := mapAlgebra i h
    Module.finrank v.Completion w.Completion = w.relDeg i := by
  rw [relDeg, deg_eq_mul_finrank i h, h, Nat.mul_div_cancel_left _ v.deg_pos]

lemma deg_eq (h : w.comap i = v) : w.deg = v.deg * w.relDeg i := by
  rw [deg_eq_mul_finrank i h, finrank_eq h]

@[simp] lemma relDeg_id (v : Place K) : v.relDeg (RingHom.id K) = 1 := by
  rw [relDeg, comap_id, Nat.div_self v.deg_pos]

lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]

lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm

lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  classical
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v

lemma mul_relDeg_weight [Algebra K L] (h : w.comap (algebraMap K L) = v) :
    w.relDeg (algebraMap K L) * v.weight = Module.finrank K L * w.weight := by
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [weight, weight, deg_eq h, ← Module.finrank_mul_finrank ℚ K L]
  push_cast
  field_simp

@[simp] lemma coe_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    (mapUnits h x : w.Completion) = map i h x := rfl

@[simp] lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  Units.ext (map_algebraMap i h x)

@[simp] lemma mapUnits_id (v : Place K) (x : v.Completionˣ) :
    mapUnits v.comap_id x = x := Units.ext (DFunLike.congr_fun (map_id v) x.val)

lemma normMap_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val

@[simp] lemma normMap_id (v : Place K) (x : v.Completionˣ) :
    normMap v.comap_id x = x := by simpa using normMap_mapUnits v.comap_id x

end Place

namespace FinPlace

open Place

variable (v : FinPlace K)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))

variable {v} {w : FinPlace L} {i : K →+* L}

omit [NumberField K] [NumberField L] in
lemma over (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h

omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩

omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal

omit [NumberField K] [NumberField L] in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal

omit [NumberField K] in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)

lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq (over (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..

lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]

lemma relE_equiv (e : K ≃+* L) (w : FinPlace L) : w.relE e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_right this

@[simp] lemma relE_id (v : FinPlace K) : v.relE (RingHom.id K) = 1 :=
  relE_equiv (.refl _) v

lemma relF_equiv (e : K ≃+* L) (w : FinPlace L) : w.relF e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_left this

@[simp] lemma relF_id (v : FinPlace K) : v.relF (RingHom.id K) = 1 :=
  relF_equiv (.refl _) v

lemma eventually_relE (i : K →+* L) : ∀ᶠ w : FinPlace L in cofinite, w.relE i = 1 := by
  let := i.toAlgebra
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ from differentIdeal_ne_bot)
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx0
  filter_upwards [eventually_iff_fin.mp (eventually_one hx')] with w hw
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      (w.abv_eq_one_iff x).mp hw ((Ideal.dvd_iff_le.mp hd) hx)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

end FinPlace

namespace Place

instance (e : K ≃+* L) (v : Place K) : Subsingleton (Above e.toRingHom v) where
  allEq w z := Subtype.ext
    ((comap_symm_eq e w.property).symm.trans (comap_symm_eq e z.property))

instance (v : Place K) : Subsingleton (Above (RingHom.id K) v) :=
  inferInstanceAs (Subsingleton (Above (RingEquiv.refl K).toRingHom v))

variable [Algebra K L] (g : Gal(L/K)) (w : Place L)

omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  show (g⁻¹ • g • w) = w from inv_smul_smul ..

omit [NumberField K] in
@[simp] lemma base_smul : (g • w).base = w.base := base_comap ..

omit [NumberField K] in
@[simp] lemma deg_smul : (g • w).deg = w.deg := by
  rw [deg_eq (comap_smul_self g w)]
  exact (congrArg (w.deg * ·) (relDeg_equiv g.toRingEquiv _)).trans (mul_one _)

omit [NumberField K] in
@[simp] lemma weight_smul : (g • w).weight = w.weight := by simp [weight]

omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := abv_comap ..

omit [NumberField K] in
@[simp] lemma abv_smul_apply (x : L) : (g • w).abv (g x) = w.abv x := by
  simp [abv_smul]

@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  ext fun x => by simp [abv_smul]

@[simp] lemma relDeg_smul :
    (g • w).relDeg (algebraMap K L) = w.relDeg (algebraMap K L) := by simp [relDeg]

instance (v : Place K) : MulAction Gal(L/K) (Above (algebraMap K L) v) where
  smul s z := ⟨s • z.val, (comap_smul _ _).trans z.property⟩
  one_smul _ := Subtype.ext (one_smul Gal(L/K) _)
  mul_smul s t _ := Subtype.ext (mul_smul s t _)

@[simp] lemma Above.val_smul {v : Place K} (z : Above (algebraMap K L) v) :
    (g • z).val = g • z.val := rfl

end Place

namespace FinPlace

abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}

open Place

variable (i : K →+* L) (v : FinPlace K)

def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, over w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩

instance : Fintype (Above i v) := Fintype.ofEquiv _ (aboveEquiv i v).symm
instance : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩

variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)

omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  Place.fin.inj (Place.comap_smul_self g (fin w))

@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  Place.fin.inj (Place.comap_smul g (fin w))

omit [NumberField K] in
@[simp] lemma resPrime_smul : (g • w).resPrime = w.resPrime := resPrime_comap ..

omit [NumberField K] in
@[simp] lemma e_smul : (g • w).e = w.e := by
  rw [e_eq (comap_smul_self g w)]
  exact (congrArg _ (relE_equiv g.toRingEquiv _)).trans (mul_one _)

@[simp] lemma relE_smul :
    (g • w).relE (algebraMap K L) = w.relE (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).e_pos
  rw [← e_eq (comap_smul g w), ← e_eq (i := algebraMap K L) rfl, e_smul]

omit [NumberField K] in
@[simp] lemma f_smul : (g • w).f = w.f := by
  rw [f_eq (comap_smul_self g w)]
  exact (congrArg _ (relF_equiv g.toRingEquiv _)).trans (mul_one _)

@[simp] lemma relF_smul :
    (g • w).relF (algebraMap K L) = w.relF (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).f_pos
  rw [← f_eq (comap_smul g w), ← f_eq (i := algebraMap K L) rfl, f_smul]

omit [NumberField K] in
@[simp] lemma absNorm_smul : (g • w).asIdeal.absNorm = w.asIdeal.absNorm := by
  simp [absNorm_eq]

end FinPlace

end AbcDConjecture.Transcendence.Arith
