/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.Orbit
public import AbcDConjecture.ABC.Decoder.PacketStrong
public import AbcDConjecture.ABC.Decoder.Slot
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Packet frames and coefficient functionals

A frame picks a section of the common projection for each mask. `liftAmbient` expresses the ambient
functionals as linear combinations of translated coefficient functionals. This identity applies to
inputs from the section and to unrestricted inputs.
-/

@[expose] public section

noncomputable section
namespace AbcDConjecture.ABC.Decoder

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s]

/-- Rows indexed by ambient test monomials, columns by translated coefficient
functionals. -/
def Orbit.pointMat (o : Orbit p s) (q : ℕ) (g : G s ℤ) :
    Matrix (Ambient p s q) (Ambient p s q) (ZMod p) :=
  .of fun u v => AddMonoidAlgebra.coeff (aeval (o.point g) (monomial u.val (1 : ZMod p))) v.val

/-- Projection selecting the common test coordinates. -/
def testProj (p s q : ℕ) (a : ℝ) :
    Matrix (Aperture p s q a) (Ambient p s q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0

omit [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p s q a) (v : Ambient p s q) :
    testProj p s q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl

structure FrameData (o : Orbit p s) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p s q a)
  frame : G s ℤ → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)
  left_inv (g : G s ℤ) : testProj p s q a * frame g = 1
  /-- Any input can be written in translated coefficients. For the section,
  this uses only coefficients in the prescribed aperture. -/
  liftAmbient (g : G s ℤ)
      (P : Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p s q,
        a * q * (p : ℝ) ^ (s - 1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)

def FrameData.packet {o : Orbit p s} {q : ℕ} {a : ℝ}
    (d : FrameData o q a) : Packet (G s ℤ) p where
  V := Ambient p s q
  B := Aperture p s q a
  inhB := d.nonempty
  π := testProj p s q a
  F := d.frame
  left_inv := d.left_inv

def FrameStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s] (o : Orbit p s)
    (q : ℕ) (a : ℝ), 2 ≤ s → s ^ 3 ≤ q → 0 < a → a ≤ 1 / 4 →
    ∃ d : FrameData o q a, d.packet.Strong a q

end AbcDConjecture.ABC.Decoder
