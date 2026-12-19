/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseMatrix

/-! Arithmetic for iterating a fourth-power lower bound against a fifth-power error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {h B u q c y z : ℝ}

theorem pulse_scale (p : 32 ≤ B) (a : 0 < h) (b : h ≤ 1)
    (v : B^5 * h^5 ≤ u^4) (e : q = u^2 / B) :
    h^3 ≤ q ∧ B^5 * (2*h^2)^5 ≤ q^4 ∧ u^4 = B^2*q^2 := by
  have i : 0 < B := by linarith only [p]
  have r : u^4 = B^2*q^2 := by
    rw [e]
    field_simp
  have l : B^3*h^5 ≤ q^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < B^2 by positivity)
    rw [← r]
    convert v using 1
    ring
  have n : 1 ≤ B^3 := one_le_pow₀ (by linarith only [p])
  have j : (h^3)^2 ≤ q^2 := calc
    _ = h*h^5 := by ring
    _ ≤ B^3*h^5 := mul_le_mul_of_nonneg_right (b.trans n) (by positivity)
    _ ≤ _ := l
  have k := pow_le_pow_left₀ (show 0 ≤ B^3*h^5 by positivity) l 2
  refine ⟨le_of_sq_le_sq j (by rw [e];positivity),?_,r⟩
  calc
    _ = 32 * (B^5 * h^10) := by ring
    _ ≤ B * (B^5 * h^10) := mul_le_mul_of_nonneg_right p (by positivity)
    _ = (B^3*h^5)^2 := by ring
    _ ≤ (q^2)^2 := k
    _ = _ := by ring

theorem pulse_contradiction (a : 0 < h) (b : 32 ≤ B) (v : B^5 * h^5 ≤ u^4)
    (e : u^4 = B^2*q^2) (w : u^4 ≤ c*q^2) (d : c < B^2) : False := by
  have i : 0 < B := by linarith only [b]
  have j : 0 < q^2 := by
    by_contra! z
    have s := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg B) z
    have m : 0 < B^5*h^5 := by positivity
    linarith only [s,m,v,e]
  exact (mul_lt_mul_of_pos_right d j).not_ge (e.ge.trans w)

end Sketch
end BGT.Gap.Power.Rotations
