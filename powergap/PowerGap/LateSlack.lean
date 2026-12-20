/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LateSelection
public import PowerGap.Spacing

/-! Reserve a quarter of each tracking error for the radius of the original cover. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n h r w i j p q : ℕ} {D z δ : ℝ} {a : Schedule n h r w}

set_option exponentiation.threshold 25000000

def Roomy (a : Schedule n h r w) : Prop :=
  ∀ i, (i+1)*r < n → 3*a.δ i+8*a.τ i ≤ 3*a.δ (i+1)

def tighter (a : Schedule n h r w) (e : Roomy a) : Schedule n h r w :=
  { a with
    δ := fun i => (3/4:ℝ)*a.δ i
    initial := mul_nonneg (by norm_num) a.initial
    error := fun i hi => by linarith only [e i hi] }

theorem roomy_geometric (np : 0 < n) (hp : 0 < h) (rp : 0 < r)
    (room : 2*n*w ≤ r*h) (steps : n ≤ j*r)
    (huge : 80000*(n:ℝ) ≤ z) (dp : 2 ≤ D) :
    Roomy (geometric np hp rp room steps huge dp) := by
  intro i _
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have zp : 0 < z := by linarith
  have e : 3*gap j z i ≤ cut j z i := by
    rw [gap_exact zp,← mul_assoc]
    apply mul_le_of_le_one_left (by unfold cut; positivity)
    rw [← mul_div_assoc,div_le_one zp]
    linarith
  have h : gap j z (i+1) = 3*cut j z i := by
    unfold gap cut
    rw [mul_div_assoc]
  change 3*gap j z i+8*cut j z i ≤ 3*gap j z (i+1)
  linarith only [e,h]

theorem slack_width (pp : 1 ≤ (p:ℝ)) (qp : 1 ≤ (q:ℝ)) (floor : 2 ≤ p*δ) :
    2*(q:ℝ)*(3/4*δ)+((p:ℝ)^100)⁻¹ ≤ 2*(q:ℝ)*δ := by
  have pos := zero_lt_one.trans_le pp
  have dp : 0 ≤ δ := nonneg_of_mul_nonneg_right (le_trans (by norm_num) floor) pos
  have g := mul_le_mul_of_nonneg_right (le_self_pow₀ pp (by decide : 100 ≠ 0)) dp
  have b : ((p:ℝ)^100)⁻¹ ≤ δ/2 := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    linarith only [g,floor]
  linarith only [b,le_mul_of_one_le_left dp qp]

end Sketch
end BGT.Gap.Power.Rotations
