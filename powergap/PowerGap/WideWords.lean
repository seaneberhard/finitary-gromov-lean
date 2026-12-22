/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WideShell

/-! An amplified family serves as the next alphabet. All original random conjugators are then single words in the enlarged symmetric set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

def coarseBlock (t q : ℕ) := t^421000*(4*q+1)

theorem block_short (big : 6000001 ≤ t) (q : ℕ) : 2*q+1 ≤ coarseBlock t q := by
  unfold coarseBlock
  have tp : 0 < t := by omega
  exact (show 2*q+1 ≤ 4*q+1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos tp _))

theorem block_length (big : 6000001 ≤ t) (q j : ℕ) :
    (coarseBlock t q+coarseBlock t q)*t^742001 ≤ orbitLength t q j := by
  refine le_trans ?_ (orbit_poly big q j 1163002 (by decide))
  rw [show 1163002=421000+742001+1 by decide,pow_succ t (421000+742001),pow_add t 421000 742001]
  have b : (4*q+1)+(4*q+1) ≤ t*(q+1) := by
    have f := Nat.mul_le_mul_right (q+1) (by omega : 8 ≤ t)
    omega
  unfold coarseBlock
  calc
    _ = (t^421000*t^742001)*((4*q+1)+(4*q+1)) := by ring
    _ ≤ _ := by rw [mul_assoc (t^421000*t^742001) t]; exact Nat.mul_le_mul_left _ b

omit [FiniteDimensional ℝ E] in
theorem relatives_block {a : Finset (Rot E)} (sym : D⁻¹ = D) (sub : a ⊆ D^m) :
    relatives a id ⊆ D^(m+m) := by
  rw [pow_add]
  intro V hv
  obtain ⟨⟨X,Y⟩,w,rfl⟩ := mem_image.mp hv
  obtain ⟨x,y⟩ := mem_product.mp w
  have u : X⁻¹ ∈ (D^m)⁻¹ := mem_inv.mpr ⟨X,sub x,rfl⟩
  rw [← inv_pow,sym] at u
  exact mul_mem_mul u (sub y)

omit [DecidableEq (Rot E)] in
theorem regular_shell {u : ℕ} (big : 6000001 ≤ t) (small : u ≤ 371000) (low : invPower t u ≤ ρ)
    (high : ρ < invPower t 100) (mix : Mixes law (invPower t (u+u))) :
    Feasible law 1 (t^742001) ρ (invPower t 100) := by
  have a := pow_le_pow_left₀ (invPower_pos big _).le low 2
  rw [sq (invPower _ _),invPower_mul] at a
  have w : Mixes law (ρ^2) := by
    intro B M b m s
    exact (mix _ _ b m s).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (invPower_pos big _).le a 2) (by norm_num)))
  obtain ⟨n,h,y,z⟩ := choose_steps ((invPower_pos big _).trans_le low)
    (invPower_pos big 100) (scale_small big) high
  refine ⟨ρ^2,n,w,le_rfl,h,y,?_,z,steps_fit big ((invPower_mono big small).trans low) y⟩
  linarith only [mul_le_mul_of_nonneg_right y (sq_nonneg ρ)]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
