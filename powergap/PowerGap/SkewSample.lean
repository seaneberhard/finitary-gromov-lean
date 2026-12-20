/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SharpTrace
public import PowerGap.TraceSample

/-! Apply the collective bound to the weighted variance and allow a saving in each precision budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem discounted_cost (big : 6000001 ≤ t)
    {i s h l : ℕ} {d r : ℝ} (hi : power t i ≤ d) (lo : r ≤ (power t l)⁻¹)
    (room : h*4+s*2 < i+l) :
    ((power t s)^2*power t h) * (2*(2*(4*(power t h*(1024*power t h^2*
      (r+(power t l)⁻¹)*d⁻¹))))) ≤ 1/2 := by
  have p := (power_pos big _).trans_le hi
  have lp := power_pos big l
  have u : (r+(power t l)⁻¹)*power t l ≤ 2 := by
    rw [add_mul,inv_mul_cancel₀ lp.ne']
    have e := mul_le_mul_of_nonneg_right lo lp.le
    rw [inv_mul_cancel₀ lp.ne'] at e
    linarith only [e]
  have hp := power_pos big h
  have sp := power_pos big s
  have a : (power t h)^4 = power t (h*4) := by simp only [power,Nat.cast_pow,pow_mul]
  have b : (power t s)^2 = power t (s*2) := by simp only [power,Nat.cast_pow,pow_mul]
  have w := power_gain big room (by norm_num : (65536:ℝ) ≤ 6000001)
  rw [← power_mul,← a,← b,← power_mul] at w
  apply le_of_mul_le_mul_right _ p
  simp only [mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  apply le_of_mul_le_mul_right _ lp
  linarith only [w,mul_le_mul_of_nonneg_right hi lp.le,mul_le_mul_of_nonneg_left u
    (show 0 ≤ 32768*(power t h)^4*(power t s)^2 by positivity)]

variable [Nontrivial E]

theorem fast_expectation {c : ℝ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c^2 ≤ dR E) :
    law.mean (sumErrors L (units4 J K) X Z) ≤
      2*(4*(L*(1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+c⁻¹)*(dR E)⁻¹))) := by
  have cp' := zero_lt_one.trans_le cp
  have aux (m : ℕ) (i : Fin 4) (k : ℕ) (u : k ∈ range L) :
      law.mean (fun U => (coordinateError (units4 J K) X Z U m i k)^2) ≤
        1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+c⁻¹)*(dR E)⁻¹ := by
    have l := mem_range.mp u
    have r := mul_small ((adjoint.norm_map _).le.trans (units4_bound s i)) (pow_small x (m+1))
    refine (sharp_loop_square (k := k) big dim a s x z r (by omega) cp fit).trans ?_
    have h := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have b := dR_nonneg E
    gcongr
    exact_mod_cast l
  unfold sumErrors
  simp_rw [expect_sum,weighted_mean,expect_sum]
  apply rowWeight_bound
  · have := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have := dR_nonneg E
    positivity
  intro m
  refine (sum_le_sum fun i _ =>
    sum_le_sum fun k hk => aux m i k hk).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

end Sketch
end BGT.Gap.Power.Rotations
