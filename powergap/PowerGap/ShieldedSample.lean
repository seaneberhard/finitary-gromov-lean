/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ShieldedRule
public import PowerGap.PairedErrors

/-! The projected trace recurrence has a second moment bound independent of the exceptional rank. -/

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

variable [Nontrivial E] {c : ℝ}

theorem shielded_loop_square (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c^2 ≤ dR E) :
    law.mean (fun U => (loopSum (screen P (units4 J K)) B X (spun Z U) k)^2) ≤
      1024*(k+1:ℝ)^2*(squareRank 0 (dR E)+c⁻¹)*(dR E)⁻¹ := by
  let e := stdOrthonormalBasis ℝ E
  have q := zero_lt_one.trans_le cp
  have l := shielded_collected e big dim a s p x z y small q fit
  have u := square_comparison
    (fun U => screened_diff e p.bound (units4_bound s) y x (spun_small z U) k) l
  have g := (le_self_pow₀ cp (by decide : 2 ≠ 0)).trans fit
  exact u.trans (collected_budget dR_pos le_rfl q (collected_stride big dim q g) k)

theorem shielded_expectation {c : ℝ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c^2 ≤ dR E) :
    law.mean (sumErrors L (screen P (units4 J K)) X Z) ≤
      2*(4*(L*(1024*(L:ℝ)^2*(squareRank 0 (dR E)+c⁻¹)*(dR E)⁻¹))) := by
  have cp' := zero_lt_one.trans_le cp
  have aux (m : ℕ) (i : Fin 4) (k : ℕ) (u : k ∈ range L) :
      law.mean (fun U => (coordinateError (screen P (units4 J K)) X Z U m i k)^2) ≤
        1024*(L:ℝ)^2*(squareRank 0 (dR E)+c⁻¹)*(dR E)⁻¹ := by
    have l := mem_range.mp u
    have r := mul_small ((adjoint.norm_map _).le.trans (screen_bound p.bound (units4_bound s) i)) (pow_small x (m+1))
    refine (shielded_loop_square (k := k) big dim a s p x z r (by omega) cp fit).trans ?_
    have h := squareRank_nonneg (r := 0) (dR_nonneg E)
    have b := dR_nonneg E
    gcongr
    exact_mod_cast l
  unfold sumErrors
  simp_rw [expect_sum,weighted_mean,expect_sum]
  apply rowWeight_bound
  · have := squareRank_nonneg (r := 0) (dR_nonneg E)
    have := dR_nonneg E
    positivity
  intro m
  refine (sum_le_sum fun i _ =>
    sum_le_sum fun k hk => aux m i k hk).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

theorem shielded_scaled {i h l u : ℕ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*t^h+17 ≤ momentOrder t (finrank ℝ E))
    (hi : power t i ≤ dR E) (fit : (power t u)^2 ≤ dR E)
    (lo : squareRank 0 (dR E) ≤ (power t u)⁻¹)
    (room : h*4+l*2 < i+u) :
    law.mean (scaledErrors t h l (screen P (units4 J K)) X Z) ≤ 1/2 := by
  unfold scaledErrors
  rw [weighted_mean]
  refine le_trans ?_ (discounted_cost big hi lo room)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (power_pos big _).le)
  unfold bothErrors
  rw [Law.mean_add,rev,two_mul]
  exact add_le_add (shielded_expectation big dim a s p x z small (power_one big _) fit)
    (shielded_expectation big dim a s p z x small (power_one big _) fit)

end Sketch
end BGT.Gap.Power.Rotations
