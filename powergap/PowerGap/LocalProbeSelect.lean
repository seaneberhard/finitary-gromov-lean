/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalProbePower

/-! One list of tests with either of the two output accuracies required by the descent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
set_option exponentiation.threshold 25000000
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {t i k b : ℕ}

theorem probe_error_price (big : 6000001 ≤ n) (d : a ≤ n) (low : j ≤ n)
    (hi : k+4 ≤ 990) :
    (2*invPower n 990+invPower n 1000+2*j*invPower n (k+4))*√a ≤ invPower n k := by
  have e : (n:ℝ) = power n 1 := by simp [power]
  have a₁ : (j:ℝ) ≤ power n 1 := e ▸ (Nat.cast_le.mpr low)
  have a₂ : √a ≤ power n 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨(power_pos big _).le,d.trans (e.trans_le
      (le_self_pow₀ (power_one big _) (by decide)))⟩
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right a₂ (by
    have := invPower_pos big 990
    have := invPower_pos big 1000
    have := invPower_pos big (k+4)
    positivity)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (power_pos big 1).le)
    (power_inv_bound big (by omega : 1+k ≤ k+1))
  have z := mul_le_mul_of_nonneg_right a₁ (invPower_pos big (k+4)).le
  linarith only [z,invPower_gain big (by omega : k+1 < 990) (by norm_num : (6:ℝ) ≤ 6000001),
      invPower_gain big (by omega : k+1 < 1000) (by norm_num : (3:ℝ) ≤ 6000001),
      power_inv_gain big (by omega : 1+(k+1) < k+4) (by norm_num : (6:ℝ) ≤ 6000001)]

theorem probe_cost_scale [Nontrivial E]
    (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n) (low : j ≤ n)
    (gain : (3/4:ℝ)^j ≤ invPower n 2020) (hi : k+4 ≤ 990) :
    ProbeCost E ((n^6130)^j) j (invPower n (k+4)) (invPower n k) := by
  intro D one
  have d : (finrank ℝ E:ℝ) ≤ n := Nat.cast_le.mpr dim
  have nn : 0 ≤ (finrank ℝ E:ℝ) := by positivity
  obtain ⟨s,sub,c,h⟩ := probe_conjugacy (j := j) one (invPower_pos big 3060).le
    (one_le_pow₀ (by omega : 1 ≤ n)) (probe_many_power big d nn 3060)
    (invPower_pos big 1000).le (probe_many_power big d nn 1000)
    (invPower_pos big 990).le (probe_energy_power big d nn low gain)
  refine ⟨s,sub,c,fun U u W w => ?_⟩
  rw [ce.op_eq]
  exact (h U _ (invPower_pos big (k+4)).le (fun V v =>
    (ce.op_eq V U).symm.trans_le (u V v)) W w).trans (probe_error_price big d low hi)

end Sketch
end BGT.Gap.Power.Rotations
