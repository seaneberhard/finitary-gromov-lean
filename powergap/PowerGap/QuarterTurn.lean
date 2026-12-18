/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreCost

/-! A dimension-free comparison of the values of a convex function at two independent Gaussian points. Use as many steps of a quarter turn as the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {f : F → F} {p : F → ℝ} {u v : ℝ}

def pathScore (f : F → F) (v : ℝ) (n : ℕ) (z : F × F) :=
  (∑ i ∈ range n, stepScore f v i z)*(n:ℝ)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem path_bound (b : ∀ g, ‖f g‖ ≤ 1)
    (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) {n : ℕ} (finish : (n:ℝ)*v = Real.pi/2) (z : F × F) :
    (p z.1-p z.2)^2 ≤ pathScore f v n z := by
  let y (i : ℕ) := p (spinPair (i*v) z).1
  have e : p z.1-p z.2 = ∑ i ∈ range n, (y i-y (i+1)) := by
    rw [sum_range_sub']
    simp only [y,Nat.cast_zero,zero_mul,spin_zero,finish,spin_end]
  rw [e,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _).trans
    ((sum_abs_square (fun i => y i-y (i+1)) n).trans ?_)
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  unfold y
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact spinScore_both b h (i*v) v z

theorem path_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (n : ℕ) :
    Integrable (pathScore f v n) (twins F) :=
  (integrable_finsetSum _ (fun i _ => step_int c b v i)).mul_const _

theorem path_cost (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (v : ℝ) (n : ℕ) :
    (∫ z, pathScore f v n z ∂twins F) ≤
      (n:ℝ)*(4*v^4*dR F+4*v^2)*n := by
  unfold pathScore
  rw [integral_mul_const,integral_finsetSum _ (fun i _ => step_int c b v i)]
  exact mul_le_mul_of_nonneg_right
    ((sum_le_sum (s := range n) (fun i _ => step_avg c b v i)).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul])) (by positivity)

theorem path_finish (p : 1 ≤ a) (e : a*v = Real.pi/2) :
    a*(4*v^4*a+4*v^2)*a ≤ 80 := by
  have z : 0 ≤ a := zero_le_one.trans p
  have u : v^2*a ≤ 4 := by
    have l := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi/2)
      (by linarith only [Real.pi_le_four] : Real.pi/2 ≤ 2) 2
    rw [← e,mul_pow] at l
    linarith only [l,mul_le_mul_of_nonneg_right (show a ≤ a^2 by nlinarith only [p]) (sq_nonneg v)]
  have t : (a*v)^2 ≤ 4 := by
    rw [e]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi/2)
      (by linarith only [Real.pi_le_four] : Real.pi/2 ≤ 2) _).trans (by norm_num)
  linarith only [mul_le_mul t u (mul_nonneg (sq_nonneg _) z) (by norm_num),t]

end Sketch
end BGT.Gap.Power.Rotations
