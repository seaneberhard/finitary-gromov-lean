/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Minimum

/-! Two types of test for the minimum principle. Exponentials
bound linear functionals. Inverse powers exclude small values of
nonnegative quadratic forms, with a budget proportional to rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a M : ℝ} {k : ℕ}
namespace Potential

theorem dot_deriv (x v : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun r => v ⬝ᵥ line x i r) (v i) t := by
  simp only [line,dotProduct_add,dotProduct_smul,dotProduct_single_one,smul_eq_mul]
  simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (v i)).const_add (v ⬝ᵥ x))

def linear (v : ι → ℝ) : Potential ι where
  f x := exp (v ⬝ᵥ x)
  d x i := exp (v ⬝ᵥ x) * v i
  dd x i := exp (v ⬝ᵥ x) * v i * v i
  nonneg _ := (exp_pos _).le
  cont := (continuous_finsetSum _ (fun j _ => (continuous_const (y := v j)).mul (continuous_apply j))).rexp
  first x i t := (dot_deriv x v i t).exp
  second x i t := (dot_deriv x v i t).exp.mul_const _

theorem op_linear (v x : ι → ℝ) : (linear v).op x =
    exp (v ⬝ᵥ x) * ((v ⬝ᵥ v) - (v ⬝ᵥ x)) := by
  simp only [op,linear]
  rw [mul_sub,dotProduct,dotProduct,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem linear_bound (v x : ι → ℝ) (unit : v ⬝ᵥ v ≤ 1) : (linear v).op x ≤ 1 := by
  rw [op_linear]
  refine (mul_le_mul_of_nonneg_left (show v ⬝ᵥ v - v ⬝ᵥ x ≤ exp (-(v ⬝ᵥ x)) from
    by linarith only [unit,Real.add_one_le_exp (-(v ⬝ᵥ x))]) (exp_pos _).le).trans ?_
  rw [← exp_add,add_neg_cancel,exp_zero]

theorem linear_drop (v x : ι → ℝ) (unit : v ⬝ᵥ v ≤ 1) (large : 2 ≤ v ⬝ᵥ x) :
    (linear v).op x ≤ -exp (v ⬝ᵥ x) := by
  rw [op_linear]
  nlinarith only [exp_pos (v ⬝ᵥ x),unit,large]

theorem deriv_inv_pow {f : ℝ → ℝ} {t c : ℝ} (h : HasDerivAt f c t) (p : 0 < f t) (k : ℕ) :
    HasDerivAt (fun u => (f u ^ k)⁻¹) (-(k:ℝ) * (f t ^ (k+1))⁻¹ * c) t := by
  apply ((h.pow k).inv (by simpa only [Pi.pow_apply] using (pow_pos p k).ne')).congr_deriv
  simp only [Pi.pow_apply]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one,pow_succ (f t) (k+1),pow_succ (f t) k]
    field_simp

def reciprocal (P : Potential ι) (k : ℕ) (a : ℝ) (ha : 0 < a) : Potential ι where
  f x := ((a + P.f x)^k)⁻¹
  d x i := -(k:ℝ) * ((a + P.f x)^(k+1))⁻¹ * P.d x i
  dd x i := (k:ℝ) * ((a + P.f x)^(k+1))⁻¹ *
    (((k:ℝ)+1)/(a + P.f x) * P.d x i ^ 2 - P.dd x i)
  nonneg x := inv_nonneg.mpr (pow_nonneg (ha.le.trans (le_add_of_nonneg_right (P.nonneg _))) _)
  cont := ((continuous_const.add P.cont).pow k).inv₀ (fun x =>
    (pow_pos (add_pos_of_pos_of_nonneg ha (P.nonneg x)) k).ne')
  first x i t := deriv_inv_pow ((P.first x i t).const_add a)
    (add_pos_of_pos_of_nonneg ha (P.nonneg _)) k
  second x i t := by
    have pos : 0 < a + P.f (line x i t) := add_pos_of_pos_of_nonneg ha (P.nonneg _)
    have h := deriv_inv_pow ((P.first x i t).const_add a) pos (k+1)
    apply ((h.const_mul (-(k:ℝ))).mul (P.second x i t)).congr_deriv
    rw [pow_succ _ (k+1),Nat.cast_add,Nat.cast_one]
    field_simp
    ring

theorem op_reciprocal (P : Potential ι) (k : ℕ) (ha : 0 < a) (x : ι → ℝ) :
    (P.reciprocal k a ha).op x = (k:ℝ)*((a+P.f x)^(k+1))⁻¹ *
      (((k:ℝ)+1)/(a+P.f x) * (∑ i, P.d x i ^ 2) - P.op x) := by
  simp only [op,reciprocal,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

structure Spread (P : Potential ι) (k : ℕ) (M : ℝ) : Prop where
  grad : ∀ x, (∑ i, P.d x i ^ 2) ≤ 4 * P.f x
  lap : ∀ x, 4*((k:ℝ)+1) + 2 - M * P.f x ≤ P.op x

end Potential

end BGT.Gap.Power.Test
