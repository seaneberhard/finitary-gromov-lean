/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFiniteRotation

/-! An elementary subgaussian estimate for a finite average of signs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


def rademacher (s : Bool) : ℝ := if s then 1 else -1

theorem sign_pair (a : ℝ) :
    ∑ b : Bool, exp (rademacher b * a) ≤ 2*exp (a^2) := by
  simp only [Fintype.sum_bool,rademacher,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul]
  by_cases h : |a| ≤ 1
  · have i := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
    have j := (abs_le.mp (abs_exp_sub_one_sub_id_le (by rwa [abs_neg] : |-a| ≤ 1))).2
    rw [even_two.neg_pow] at j
    linarith only [i,j,Real.add_one_le_exp (a^2)]
  have v := le_self_pow₀ (le_of_not_ge h : 1 ≤ |a|) (by decide : 2 ≠ 0)
  rw [sq_abs] at v
  linarith only [exp_le_exp.mpr ((le_abs_self _).trans v),
    exp_le_exp.mpr ((neg_le_abs _).trans v)]

theorem sign_exp (f : Fin n → ℝ) :
    ∑ s : Fin n → Bool, exp (∑ i, rademacher (s i) * f i) ≤
      (Fintype.card (Fin n → Bool):ℝ)*exp (∑ i, (f i)^2) := by
  let g (i : Fin n) (s : Bool) := exp (rademacher s*f i)
  have h : ∏ i, ∑ b, g i b ≤ ∏ i, (2*exp ((f i)^2)) :=
    prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => (exp_pos _).le)) (fun i _ => sign_pair _)
  rw [Fintype.prod_sum,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
  simp only [g,← Real.exp_sum] at h
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat] using h

end Front
end BGT.Gap.Power.Rotations
