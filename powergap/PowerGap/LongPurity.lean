/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LongPeel

/-! Uniform estimates for the first 335 non-distinguished slots of a reduced state. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

theorem long_arithmetic {x y z u r h d : ℝ}
    (mass : x^2 ≤ 2*y^2+u^2) (yp : 0 ≤ y) (peel : y ≤ 2/3*x+z)
    (ip : 0 ≤ z) (hp : √d*z ≤ 6000) (dp : 0 ≤ d)
    (ur : u = r*h) (up : 0 ≤ h) (flat : d*h ≤ 10) :
    d^2*x^2 ≤ (30*10^9)*d + 1800*r^2 := by
  have k : x^2 ≤ 612*z^2+18*u^2 := by
    nlinarith only [mass,pow_le_pow_left₀ yp peel 2,sq_nonneg (x-24*z)]
  have s := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow,Real.sq_sqrt dp] at s
  have m := pow_le_pow_left₀ (by positivity) flat 2
  rw [ur,mul_pow] at k
  rw [mul_pow] at m
  nlinarith only [dp,mul_le_mul_of_nonneg_left k (sq_nonneg d),mul_le_mul_of_nonneg_left s dp,
    mul_le_mul_of_nonneg_left m (sq_nonneg r)]

variable {t i h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

set_option exponentiation.threshold 25000000

theorem long_purity (a : Ready big i h l U J K) (ord : s.card ≤ 335)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y))
    (c : OrthonormalBasis (Twin s → D) ℝ F) {ε : ℝ} (p : 0 ≤ ε)
    (move : InPlace b c l U (pack c (twinRows b s v)) ε)
    (cost : (finrank ℝ E:ℝ) * (tower t 5 * ε) ≤ blockTrack t i h*tower t 1164960) :
    (finrank ℝ E:ℝ)^2 * purity (splitSet s D) v ≤
      (30*10^9)*(finrank ℝ E:ℝ) + 1800*(power t (splitSize t (finrank ℝ E)))^2 := by
  let T := pack c (twinRows b s v)
  have n : Fintype.card (Twin s) ≤ 671 := by rw [twin_card,Fintype.card_coe]; omega
  have ms : 2*(Fintype.card (Twin s × UnitIndex J K):ℝ) ≤ 6000 := by
    simp only [Fintype.card_prod,UnitIndex,Fintype.card_fin]
    have m := Nat.mul_le_mul n (pair_dim J K)
    exact_mod_cast (show 2*(Fintype.card (Twin s) * finrank ℝ (pairSpace J K)) ≤ 6000 by omega)
  have d : (6000001:ℝ) ≤ (finrank ℝ E:ℝ) := by
    exact_mod_cast (show 6000001 ≤ finrank ℝ E from
      big.trans ((Nat.le_self_pow (by decide) _).trans a.rank))
  have pos : 0 < finrank ℝ E := by exact_mod_cast (show (0:ℝ) < (finrank ℝ E:ℝ) by linarith)
  have sm : (6000:ℝ) ≤ √(finrank ℝ E:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    refine (by norm_num : (6000:ℝ)^2 ≤ 6000001^2).trans ?_
    exact_mod_cast (Nat.pow_le_pow_left big 2).trans
      ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2 ≤ 1899996)).trans a.rank)
  rw [← twin_norm b s v c]
  by_cases small : (finrank ℝ E:ℝ) * ‖T‖ ≤ 1
  · have q := pow_le_pow_left₀ (by positivity) small 2
    rw [mul_pow] at q
    exact q.trans (by linarith only [d,sq_nonneg (power t (splitSize t (finrank ℝ E)))])
  have dp : (0:ℝ) < finrank ℝ E := by positivity
  have tn : 0 < ‖T‖ := by
    by_contra! q
    exact small ((mul_nonpos_of_nonneg_of_nonpos dp.le q).trans zero_le_one)
  have tp := tower_pos t 5
  have g : tower t 5 * ε ≤ ‖T‖*(blockTrack t i h*tower t 1164960) := by
    apply le_of_mul_le_mul_left _ dp
    rw [← mul_assoc _ ‖T‖]
    exact cost.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ (finrank ℝ E:ℝ) *
      (tower t 5 * ε)).trans cost) (le_of_not_ge small))
  obtain ⟨P,k,y⟩ := long_scale b c a n tn move p g
  have q := long_arithmetic (twin_mass b s v c P) (norm_nonneg _) y (norm_nonneg _)
    ((twin_inserts b s v c a.units harm norm pos (ms.trans sm)).trans ms) dp.le
    (r := finrank ℝ P) rfl (norm_nonneg _) flat
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr k) 2) (by norm_num)))

end Sketch
end BGT.Gap.Power.Rotations
