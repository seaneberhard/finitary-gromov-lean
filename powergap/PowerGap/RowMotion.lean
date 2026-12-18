/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaddedMotion

/-! A padded list with bounded average energy gives a uniform motion estimate from a fixed precision on the probes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

variable [FiniteDimensional ℝ E]
  {u : I → Table M D} {v : (I → D) → E}

theorem raw_action {A : Type} [Fintype A] (V : Rot E) (Y : A → E) :
    ‖op V * mat (raw Y)-mat (raw Y)‖ ≤ ∑ y, ‖V (Y y)-Y y‖ * ‖Y y‖ := by
  let L : E ⊗[ℝ] E := ∑ y, (V (Y y)-Y y) ⊗ₜ[ℝ] Y y
  have e : op V * mat (raw Y) - mat (raw Y) = mat L := by
    simp only [raw,L,map_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    ext z
    change V (mat (Y x ⊗ₜ[ℝ] Y x) z) - mat (Y x ⊗ₜ[ℝ] Y x) z =
      mat ((V (Y x)-Y x) ⊗ₜ[ℝ] Y x) z
    simp only [mat_pure,InnerProductSpace.rankOne_apply,map_smul,smul_sub]
  rw [e]
  refine (mat_op _).trans ((norm_sum_le _ _).trans ?_)
  simp only [norm_tmul,le_refl]

theorem sampled_action [Nonempty M] (v : (I → D) → E) (u : I → Table M D) (V : Rot E) :
    let Y := rowEval v (basicRow u)
    Fintype.card (I → M)*‖op V * mat (sampled u v)-mat (sampled u v)‖ ≤
      ∑ y, ‖V (Y y)-Y y‖ * ‖Y y‖ := by
  have a := raw_action V (rowEval v (basicRow u))
  rw [basic_covariance,map_smul,mul_smul_comm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)] at a
  exact a

omit [FiniteDimensional ℝ E] in
theorem weighted_change {A : Type} [Fintype A] (V : Rot E) (Y Z : A → E)
    {κ c : ℝ} (p : 0 ≤ κ) (a : ∀ y, ‖V (Y y)-Z y‖ ≤ κ)
    (m : ∑ y, ‖Z y-Y y‖ * ‖Y y‖ ≤ c*Fintype.card A)
    (e : ∑ y, ‖Y y‖^2 ≤ 4*Fintype.card A) :
    ∑ y, ‖V (Y y)-Y y‖ * ‖Y y‖ ≤ (5*κ+c)*Fintype.card A := by
  have h (y : A) (_ : y ∈ univ) :
      ‖V (Y y)-Y y‖ * ‖Y y‖ ≤ κ*(1+‖Y y‖^2)+‖Z y-Y y‖ * ‖Y y‖ := by
    refine (mul_le_mul_of_nonneg_right ((norm_sub_le_norm_sub_add_norm_sub _ (Z y) _).trans
      (add_le_add (a y) le_rfl)) (norm_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (1-‖Y y‖),sq_nonneg ‖Y y‖]) p) le_rfl
  have b := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at b
  linarith only [b,m,mul_le_mul_of_nonneg_left e p]

variable [Nonempty M] [Nonempty D] [DecidableEq D] [DecidableEq M]

theorem padded_motion (b : OrthonormalBasis D ℝ E) (dp : 0 ≤ δ)
    (test : TracksTest b v V δ) {κ : ℝ}
    (fix : ∀ i m, ‖V (probe b (u i) m)-probe b (u i) m‖ ≤ κ)
    (d : Fintype.card D*(Fintype.card D * κ) ≤ ε)
    (m : Fintype.card M*(Fintype.card D * κ) ≤ ε) (p : 0 ≤ ε)
    (fit : Fintype.card I * ε ≤ 1/2)
    (e : padEnergy u v ≤ 4*Fintype.card (I → M)) :
    ‖op V * mat (sampled u v)-mat (sampled u v)‖ ≤
      5*(δ*(Fintype.card D:ℝ)^Fintype.card I)+16*Fintype.card I*ε := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (I → M):ℝ) by positivity)
  rw [mul_comm (Fintype.card (I → M):ℝ) (_+_)]
  refine (sampled_action v u V).trans
    (weighted_change _ _ _ (by positivity) ?_ (signed_change b fix d m p fit e)
      ((basic_energy u v).trans e))
  intro y
  rw [basicRow_test v b]
  exact test _ (fun i => row_norm _ _ _)

end Sketch
end BGT.Gap.Power.Rotations
