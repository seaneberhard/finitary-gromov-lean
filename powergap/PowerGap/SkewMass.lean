/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewExpect

/-! Sum the absolute trace insertions over all basis pairs before taking the worst case. -/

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

theorem entry_row (p : 0 < c) (fit : c^2 ≤ dR E) (x : E) (u : ‖x‖ ≤ 1) :
    ∑ i, |⟪b i,x⟫| ≤ dR E/c := by
  have d := dR_pos (E := E)
  have a := sum_mul_sq_le_sq_mul_sq (univ : Finset I)
    (fun i => |⟪b i,x⟫|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,b.sum_sq_inner_right,one_pow,sum_const,
    card_univ,← finrank_eq_card_basis b.toBasis,nsmul_eq_mul] at a
  apply le_of_sq_le_sq _ (by positivity)
  refine a.trans ?_
  rw [div_pow,le_div_iff₀ (pow_pos p 2)]
  change ‖x‖^2*dR E*c^2 ≤ _
  have q : ‖x‖^2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq (one_pow _)
  exact (mul_le_mul (mul_le_of_le_one_left d.le q) fit (sq_nonneg _) d.le).trans_eq (sq _).symm

theorem rank_mass (p : 0 < c) (fit : c^2 ≤ dR E) (y : ‖Y‖ ≤ 1) :
    ∑ i, ∑ j, |tau (Y * rankOne ℝ (b i) (b j))| ≤ dR E/c := by
  have d := dR_pos (E := E)
  simp only [mul_rank,tau_eq,realTr_rank,abs_mul,abs_of_pos (inv_pos.mpr d),← mul_sum]
  have row (i : I) (_ : i ∈ univ) := entry_row b p fit (Y (b i)) ((Y.le_opNorm (b i)).trans
    (by rw [b.orthonormal.1,mul_one]; exact y))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum row) (inv_nonneg.mpr d.le)).trans_eq ?_
  rw [sum_const,card_univ,← finrank_eq_card_basis b.toBasis,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ d.ne' _

theorem skew_mass (p : 0 < c) (fit : c^2 ≤ dR E) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    ∑ i, ∑ j, |tau (X*crossGen (b i) (b j)*Y)| ≤ dR E/c := by
  have a := rank_mass b p fit (mul_small y x)
  have u := a
  rw [sum_comm] at u
  have h (i j : I) : 2*|tau (X*crossGen (b i) (b j)*Y)| ≤
      |tau (Y*X*rankOne ℝ (b i) (b j))| + |tau (Y*X*rankOne ℝ (b j) (b i))| := by
    rw [tau_comm,← mul_assoc,crossGen,mul_smul_comm,mul_sub,map_smul,map_sub,
      smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),← mul_assoc]
    rw [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    exact abs_sub _ _
  have l := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [← mul_sum,sum_add_distrib] at l
  linarith only [l,a,u]

end Sketch
end BGT.Gap.Power.Rotations
