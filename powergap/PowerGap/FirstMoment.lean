/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LoopFirst

/-! The law almost sends any symmetric contraction to its normalized trace when tested against another contraction. -/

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

theorem scalar_skew (s : J = 0 ∨ Imaginary J) : adjoint J = -J := by
  rcases s with rfl|s
  · simp
  exact s.skew

theorem unit_skew (s : ScalarList J K) (i : Fin 4) (hi : i ≠ 0) :
    adjoint (units4 J K i) = -units4 J K i := by
  obtain ⟨j,k,a⟩ := scalar_cases s
  fin_cases i
  · exact (hi rfl).elim
  · exact scalar_skew j
  · exact scalar_skew k
  change adjoint (J*K) = -(J*K)
  rw [transpose_mul,scalar_skew j,scalar_skew k,neg_mul_neg,a]

theorem tau_skew_symm (a : adjoint S = -S) (p : adjoint Y = Y) :
    tau (adjoint S*Y) = 0 := by
  have e := tau_adj (adjoint S*Y)
  rw [transpose_mul,adjoint_adjoint,p,tau_comm,a,neg_mul,map_neg] at e
  rw [a,neg_mul,map_neg]
  linarith

theorem tau_skew (a : adjoint S = -S) : tau (adjoint S) = 0 := by
  simpa only [mul_one] using tau_skew_symm a (adj_id (E := E))

theorem spun_symm (h : adjoint Z = Z) (U : Rot E) : adjoint (spun Z U) = spun Z U := by
  rw [spun,transpose_mul,transpose_mul,adjoint_adjoint,h,mul_assoc]

theorem spun_tau (Z : E →L[ℝ] E) (U : Rot E) : tau (spun Z U) = tau Z := by
  rw [spun,tau_comm,← mul_assoc,counit,← map_mul]
  change tau (op (U⁻¹*U)*Z) = _
  rw [inv_mul_cancel,map_one,one_mul]

variable [Nontrivial E]

theorem loop_zero (s : ScalarList J K) (p : adjoint Y = Y) (B X : E →L[ℝ] E) :
    loopSum (units4 J K) B X Y 0 = tau (B*Y) - tau Y * tau B := by
  rw [loopSum,sum_range_one,sum_eq_single (0:Fin 4)]
  · change loopTerm 1 B X Y 0 0 = _
    simp [loopTerm,adj_id,alt_zero,tau_one]
  · intro i _ hi
    simp only [loopTerm,tsub_zero,pow_zero,alt_zero,mul_one,
      tau_skew (unit_skew s i hi),tau_skew_symm (unit_skew s i hi) p,
      zero_mul,sub_self]
  simp

theorem symmetric_average (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (z : ‖Z‖ ≤ 1)
    (p : adjoint Z = Z) (b : ‖B‖ ≤ 1) :
    |law.mean (fun U => tau (B*spun Z U)) - tau B * tau Z| ≤ 64*(dR Q+1)*(dR E)⁻¹ := by
  have h : 5*0+4 ≤ momentOrder t (finrank ℝ E) :=
    (by decide : 5*0+4 ≤ 6000001).trans (big.trans ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
  have v := trace_residual_mean big dim a s b z b h
  simp_rw [loop_zero s (spun_symm p _),spun_tau] at v
  rw [expect_sub,Law.mean_const,mul_comm (tau Z)] at v
  simpa only [Nat.cast_zero,zero_add,mul_one] using v

end Sketch
end BGT.Gap.Power.Rotations
