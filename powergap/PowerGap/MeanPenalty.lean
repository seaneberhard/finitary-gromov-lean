/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OutputIntegral

/-! The quadratic penalty solves a single fixed point equation averaged over all inputs. Monotonicity gives a linear perturbation bound at this solution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

variable [Nonempty I]

def mixture (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) :=
  vAvg (fun i => interim ν L (e i) M)

omit [BorelSpace F] in
theorem mixture_le (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) : ‖mixture e ν L M‖ ≤ 1 :=
  vAvg_le fun i => interim_le ν L (e.orthonormal.norm_eq_one i).le M

theorem mixture_id (ν : Law F) (lp : 0 < L) (M : F ⊗[ℝ] F) :
    ⟪mixture e ν L M,vec (1 : F →L[ℝ] F)⟫ = 1 := by
  rw [mixture,vAvg_inner]
  refine (expect_congr rfl (g := fun _ => (1:ℝ)) ?_).trans (Fintype.expect_const _)
  exact fun i _ => interim_id ν lp (e.orthonormal.norm_eq_one i) M

theorem mixture_move (ν : Law F) (lp : 0 < L) (M N : F ⊗[ℝ] F) :
    ‖mixture e ν L M-mixture e ν L N‖ ≤ 4*L*‖M-N‖ := by
  rw [mixture,mixture,vAvg_sub]
  exact vAvg_le fun i => interim_move ν lp (e.orthonormal.norm_eq_one i).le M N

theorem mixture_mono (ν : Law F) (lp : 0 < L) (M N : F ⊗[ℝ] F) :
    ⟪mixture e ν L M-mixture e ν L N,M-N⟫ ≤ 0 := by
  rw [mixture,mixture,vAvg_sub,vAvg_inner]
  exact expect_le univ_nonempty fun i _ =>
    interim_mono ν lp (e.orthonormal.norm_eq_one i).le M N

def correction (ν : Law F) (L : ℝ) (M : F ⊗[ℝ] F) := L • mixture e ν L M

theorem correction_mono (ν : Law F) (lp : 0 < L) (M N : F ⊗[ℝ] F) :
    ⟪correction e ν L M-correction e ν L N,M-N⟫ ≤ 0 := by
  rw [correction,correction,← smul_sub,real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos lp.le (mixture_mono e ν lp M N)

theorem penalty_exists (ν : Law F) (lp : 0 < L) : ∃ M, correction e ν L M = M := by
  refine damped (K := L*(4*L)) ?_ (correction_mono e ν lp)
  intro M N
  rw [correction,correction,← smul_sub,norm_smul,Real.norm_of_nonneg lp.le,mul_assoc L]
  exact mul_le_mul_of_nonneg_left (mixture_move e ν lp M N) lp.le

omit [BorelSpace F] in
theorem penalty_norm (lp : 0 < L) (fix : correction e ν L M = M) : ‖M‖ ≤ L := by
  conv_lhs => rw [← fix,correction,norm_smul,Real.norm_of_nonneg lp.le]
  exact mul_le_of_le_one_right lp.le (mixture_le _ _ _ _)

theorem penalty_move (lp : 0 < L) (fix : correction e ν L M = M) (N : F ⊗[ℝ] F) :
    ‖M-N‖ ≤ ‖correction e ν L N-N‖ :=
  damped_residual (correction_mono e ν lp) fix

end Sketch
end BGT.Gap.Power.Rotations
