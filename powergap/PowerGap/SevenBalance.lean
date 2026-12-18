/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SevenColors
public import PowerGap.PositiveSum

/-! Seven random classes have small total variance when the singleton sum is large. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

def sector (f : I → Fin 7) (a : Fin 7) := univ.filter fun i => f i = a

variable [DecidableEq I]
omit [FiniteDimensional ℝ E] in
theorem sector_mean (a : Fin 7) (z : I → E) :
    (univ.expect fun f : I → Fin 7 =>
      ‖(∑ i ∈ sector f a, z i)-(1/7:ℝ) • (∑ i, z i)‖^2) =
      (6/49:ℝ) * ∑ i, ‖z i‖^2 := by
  have eq (f : I → Fin 7) :
      (∑ i ∈ sector f a, z i)-(1/7:ℝ) • (∑ i, z i) =
        ∑ i, ((if f i = a then (1:ℝ) else 0)-1/7) • z i := by
    simp only [sector,sum_filter,sub_smul,sum_sub_distrib,← smul_sum,
      ite_smul,one_smul,zero_smul]
  simp only [eq,← real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,← mul_assoc,expect_sum_comm,← expect_mul,seven_cross,
    ite_mul,zero_mul]
  simp [mul_sum]

omit [FiniteDimensional ℝ E] in
theorem sector_balance (p : PosFamily A θ) (n : ‖x‖ = 1) (cp : 0 ≤ c)
    (e : (∑ i, A i) x = c • x) (large : 10^20*θ ≤ c) :
    ∃ f : I → Fin 7, ∀ a : Fin 7,
      ‖(∑ i ∈ sector f a, A i) x-((1/7:ℝ)*c) • x‖ ≤ c/10^9 := by
  let err (a : Fin 7) (f : I → Fin 7) :=
    ‖(∑ i ∈ sector f a, A i) x-((1/7:ℝ)*c) • x‖^2
  have each (a : Fin 7) : univ.expect (err a) ≤ θ*c := by
    have m := sector_mean a (fun i => A i x)
    simp only [← sum_apply,e,smul_smul] at m
    refine m.le.trans (le_trans ?_ (p.energy n e))
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  obtain ⟨f,a⟩ := mean_witness (fun f => ∑ i, err i f)
  rw [expect_sum_comm] at a
  have z := a.trans (sum_le_sum (s := univ) fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  refine ⟨f,fun i => le_of_sq_le_sq ?_ (by positivity)⟩
  refine (single_le_sum (f := fun b => err b f) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (z.trans ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right large cp,sq_nonneg c]

end Sketch
end BGT.Gap.Power.Rotations
