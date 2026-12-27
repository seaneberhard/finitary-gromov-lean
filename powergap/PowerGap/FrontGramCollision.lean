/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalInitial

/-! A finite-dimensional correlation bound by diagonal dominance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


theorem gram_collision (v : Fin n → E) (h : finrank ℝ E < n)
    (p : 0 ≤ a) (r : ∀ i, ‖v i‖^2 = b)
    (q : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ a) : b ≤ (n:ℝ)*a := by
  have z : ¬LinearIndependent ℝ v := by
    intro c
    exact h.not_ge ((Fintype.card_fin _).symm.le.trans c.fintype_card_le_finrank)
  rw [Fintype.linearIndependent_iff] at z
  push Not at z
  obtain ⟨g,d,i,e⟩ := z
  obtain ⟨j,_,m⟩ := exists_max_image univ (fun k => |g k|) ⟨i,mem_univ _⟩
  have vj := (abs_pos.mpr e).trans_le (m i (mem_univ _))
  have s : ∑ k, g k*⟪v k,v j⟫ = 0 := by
    simp only [← real_inner_smul_left,← sum_inner,d,inner_zero_left]
  have l : |∑ k ∈ univ.erase j, g k*⟪v k,v j⟫| ≤
      ∑ _k : Fin n, |g j| * a := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (sum_le_sum_of_subset_of_nonneg (erase_subset j univ) fun _ _ _ => by positivity))
    apply sum_le_sum
    intro k hk
    rw [abs_mul]
    exact mul_le_mul (m k (mem_univ _)) (q k j (mem_erase.mp hk).1) (abs_nonneg _) vj.le
  rw [sum_erase_eq_sub (mem_univ _),s,zero_sub,abs_neg,abs_mul,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg ‖v j‖),r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm] at l
  exact le_of_mul_le_mul_left l vj

end Front
end BGT.Gap.Power.Rotations
