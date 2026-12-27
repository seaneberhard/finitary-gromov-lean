/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlEntry

/-! Second moment comparison implies commutation in operator norm. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]


theorem LeftMoments.degree_two (f : LeftMoments law Q J K k δ)
    (q : 2 ≤ k) (v : Admissible Q J K X) (u : ‖M‖ ≤ 1)
    (p : 0 ≤ δ) :
    commError (law.mean (carryOp M)) X ≤ dR E*δ := by
  let e := stdOrthonormalBasis ℝ E
  rw [commError_as_conjugate,← carryOp_mean]
  unfold dR
  refine opNorm_le_of_unit_norm (by positivity) fun x nx => norm_from_tests _ fun y ny => ?_
  rw [sub_apply,inner_sub_left,carry_average e M x y law (fun U => U),carry_average e M x y law (fun U => X*U),← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin (finrank ℝ E), δ := by
      apply sum_le_sum
      intro i _
      have h := (e.orthonormal.norm_eq_one i).le
      refine le_trans (le_abs_self _) (f X v (Ω:=Fin 2) (by simpa only [Fintype.card_fin] using q)
        ![e i,M (e i)] ![x,y] ?_ ?_)
      · intro j
        fin_cases j
        · exact h
        exact mesh_contract u h
      intro j
      fin_cases j
      · exact nx.le
      exact ny
    _ = _ := by simp

end Front
end BGT.Gap.Power.Rotations
