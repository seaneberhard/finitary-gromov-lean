/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontAdjointTest

/-! The two inputs to the fourth-moment comparison can be different. Adapted from PowerGap.ChangingBrackets. -/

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


variable {R₀ S₀ : Rot E}

theorem shift_pair (l : MomentLaw μ t Q J K) (u : Admissible Q J K R₀)
    (v : Admissible Q J K S₀) (o : 4 ≤ momentOrder t (finrank ℝ E))
    (a : ‖M‖ ≤ 1) (b : ‖N‖ ≤ 1) (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) :
    twoDraw μ (fun R S => (bracketEntry (back R₀ M) (back S₀ N) x y R S)^2) ≤
      twoDraw μ (fun R S => (bracketEntry M N x y R S)^2) + 8*(dR E)^6*(tower t 758469)⁻¹ := by
  let f (R S : Rot E) := (bracketEntry M N x y R S)^2
  have i := shift_second l v o (fun R S => f (R₀*R) S)
    (fun R => test_bracket_second a b p q (R₀*R))
  have j := shift_second l u o (fun S R => f R S) (test_bracket_first a b p q)
  have k : twoDraw μ (fun R S => f (R₀*R) (S₀*S)) ≤
      twoDraw μ f + 8*(dR E)^6*(tower t 758469)⁻¹ := by
    refine i.trans ?_
    rw [draws_comm, draws_comm μ f]
    linarith only [j]
  simpa only [f,bracketEntry,back_chain] using k

theorem back_op (R X : Rot E) : back R (op X) = op (R⁻¹*X*R) := by
  rw [back,reverse_adj,map_mul,map_mul]

theorem adjoint_estimate
    (m : ∀ r ∈ law.atoms, ∀ s ∈ law.atoms,
      commError (op (r.2⁻¹*X*r.2)) (s.2⁻¹*X*s.2) ≤ a)
    (p : LinePair J K Q x y) :
    twoDraw law (fun R S => bracketEntry (op X) (adjoint (op X)) x y R S ^ 2) ≤ a^2 := by
  refine (two_draw_le law (g := fun _ _ => a^2) ?_).trans_eq ?_
  · intro r hr s hs
    have b := m r hr s hs
    rw [error_reversed,← commError_adjoint,commError,norm_sub_rev] at b
    rw [bracketEntry,← adj_back,back_op,back_op]
    apply (sq_abs _).symm.le.trans
    refine pow_le_pow_left₀ (abs_nonneg _) ((inner_estimate _ p.right.le).trans ?_) 2
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [p.left,mul_one]
    exact b
  simp only [twoDraw,Law.mean_const]

end Front
end BGT.Gap.Power.Rotations
