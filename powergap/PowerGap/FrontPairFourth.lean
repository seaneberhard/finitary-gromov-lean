/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontAdjointShift

/-! Exponential column control from almost commuting conjugates, with no cubic remainder. -/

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


theorem pair_fourth (z : PulseData law u Q J K b) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1)
    (m : ∀ r ∈ law.atoms, ∀ s ∈ law.atoms,
      commError (op (r.2⁻¹*X*r.2)) (s.2⁻¹*X*s.2) ≤ a)
    (e : 8*(dR E)^6*(tower u 758469)⁻¹ ≤ a^2) :
    ‖offLine J K (op X) x‖^4 ≤ b^2*a^2 := by
  let v := offLine J K (op X) x
  let F (R S : Rot E) := ⟪R.symm v,S.symm v⟫^2
  have p : twoDraw law F ≤ ((finrank ℝ E:ℝ)^2+1)^4*(2*a^2) := by
    apply bracket_budget _ _ (by positivity)
    intro r hr w hw
    obtain ⟨x₀,y₀,R,S,i,j,k,h⟩ := adjoint_witness z.scalar f n (op X) r.2 w.2 z.dim
    refine ⟨_,_,_,_,h,(shift_pair z.moment j k z.order (norm_op X)
      ((adjoint.norm_map _).le.trans (norm_op X)) i.left.le i.right.le).trans ?_⟩
    linarith only [adjoint_estimate m i,e]
  refine (drawn_gram law v).trans ((mul_le_mul_of_nonneg_left p (by positivity)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg a)
  refine le_trans ?_ z.large.le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [show 0 ≤ ((finrank ℝ E:ℝ)^2+1)^4 by positivity]

end Front
end BGT.Gap.Power.Rotations
