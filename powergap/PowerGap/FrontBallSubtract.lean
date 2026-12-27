/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBallColumns

/-! Two off-line bounds control the difference of conjugate operators. -/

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


theorem subtract_columns (w : GoodColumns J K Q M a) (v : GoodColumns J K Q N a) :
    GoodColumns J K Q (M-N) (2*a) := by
  intro x f n
  rw [offLine,sub_apply,map_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (w x f n) (v x f n))

theorem turn_control (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (q : 0 ≤ b)
    (u : GoodColumns J K Q (op X) a ∧ GoodColumns J K Q (adjoint (op X)) a)
    (w : GoodColumns J K Q (op (Z⁻¹*X*Z)) a ∧ GoodColumns J K Q (adjoint (op (Z⁻¹*X*Z))) a)
    (v : ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖) (j : J*op Z = op Z*J) (k : K*op Z = op Z*K) :
    commError (op X) Z ≤ dR E*(dR E*(8*(2*a)+2*b)+2*a) := by
  rw [← turn_norm,turnComm,relative_norm]
  exact total_test s f dim (by positivity) (by positivity) (subtract_columns w.1 u.1)
    (by rw [map_sub];exact subtract_columns w.2 u.2)
    (quiet_corner X v q) (twist_cancel X j k)

end Front
end BGT.Gap.Power.Rotations
