/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalProduct

/-! A uniform bound on the bracket second moments for a normalized-small normal word. -/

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


omit [DecidableEq (Rot E)] in
theorem adjoint_point (p : LinePair J K Q x y) (X R S : Rot E) :
    bracketEntry (op X) (adjoint (op X)) x y R S ^ 2 ≤
      commError (op (R⁻¹*X*R)) (S⁻¹*X*S)^2 := by
  rw [error_reversed,← commError_adjoint,commError,norm_sub_rev]
  rw [bracketEntry,← adj_back,back_op,back_op]
  apply (sq_abs _).symm.le.trans
  refine pow_le_pow_left₀ (abs_nonneg _) ((inner_estimate _ p.right.le).trans ?_) 2
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [p.left,mul_one]
  exact le_rfl

theorem FieldDesign.normal_average (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22712000 η) T n X)
    (le : n ≤ heightN t 22706000)
    (w : LawWords μ (relatives s B) (windowN t 22716000 η))
    (l : TravelLaw μ ((relatives s B)^windowN t 22712000 η) Q J K (t^10)
      (tower t 22713000)⁻¹)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20)
    (v : LinePair J K Q x y) :
    twoDraw μ (fun R S => bracketEntry (op X) (adjoint (op X)) x y R S ^ 2) ≤
      5*(tower t 22712000)⁻¹ := by
  have g := u.thin m.quiet (by positivity) h (normal_residual z.big z.large le)
  refine m.weighted z l g (fun _ _ => sq_nonneg _) ?_
    (test_bracket_first (norm_op X) ((adjoint.norm_map _).le.trans (norm_op X))
      v.left.le v.right.le) ?_
  · intro R S
    refine (adjoint_point v _ _ _).trans ?_
    rw [← turn_norm]
    exact (pow_le_pow_left₀ (norm_nonneg _) (offset_two _) 2).trans_eq (by norm_num)
  intro r hr i hi e
  have a := window_add z.big η (by decide : 2 ≤ 22716000)
    (by decide : 22712000 ≤ 22716000) (by decide : 22716000 < 22718000)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have j := relatives_inv s B
  refine (adjoint_point v _ _ _).trans (m.normal_good z
    (u.back o j (w r hr) a) (u.back o j (w i hi) a) le ?_ (cross_good X _ _ e))
  rw [offset_hs]
  linarith only [h,dR_nonneg E]

end Front
end BGT.Gap.Power.Rotations
