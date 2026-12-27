/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalAverage

/-! Translate the fourth-order bracket on the two independent draws. -/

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

omit [DecidableEq (Rot E)]
variable {μ : Law E} {R₀ S₀ : Rot E}


theorem TravelLaw.pair (l : TravelLaw μ D Q J K k δ) (u : Admissible Q J K R₀)
    (v : Admissible Q J K S₀) (o : 4 ≤ k)
    (a : ‖M‖ ≤ 1) (b : ‖N‖ ≤ 1) (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) :
    twoDraw μ (fun R S => (bracketEntry (back R₀ M) (back S₀ N) x y R S)^2) ≤
      twoDraw μ (fun R S => (bracketEntry M N x y R S)^2) + 8*(dR E)^6*δ := by
  let f (R S : Rot E) := (bracketEntry M N x y R S)^2
  have i := (abs_le.mp (shift_first (l.left S₀ v) l.pos o (fun S R => f (R₀*R) S)
    (fun R => test_bracket_second a b p q (R₀*R)))).1
  have j := (abs_le.mp (shift_first (l.left R₀ u) l.pos o f
    (test_bracket_first a b p q))).1
  have r : twoDraw μ (fun R S => f (R₀*R) (S₀*S)) ≤ twoDraw μ f + 8*(dR E)^6*δ := by
    rw [draws_comm μ (fun S R => f (R₀*R) S),
      draws_comm μ (fun S R => f (R₀*R) (S₀*S))] at i
    linarith only [i,j]
  simpa only [f,bracketEntry,back_chain] using r

theorem TravelLaw.fourth (l : TravelLaw μ D Q J K k δ) (s : ScalarList J K)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) (o : 4 ≤ k)
    (f : fieldLine J K x ≤ Qᗮ) (n : ‖x‖ = 1)
    (m : ∀ v w, LinePair J K Q v w →
      twoDraw μ (fun R S => bracketEntry (op X) (adjoint (op X)) v w R S ^ 2) ≤ 5*ε)
    (e : 8*(dR E)^6*δ ≤ ε) (p : 0 ≤ ε) :
    ‖offLine J K (op X) x‖^4 ≤ (dR E)*(((dR E)^2+1)^4*(6*ε)) := by
  let v := offLine J K (op X) x
  refine (drawn_gram μ v).trans (mul_le_mul_of_nonneg_left ?_ (dR_nonneg E))
  apply bracket_budget _ _ (by positivity)
  intro r _ w _
  obtain ⟨x₀,y₀,R,S,i,j,k,h⟩ := adjoint_witness s f n (op X) r.2 w.2 d
  refine ⟨_,_,_,_,h,(l.pair j k o (norm_op X)
    ((adjoint.norm_map _).le.trans (norm_op X)) i.left.le i.right.le).trans ?_⟩
  linarith only [m _ _ i,e]

end Front
end BGT.Gap.Power.Rotations
