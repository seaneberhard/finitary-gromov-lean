/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLineSum

/-! Combining polarization with all scalar twists of the trace. -/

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


open Sketch.CutGram

def SmallCorner (Q : Submodule ℝ E) (A : E →L[ℝ] E) (b : ℝ) :=
  ∀ x ∈ Q, ∀ y ∈ Q, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |⟪A x,y⟫| ≤ b

def TwistZero (J K A : E →L[ℝ] E) :=
  ∀ M, LineScalar J K M → realTr (adjoint M*A) = 0

theorem line_trace (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (q : 0 ≤ b) (c : GoodColumns J K Q A₀ a)
    (co : SmallCorner Q A₀ b) (tr : TwistZero J K A₀)
    (l : LineScalar J K M) (r : ‖M‖ ≤ 1) (h : x ∈ Qᗮ) (n : ‖x‖ = 1) :
    |⟪A₀ x,M x⟫| ≤ dR E*(8*a+b) := by
  obtain ⟨e,g,w⟩ := align Q
  have y : 0 < g.card := by
    by_contra! z
    have k := w.count
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero z),compl_empty,card_univ,Fintype.card_fin] at k
    omega
  have t := tr M l
  rw [realTr_basis e] at t
  apply gate_total g y t
  intro i
  change |(if i ∈ g then ⟪A₀ x,M x⟫ else 0)-⟪(adjoint M) (A₀ (e i)),e i⟫| ≤ _
  rw [adjoint_inner_left]
  have k := e.orthonormal.norm_eq_one i
  split
  next u => exact (line_compare s f dim p c l r h (w.left i u) n k).trans (le_add_of_nonneg_right q)
  next u =>
    rw [zero_sub,abs_neg]
    have m := w.right i u
    exact (co _ m _ (in_field_space f m l) k.le ((M.le_opNorm _).trans
      (by rw [k,mul_one];exact r))).trans (le_add_of_nonneg_left (by positivity))

end Front
end BGT.Gap.Power.Rotations
