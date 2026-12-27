/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPolarTest

/-! A common orthogonal test line compares arbitrary good diagonal coefficients. -/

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


theorem line_compare (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q A₀ a)
    (l : LineScalar J K M) (r : ‖M‖ ≤ 1) (h : x ∈ Qᗮ) (g : y ∈ Qᗮ)
    (n : ‖x‖ = 1) (m : ‖y‖ = 1) :
    |⟪A₀ x,M x⟫-⟪A₀ y,M y⟫| ≤ 8*a := by
  let P := fieldLine J K x ⊔ fieldLine J K y
  have r₀ : finrank ℝ P ≤ 4+4 :=
    (add_rank_bound _ _).trans (Nat.add_le_add (line_rank_le _ _ _) (line_rank_le _ _ _))
  have r₁ := add_rank_bound Q P
  obtain ⟨u,d,e⟩ := perp_unit (P:=Q ⊔ P) (by omega)
  have k : u ∈ Qᗮ := orthogonal_le (show Q ≤ Q ⊔ P from le_sup_left) d
  have z : u ∈ Pᗮ := orthogonal_le (show P ≤ Q ⊔ P from le_sup_right) d
  have i := polar_test s f p c l r k h e n
    (field_orthogonal s (orthogonal_le (show fieldLine J K x ≤ P from le_sup_left) z))
  have j := polar_test s f p c l r k g e m
    (field_orthogonal s (orthogonal_le (show fieldLine J K y ≤ P from le_sup_right) z))
  rw [abs_le] at i j ⊢
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

end Front
end BGT.Gap.Power.Rotations
