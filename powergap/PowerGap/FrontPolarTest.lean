/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOffBound

/-! Comparing the diagonal tests of two mutually perpendicular field lines. -/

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


theorem polar_test (s : ScalarList J K) (f : forbidden J K Q = Q)
    (p : 0 ≤ a) (c : GoodColumns J K Q A₀ a)
    (l : LineScalar J K M) (r : ‖M‖ ≤ 1) (h : x ∈ Qᗮ) (g : y ∈ Qᗮ)
    (n : ‖x‖ = 1) (m : ‖y‖ = 1) (w : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    |⟪A₀ x,M x⟫-⟪A₀ y,M y⟫| ≤ 4*a := by
  have u := field_orthogonal s (field_swap_perp s (n.trans m.symm) w)
  have b (z : E) (v : z ∈ Qᗮ) : fieldLine J K z ≤ Qᗮ :=
    field_free s (by rwa [f])
  have t : ‖x+y‖ ≤ 2 := (norm_add_le x y).trans (by rw [n,m];norm_num)
  have d : ‖x-y‖ ≤ 2 := (norm_sub_le x y).trans (by rw [n,m];norm_num)
  have e (z : E) (w : ‖z‖ ≤ 2) : ‖M z‖ ≤ 2 :=
    (M.le_opNorm z).trans ((mul_le_of_le_one_left (norm_nonneg z) r).trans w)
  have i := off_bound p c (b _ (Qᗮ.sub_mem h g)) (u (l.line _)) d (e _ t)
  have j := off_bound p c (b _ (Qᗮ.add_mem h g)) (perp_symmetry u (l.line _)) t (e _ d)
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    abs_le] at i j
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

end Front
end BGT.Gap.Power.Rotations
