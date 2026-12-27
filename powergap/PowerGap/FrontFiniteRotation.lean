/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldTransit

/-! Finite rotation averages comparable after translating any unit coordinate test. -/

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


omit [FiniteDimensional ℝ E] in
theorem rot_entry_shift (U X Y : Rot E) (c : ‖op (X*U)-op Y‖ ≤ ρ)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ⟪x,U y⟫ ≤ ρ + ⟪X x,Y y⟫ := by
  rw [← X.inner_map_map x (U y),← sub_le_iff_le_add,← inner_sub_right]
  change ⟪X x,(op (X*U)-op Y) y⟫ ≤ ρ
  refine (real_inner_le_norm _ _).trans ?_
  rw [X.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans
    (((op (X*U)-op Y).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) v).trans c))

theorem finite_rotations (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (a : ℝ) (p : 0 < ρ) :
    ∃ T : Finset (Rot E), T.Nonempty ∧ (∀ U ∈ T, Admissible Q J K U) ∧
      ∀ X, Admissible Q J K X → ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (∑ U ∈ T, exp (|a| * ⟪x,U y⟫)) ≤ exp (|a| * ρ) * ∑ U ∈ T, exp (|a| * ⟪X x,U y⟫) := by
  have one : Admissible Q J K 1 :=
    ⟨by rw [map_one,mul_one,one_mul],by rw [map_one,mul_one,one_mul],fun _ _ => rfl⟩
  obtain ⟨T,t,g⟩ := maximum_net (Admissible Q J K) op ⟨1,one⟩ (fun U _ => norm_op U) p
  refine ⟨T,t,g.good,?_⟩
  intro X h x y u v
  rw [Finset.mul_sum]
  refine g.shift p.le (X*·) (mul_right_injective _) (fun _ i => h.product i)
    (fun i j => by rw [map_mul,map_mul,← mul_sub,op_left]) (fun _ => by positivity)
      (fun _ => by positivity) ?_
  intro U V c
  rw [← exp_add,← mul_add,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (rot_entry_shift U X V c u v) (abs_nonneg _)

end Front
end BGT.Gap.Power.Rotations
