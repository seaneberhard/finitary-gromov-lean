/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFourthStep

/-! A pointwise rank inequality implies a bound on aggregate mass. Eliminate one sign at a time. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)} {x : I → F}

theorem zero_vec : vec (0 : E →L[ℝ] E) = 0 := by
  simp [vec]

theorem fourth_sum_shift (line : ∀ y ∈ D, a*‖vec (f y)‖^2 ≤ b*‖y‖^2+μ+‖vec (lg (f y))‖^2)
    (mem : ∀ i ∈ s, x i ∈ D) (u : F) (h : u ∈ D) :
    a*(‖vec (f u)‖^2+∑ i ∈ s, ‖vec (f (x i))‖^2) ≤
      b*(‖u‖^2+∑ i ∈ s, ‖x i‖^2)+μ +
        potential (∑ i ∈ s, lg (f (x i))) (∑ i ∈ s, rg (f (x i))) (f u) := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    simpa only [sum_empty,add_zero,potential,zero_vec,norm_zero,inner_zero_left,
      zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using line u h
  | @insert i s hi ih =>
    have sub : ∀ j ∈ s, x j ∈ D := fun j hj => mem j (mem_insert_of_mem hj)
    have e := mem i (mem_insert_self _ _)
    have l := ih sub _ (D.add_mem h e)
    have r := ih sub _ (D.sub_mem h e)
    rw [map_add,vec_add] at l
    rw [map_sub,vec_sub] at r
    simp only [sum_insert hi]
    linarith only [l,r,potential_step (∑ j ∈ s, lg (f (x j))) (∑ j ∈ s, rg (f (x j)))
      (f (x i)) (f u),congrArg (a*·) (sign_square (vec (f u)) (vec (f (x i)))),
      congrArg (b*·) (sign_square u (x i))]

theorem fourth_sum (line : ∀ y ∈ D, a*‖vec (f y)‖^2 ≤ b*‖y‖^2+μ+‖vec (lg (f y))‖^2)
    (mem : ∀ i ∈ s, x i ∈ D) :
    a*(∑ i ∈ s, ‖vec (f (x i))‖^2) ≤
      b*(∑ i ∈ s, ‖x i‖^2)+μ +
      (‖vec (∑ i ∈ s, lg (f (x i)))‖^2 + 2*‖vec (∑ i ∈ s, rg (f (x i)))‖^2) := by
  simpa only [map_zero,zero_vec,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,
    potential,lg,rg,mul_zero,zero_mul,inner_zero_right,add_zero]
    using fourth_sum_shift line mem 0 D.zero_mem


end Front
end BGT.Gap.Power.Rotations
