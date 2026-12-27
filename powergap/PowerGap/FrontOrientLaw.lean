/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnDrop

/-! Short averaging of conjugated projections with room for transporting the tests. -/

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


variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}


omit [FiniteDimensional ℝ E] in
theorem orient_length (big : 80000 ≤ a) (dp : 0 < δ) (size : (n:ℝ) ≤ a)
    (bound : (j:ℝ)*(δ*a^4) ≤ 2) :
    (↑(j*n:ℕ):ℝ)*δ ≤ a⁻¹ := by
  have one : 1 ≤ a := by linarith
  have p : 0 < a := by linarith
  rw [← one_div,le_div_iff₀ p,Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  calc
    _ = j*(δ*a^4)*n/a := by field_simp
    _ ≤ 2*n/a := by gcongr
    _ ≤ 1*a^2 := by
      rw [div_le_iff₀ p,one_mul]
      exact (mul_le_mul (by nlinarith : 2 ≤ a^2) size (by positivity)
        (by positivity)).trans_eq rfl

variable [DecidableEq (Rot E)]

theorem orient_law (D : Finset (Rot E)) (big : 80000 ≤ a) (dp : 0 < δ)
    (size : (↑(l*(finrank ℝ E)^2+0+1:ℕ):ℝ) ≤ a)
    (sm : δ*a^4 ≤ 1) (box : 2+δ ≤ 2^l*δ) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧ (q:ℝ)*δ ≤ a⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed D id (law.mean (tilted P)) (δ*a^5) := by
  have p : 0 < a := by linarith
  have ep : 0 < δ*a^4 := by positivity
  obtain ⟨j,lo,hi⟩ := turn_integer ep sm
  obtain ⟨law,w,fix⟩ := short_law (a:=0) D ep dp box lo le_rfl
  rw [pow_zero,inv_one,mul_one] at fix
  refine ⟨law,_,w,orient_length big dp size hi,?_⟩
  intro P V hv
  have m := tilted_fix P fix dp.le ep.le V hv
  have l := le_mul_of_one_le_right dp.le (one_le_pow₀ (show 1 ≤ a by linarith) (n:=4))
  have u : 8*(δ*a^4) ≤ δ*a^5 := by
    rw [pow_succ _ 4,← mul_assoc δ,mul_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) ep.le
  exact m.trans (by linarith only [l,u,mul_le_of_le_one_right dp.le sm])


end Front
end BGT.Gap.Power.Rotations
