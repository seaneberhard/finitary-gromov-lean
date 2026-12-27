/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRange

/-! Pulling packed words back to a tracked model through a large subspace. -/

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

variable [DecidableEq (Rot E)] [DecidableEq (Rot F)]

theorem track_relatives (a : Tracks s A B L R δ) (w : U ∈ (relatives s A)^l) :
    ∃ X ∈ (relatives s B)^l, Shadows L U X ((l:ℝ)*(2*δ)) := by
  induction l generalizing U with
  | zero =>
    rw [pow_zero,Finset.mem_one] at w
    refine ⟨1,by rw [pow_zero]; exact Finset.mem_one.mpr rfl,?_⟩
    intro v
    rw [w]
    change ‖L v-L v‖ ≤ _
    simp
  | succ l ih =>
    rw [pow_succ'] at w
    obtain ⟨Y,h,Z,v,rfl⟩ := Finset.mem_mul.mp w
    obtain ⟨i,hi,j,hj,rfl⟩ := unpack h
    obtain ⟨X,x,e⟩ := ih v
    have u : Shadows L ((A i)⁻¹ * A j) ((B i)⁻¹ * B j) (2*δ) := track_pair a hi hj
    refine ⟨((B i)⁻¹ * B j)*X,?_,?_⟩
    · rw [pow_succ']
      exact mul_mem_mul (rel_pair hi hj) x
    rw [Nat.cast_succ,add_mul,one_mul]
    exact u.mul e


end Front
end BGT.Gap.Power.Rotations
