/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSpan

/-! Uniform fine and coarse precision checks for the direct sum procedure. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

theorem Span.time_fit (s : Span x n K p P) : 2^(x^8) ≤ P ∧
    1 ≤ P ∧ (P+P)*(2^(x^8)+2^(x^8)) ≤ P^3 := by
  have a := s.wide
  have b := s.space
  have c := s.factor
  have e := s.time
  refine ⟨by omega,by omega,?_⟩
  calc
    _ ≤ (P*2)*P := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (P*P)*P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem Span.precise (s : Span x n K p P) (count : J ≤ n) :
    invPower n 5 + invPower n 5 ≤ 1/4000 ∧
    (P:ℝ)*((2:ℝ)^(8*K))⁻¹ ≤ 1/2000 ∧
    ((P:ℝ)^12)⁻¹ ≤ ((P:ℝ)^4)⁻¹ ∧
    ((P:ℝ)^4)⁻¹ + 2*(J:ℝ)*((P:ℝ)^4)⁻¹ ≤ ((p:ℝ)^100)⁻¹ ∧
    (p:ℝ)*((2:ℝ)^(8*K))⁻¹ ≤ ((P:ℝ)^4)⁻¹ ∧
    ((2:ℝ)^(8*K))⁻¹ ≤ 1/2000 := by
  obtain ⟨u,v,m,h,e⟩ := s.casts
  have pos : 1 ≤ (P:ℝ) := by linarith
  have pn := s.space
  have pp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by have := s.wide; omega)
  rw [inv_five,e]
  refine ⟨by linarith only [inv_small u (by decide : 1 ≤ (5:ℕ))],
    gap_short h,inv_shrink pos (by decide),?_,?_,(inv_small h (by decide)).trans (by norm_num)⟩
  · exact grid_room h ((by exact_mod_cast count : (J:ℝ) ≤ n).trans v) pp
      (by exact_mod_cast s.spare)
  exact pay_inv pos (s:=1) (by rw [pow_one]; exact m) (by decide)

theorem Span.other (s : Span x n K p P) :
    invPower n 5+2*(2*((P:ℝ)^24)⁻¹) ≤ 1/2000 ∧ ((P:ℝ)^12)⁻¹ ≤ 1/4000 := by
  obtain ⟨u,_,_,h,_⟩ := s.casts
  rw [inv_five]
  constructor
  · linarith only [inv_small u (by decide : 1 ≤ (5:ℕ)),inv_small h (by decide : 1 ≤ (24:ℕ))]
  exact (inv_small h (by decide)).trans (by norm_num)

end Front
end BGT.Gap.Power.Rotations
