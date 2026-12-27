/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnPrice

/-! A high bias return is flat throughout the screen for orders. -/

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

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}


theorem Platform.flat (v : Platform (relatives s B) T t n
      (reachField η (tower t 22830000)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 22830000)) l)
    (hl : l ≤ heightN t 22690000) (b : 1-bias J X ≤ 1/10^28) :
    FlatPowers J X (heightN t 22000000) (invPower t 24000) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have h : ‖frame (deviation J X)‖ ≤ 1/10^12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [deviation_square z.units]
    nlinarith only [b,sq_nonneg (bias J X-1)]
  have k : heightN t 600000*n ≤ heightN t 22690000 := by
    exact (Nat.mul_le_mul_right n (height_le z.big (by decide : 600000 ≤ 1000000))).trans
      (v.1.span.trans (height_le z.big (by decide)))
  obtain ⟨N,L,u,j,g⟩ := v.2.1.approx m z x hl v.1.pos k (LineScalar.of_complex _ _ _) h
  have c : Commute J (op X) := word_central z.left (in_range.mp x).1
  intro i hi
  have d : J*op (X^i)=op (X^i)*J := by rw [map_pow];exact (c.pow_right _).eq
  exact (return_distance z.units (L.power z.units i) d).trans
    ((powers_frame v.2.1.rk (by have := z.big;omega) u j g i).trans (return_price z.big hi))

end Front
end BGT.Gap.Power.Rotations
