/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSummands

/-! Explicit hypotheses for applying the existing simultaneous summand argument. -/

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

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

variable {P J : ℕ}

structure Grid (t n k b P J q p v D R z w r : ℕ) (η ε : ℝ) : Prop where
  params : LogParams t n k (2*η)
  pwr : 1 ≤ P
  fine : invPower n 5 + invPower n 5 ≤ 1/4000
  wide : (P+P)*(2^(t^8)+2^(t^8)) ≤ P^3
  short : (P:ℝ)*((2:ℝ)^k)⁻¹ ≤ 1/2000
  eps : η ≤ ε
  room : ε + 2*(J:ℝ)*ε ≤ ((p:ℝ)^100)⁻¹
  wp : 0 < w
  len : w^r ≤ P
  endpt : n^3 < (v/2)^r*b
  products : wordRate t^z*p*J ≤ w
  reach : 2*wordRate t^z ≤ w
  slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ε
  small : ((2:ℝ)^k)⁻¹ ≤ 1/2000
  allow : q ≤ v^D
  ind : ∀ u ≥ v, CoveredProducts p q (2^(q*u^R)) (fineBits q v R u)
  pr : 0 < R
  start : D < R+z
  first : 2*R+1 ≤ v
  vg : 16 ≤ v
  wage : 4*cardRate t^z ≤ v
  rich : 4*cardRate t^z*(t^16*n) ≤ b
  contradiction : (q*(2*v^R)*J+t^16*n)*cardRate t^z < b

theorem Grid.bounds (a : Grid t n k b P J q p v D R z w r η ε)
    {i : ℕ} (size : i ≤ J) :
    invPower n 5 ≤ 1/4000 ∧ 0 ≤ ε ∧
    ε+2*(i:ℝ)*ε ≤ ((p:ℝ)^100)⁻¹ ∧ wordRate t^z*p*i ≤ w := by
  have pos : 0 ≤ ε := le_trans (by positivity) a.slack
  have e : (i:ℝ) ≤ J := by exact_mod_cast size
  refine ⟨by linarith only [a.fine],pos,?_,?_⟩
  · exact le_trans (by gcongr) a.room
  exact (Nat.mul_le_mul_left _ size).trans a.products

end Front
end BGT.Gap.Power.Rotations
