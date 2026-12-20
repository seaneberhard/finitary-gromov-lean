/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandChoice
public import PowerGap.SummandConflict

/-! Dimension and scale inequalities for the inductive conjugacy-cell bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable {t e i l d q k Q₀ T₀ : ℕ} {ξ χ ω σ w : ℝ}

set_option exponentiation.threshold 4000000

structure SummandBudget (t e i d r l q : ℕ) (ε σ ω ξ χ g w : ℝ) : Prop where
  small : ε < 1
  trace : (d:ℝ)*((t^117400:ℕ)*(2*ε)+(t^117400:ℕ)*(2*ε)) + (160:ℝ)*r ≤ χ
  trim : ((t^117400:ℕ):ℝ)*χ^2 ≤ (d:ℝ)^2
  cost : 16*((t^117400:ℕ):ℝ)^2*w ≤ 1
  cover : 384*d < t^(e-117250)*t^117400
  pos : 0 < g
  span : (d:ℝ)*g ≤ w
  many : 4*(160*r) + 8*q*t^(e-117250) ≤ 3*d
  fit : (d:ℝ)^2 * (g⁻¹ * (9*ε)) ≤ ξ
  pinch : q*(2*ξ) ≤ 1/2
  price : 2*ε+4*q*ξ ≤ ω
  nn : 0 ≤ ω
  single : ω ≤ σ
  length : ((2^(t^117300):ℕ):ℝ)*ω ≤ σ
  precision : wordEps (t^117300) ≤ wordEps (101*t^117100)
  labels : (l+3)*2 ≤ t^(e+117400-i)
  blocks : q ≤ t^(117500-i)
  relax : 2*σ+1/1000 ≤ 1/2
  slack : wordEps (t^117300) ≤ invPower (t^300001) 5
  test : 4*((d:ℝ)*invPower t (i-3+3)) ≤ (q:ℝ)*(t^(e-117250):ℕ)
  cheap : 20*d+(l+3)*2 ≤ t^300004
  room : (i-3)+8 < 36310
  rank : t^191996 ≤ d
  hi : d ≤ t^300001
  lower : 279000 ≤ e
  upper : i ≤ 37000

end Sketch
end BGT.Gap.Power.Rotations
