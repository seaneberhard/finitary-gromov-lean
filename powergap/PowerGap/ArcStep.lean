/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcAscent
public import PowerGap.ArcSample

/-! Conditional means on coarse conjugacy representatives. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V W X Y Z : Rot E} {x y z : E} {law : Law E} {t : ℕ}
  {a b c D : Finset (Rot E)} {M T : E →L[ℝ] E} {δ ε l u r v : ℝ}

set_option exponentiation.threshold 25000000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

theorem Design.arc_step (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q)
    (o : ArcOrbit (relatives S R) t q j P b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card)
    (start : 10^6*invPower t 1898799 ≤ rayScore P a)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      (15999/8000)*rayScore P a ≤ rayScore P f := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,m⟩ := ray_middle p d eq (rayMean_small P ne) (rayMean_image P a)
  obtain ⟨g,into,cl⟩ := o.round big (Ready.has_one p) (relatives_inv _ _) hu sub ne
  have b' : c.card^2 ≤ 2^(2*k)*(a ×ˢ a).card := by
    rw [card_product, two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq c.card).le.trans (Nat.mul_le_mul size size)
  exact arc_ascent ne (fun _ hx _ hy l => o.apart _ (sub hx) _ (sub hy) l)
    (arc_fine big) (invPower_pos big _)
    start small m cl into (by positivity) b' (ascent_pay big k)

end Sketch
end BGT.Gap.Power.Rotations
