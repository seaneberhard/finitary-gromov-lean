/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningJoint
public import PowerGap.OpeningWindow
public import PowerGap.OpeningScores

/-! From the first plateau to a conjugacy orbit with an absolute signed mean estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem Design.opening_family (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ v, openIndex e+2 ≤ v ∧ v ≤ 42315 ∧ 2*v+215400 ≤ e+34 ∧ ∃ j < t^82000, ∃ b c : Finset (Rot E),
      b ⊆ (relatives s₀ R)^(3*orbitLength t q j) ∧
      Apart b (fixedS t) ∧ b.Nonempty ∧
      Net ((relatives s₀ R)^(32*orbitLength t q j)) (fixedFine t) c ∧
      c.card ≤ 2^(2*(finrank ℝ E*t^(openPrice e v)))*b.card ∧
      invPower t (2*v) ≤ meanScore b := by
  let := Ready.nontrivial p
  obtain ⟨W,w,v,lo,sharp,start⟩ := Ready.balanced_start p scale none
  obtain ⟨j,l,a,c,g,f,hi⟩ := d.opening_window start.hi sharp p scale none
  obtain ⟨b,n⟩ := rot_net (a.image (turn W))
    (show 0 ≤ fixedS t from (dyadic_pos _ _).le)
  have y := d.opening_orbit scale p l.le g none start sharp n
  have trace (V : Rot E) (hv : V ∈ b) : tau (op V) = tau (op W) := by
    obtain ⟨U,_,rfl⟩ := mem_image.mp (n.subset hv)
    rw [trace_turn]
  have ne := n.nonempty ((g.nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩).image _)
  refine ⟨v,lo,start.hi,sharp,j,l,b,c,?_,n.apart,ne,f,?_,?_⟩
  · intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (n.subset hv)
    have z : W ∈ (relatives s₀ R)^orbitLength t q j :=
      pow_subset_pow_right (Ready.has_one p) (length_mono t q (Nat.zero_le j)) w
    have v : 0 < orbitLength t q j := by unfold orbitLength; positivity
    exact pow_subset_pow_right (Ready.has_one p) (by omega)
      (turn_word (relatives_inv _ _) z (g.subset hU))
  · rw [two_mul,pow_add,mul_assoc]
    exact hi.trans (Nat.mul_le_mul_left _ y)
  have m := common_trace ne trace (invPower_pos big v).le start.trace
  rw [sq,invPower_mul,← two_mul] at m
  exact m

end Sketch
end BGT.Gap.Power.Rotations
