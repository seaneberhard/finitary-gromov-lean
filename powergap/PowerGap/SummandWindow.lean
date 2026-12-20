/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandHigh
public import PowerGap.LocalHypothesis
public import PowerGap.GapCosts

/-! At a high-dimensional scalar block the conjugacy mesh estimate uses the shorter-parameter inductive hypothesis. -/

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


variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {i h q t e : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a₀ b₀ Z : Finset (Rot E)}

set_option exponentiation.threshold 4000000

theorem Ready.high_gap (p : Ready big i h s₀ R J K)
    (prior : PackingPrior t (finrank ℝ E))
    (s : Summand.Parameters t e l (finrank ℝ E) (Rotations.splitAt e+25))
    (span : Rotations.splitAt e+2*l+220 ≤ e)
    (sharp : 194999+3*l ≤ max 198029 (e+900))
    (jw : j ≤ n) (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (y : W ∈ (relatives s₀ R)^orbitLength t q j)
    (light : Disc.Light (t^122400) W)
    (mesh : Mesh J ((relatives s₀ R)^orbitLength t q j) a₀)
    (msh : Mesh J (a₀.image (turn W)) b₀) :
    a₀.card ≤ 2^(finrank ℝ E*t^(194499-(l+l+l)))*b₀.card := by
  let := Ready.nontrivial p
  obtain ⟨Q₀,T₀,base,le,t₀,dim,ind⟩ := prior
  let A := (relatives s₀ R)^orbitLength t q j
  have u : 1 ∈ A := one_mem_pow (Ready.has_one p)
  have v : A⁻¹ = A := by unfold A; rw [← inv_pow,relatives_inv]
  have left : ∀ k, ∀ V ∈ (A^2)^k, Commute J (op V) := by
    intro k V x
    unfold A at x
    rw [← pow_mul,← pow_mul] at x
    exact word_central p.left x
  have w : (A^2)^Summand.horizon t ⊆ (relatives s₀ R)^gapSpan t q n := by
    unfold A
    rw [← pow_mul,← pow_mul,← mul_assoc,mul_comm (orbitLength t q j)]
    apply pow_subset_pow_right (Ready.has_one p)
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q jw))
    have z : 1 ≤ openingPowers t := by have := openingPowers_two big;omega
    exact (Summand.horizon_le big).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_left _ z))
  exact s.count (by omega) span sharp (divisorBase_log.trans p.scale) primeCutoff_large
    (divisorBase_three.trans base) le t₀ ((Nat.mul_le_mul_right _ s.low).trans dim) ind
    u v left p.units (none.subset w) y light mesh msh

end Sketch
end BGT.Gap.Power.Rotations
