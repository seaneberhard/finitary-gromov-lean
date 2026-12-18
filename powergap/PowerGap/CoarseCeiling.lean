/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoarseLetters
public import PowerGap.MeanPacking

/-! Translate a cluster of the orbit by the amplified packing to force a uniform variance floor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 600001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem coarse_ceiling (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (ep : 0 < ε) (coarse : ε ≤ invPower t 100)
    (fine : 2*resolution t (j+1) ≤ intermediate t j) (gap : 4*resolution t (j+1) ≤ ε)
    (size : c.card ≤ 2^k*a.card) (budget : k+1 ≤ finrank ℝ E*t^277188) :
    ε^2/32 < 1-meanScore a := by
  let := Ready.nontrivial p
  by_contra! high
  obtain ⟨f,sf,large,diam⟩ := half_diameter ne ep high
  obtain ⟨s,ss,ap,more⟩ := coarse_letters p d j
  have far : Apart f (intermediate t j) := o.apart.restrict (sf.trans sub)
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) (ap.mono coarse) far diam fine gap ?_
    intro y hy X hx
    apply o.net.covers
    refine pow_subset_pow_right (Ready.has_one p)
      (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add]
    exact mul_mem_mul (ss hy) (o.words (sub (sf hx)))
  have z := (cost.trans size).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_succ] at z
  have fp : 0 < f.card := Nat.pos_of_mul_pos_left (ne.card_pos.trans_le large)
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fp).not_ge z

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
