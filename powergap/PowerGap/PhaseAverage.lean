/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PhasePath

/-! Summing a single difference in both orders gives a uniform character approximation with no factor of the interval length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate
variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ}

theorem almost_linear (f : ℕ → ℝ) (pos : 0 < H) (le : j ≤ H)
    (nn : 0 ≤ ε) (ap : ∀ i k, i+k ≤ 2*H → |f (i+k) - (f i+f k)| ≤ ε) :
    |f j - j * (f H / H)| ≤ 2*ε := by
  have g (i k : ℕ) (a : i ≤ H) (b : k ≤ H) :
      |(∑ l ∈ range k, f (i+l)) - (k * f i + ∑ l ∈ range k, f l)| ≤ k*ε := by
    have u := sum_le_sum (s := range k) (fun l hl => ap i l (by
      have := mem_range.mp hl
      omega))
    rw [sum_const,card_range,nsmul_eq_mul] at u
    apply le_trans _ u
    have e := abs_sum_le_sum_abs (fun l => f (i+l) - (f i+f l)) (range k)
    rwa [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at e
  have p := g j H le le_rfl
  have q := g H j le_rfl le
  rw [abs_le] at p q
  have e := sum_range_add f j H
  rw [Nat.add_comm j H,sum_range_add] at e
  have a : 0 < (H:ℝ) := by exact_mod_cast pos
  have r : (j:ℝ)*ε ≤ (H:ℝ)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast le) nn
  apply le_of_mul_le_mul_right _ a
  rw [← abs_of_pos a,← abs_mul,abs_of_pos a,sub_mul,mul_assoc (j:ℝ),div_mul_cancel₀ _ a.ne',abs_le]
  constructor <;> linarith only [p,q,r,e]

theorem PhasePath.approx (p : PhasePath (2*H) ε w) (pos : 0 < H) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j ≤ H, ‖w j-z^j‖ ≤ 4*ε := by
  refine ⟨unitPhase (phaseSum w H/H),unitPhase_norm _,?_⟩
  intro j hj
  have h := almost_linear (phaseSum w) pos hj (by linarith [p.eps] : 0 ≤ 2*ε)
    (fun i k e => p.approx_add e)
  rw [← p.lift j,← unitPhase_nat j]
  exact (unitPhase_lip _ _).trans (h.trans (by linarith))

end Sketch
end BGT.Gap.Power.Rotations
