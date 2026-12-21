/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnSet
public import PowerGap.BulkBudget

/-! A linear estimate for the excess of a shortened trace polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


variable [Nontrivial E] {H c : ℝ}

theorem Quiet.charge (sc : Quiet N m h ρ H)
    (unit : ‖z‖ = ρ) (u : ‖z‖ ≤ 1) (nonneg : 0 ≤ c)
    (good : c ≤ 1 → ‖signal N V z‖ ≤ 1/40)
    (big : ‖signal N V z‖+1 ≤ H) :
    Bulk.excess (signal m V z) ≤ (signal m V z*(jump m V z)^h).re + (1/2:ℝ)^h + (2*h+2)*c := by
  have r := sc.extra
  have small : ‖signal m V z‖ ≤ ‖signal N V z‖ + 1/10000 := by
    have l := signal_trim V (show m ≤ N by omega) u
    rw [unit] at l
    have y := norm_sub_norm_le (signal m V z) (signal N V z)
    rw [norm_sub_rev] at y
    linarith only [l,y,sc.trim]
  have fit : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [unit]; exact sc.half
  have g := jump_near V sc.pos u fit
  rw [unit] at g
  have b := jump_unit V sc.pos fit
  have a := real_half (by linarith only [small,big] : ‖signal m V z‖ ≤ H)
    (mul_nonneg (by positivity) (pow_nonneg (unit ▸ norm_nonneg z) _)) sc.tiny b g
  refine Bulk.point_charge nonneg a (jump_diff b (g.trans (sc.acc.trans (by norm_num))) h) ?_
  intro x
  have ok : ‖signal m V z‖ ≤ 1/36 := by linarith only [small,good x]
  exact ⟨ok,jump_small ok b (g.trans sc.acc)⟩

theorem Quiet.total (sc : Quiet N m h ρ H)
    (e : 0 ≤ ρ) (u : ρ ≤ 1)
    (big : ∀ w : ℂ, ‖w‖ = 1 → ‖signal N V (ρ*w)‖ + 1 ≤ H)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N V (ρ*phase N i)‖ ≤ 1/40)) :
    ∑ i ∈ range N, Bulk.excess (signal m V (ρ*phase N i)) ≤ N*(1/2:ℝ)^h + (2*h+2)*c := by
  have r := sc.extra
  refine Bulk.sum_charge ?_ (return_cancel V ρ sc.room) fee
  intro i hi
  have l := phase_norm (by omega : 0 < N) i
  have d : ‖(ρ:ℂ)*phase N i‖ = ρ := by rw [norm_mul,l,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
  exact sc.charge d (d.le.trans u) (g i hi).1 (g i hi).2 (big _ l)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
