/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RadialMargin
public import PowerGap.Reweighted

/-! An orbit mean of almost full length has a nearby supporting atom. The cost of a miss is at most the deficit in squared length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

def bary (ν : Law F) (x : F) := ν.mean (fun V => V x)

theorem bary_le (ν : Law F) (hx : ‖x‖ ≤ 1) : ‖bary ν x‖ ≤ 1 :=
  mean_norm _ (fun V => (V.norm_map x).le.trans hx)

theorem bary_change (ν : Law F) (x y : F) :
    ν.mean (fun V => ‖V x-y‖^2) = ‖x‖^2 - 2*⟪bary ν x,y⟫ + ‖y‖^2 := by
  have w (V : Rot F) : ‖V x-y‖^2 = ‖x‖^2 + (-2)*⟪V x,y⟫ + ‖y‖^2 := by
    rw [norm_sub_sq_real,V.norm_map]
    ring
  simp_rw [w]
  rw [ν.mean_add,ν.mean_add,ν.factor,ν.mean_const,ν.mean_const,bary,ν.mean_inner]
  ring

theorem bary_hit (ν : Law F) (hx : ‖x‖ = 1) :
    ∃ i ∈ ν.atoms, ‖i.2 x-bary ν x‖^2 ≤ 1-‖bary ν x‖^2 := by
  apply atom_witness (f := fun V => ‖V x-bary ν x‖^2)
  rw [bary_change,real_inner_self_eq_norm_sq,hx]
  linarith

def lossAt (g y : F) := 1 - ‖y‖^2 + ‖offAxis g y‖^2

theorem loss_nonneg (g : F) (e : ‖y‖ ≤ 1) : 0 ≤ lossAt g y :=
  add_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) e)) (sq_nonneg _)

theorem loss_hit (big : 6000001 ≤ t) (dim : t^293598 ≤ finrank ℝ F) (hx : ‖x‖ = 1)
    (eq : y = bary ν x) (low : lossAt g y ≤ invPower t 12880) :
    ∃ i ∈ ν.atoms, ∃ a : ℝ, ‖i.2 x-a • g‖ ≤ testBias t/16 ∧
      |a| * capHeight t < testBias t/16 := by
  obtain ⟨i,h,e⟩ := bary_hit ν hx
  rw [← eq] at e
  have w : ‖y‖ ≤ 1 := eq ▸ bary_le _ hx.le
  unfold lossAt at low
  refine ⟨i,h,offAxis_hit big dim ?_ ?_ w⟩
  · linarith only [e,low,sq_nonneg ‖offAxis g y‖]
  · linarith only [low,pow_le_one₀ (norm_nonneg _) w (n := 2)]

end Sketch
end BGT.Gap.Power.Rotations
