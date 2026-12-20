/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankBlock

/-! The stopping block has the required density at its chosen threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem rank_stop (dim : finrank ℝ F ≤ t^3000001) (idx : i < stageCount t)
    (bits : t^4900000 ≤ 32*t^3000001*finrank ℝ F)
    (dens : Dense (t^3000001) (t^4900000) (t^1897949)
      (finrank ℝ F) (price s A ((outer big).ρ i)))
    (stop : ¬ RankSplit (outer big) (t^1897949) t blockRank i s A) (ctrl : Pressure big i s A 2) :
    SecondBlock big i (blockRank (Nat.log t (finrank ℝ F))) ((outer big).ρ i) s A := by
  have p : 0 < t := by omega
  have hi : i*t^2265158 < t^3000001 := by
    refine (Nat.mul_lt_mul_of_pos_right idx (by positivity : 0 < t^2265158)).trans_eq ?_
    unfold stageCount
    rw [← pow_add]
  have width := outer_width big hi
  exact ⟨dim,idx,rank_entry big _ bits,rfl,by linarith only [width],
    dens.linear_bits big (by decide),second_stable big stop,ctrl.weaken⟩

end BGT.Gap.Power.Rotations
