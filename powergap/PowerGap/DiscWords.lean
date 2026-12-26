/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscScreen
public import PowerGap.LocalPowers

/-! Read real trace energy from the commutator and mixed-product grids. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

variable {A₀ B₀ : MomentGrid} {M₀ : ℕ} {δ : ℝ}

open scoped commutatorElement
variable [Nontrivial E] {L₂ : ℕ}

theorem Certified.commutator (s : ScalarList J K) (u : Commute J (op U))
    (t : Certified N M₀ L L₂ δ (startGrid J V U) (endGrid J V U)) (v : TwoTraces J V) :
    Strong N M₀ L₂ ⁅V,U⁆ := by
  have a : SmallStart (startGrid J V U) := by
    apply both_start (start_init s _ _) _ _ (fun m => start_bound s _ _ m 0)
    · rw [start_col,traces_first]; exact v.1
    rw [start_col]; exact v.2
  have b : SmallStart (endGrid J V U) := by
    apply both_start (end_init s _ _) _ _ (fun m => end_bound s _ _ m 0)
    · rw [end_col_norm s u,traces_first]; exact v.1
    rw [end_col_norm s u]; exact v.2
  exact t.light E J _ (small_mix a true) (small_mix b false) (start_row J V U)

theorem Certified.mixed (s : ScalarList J K) (u : Commute J (op U))
    (t : Certified N M₀ L L₂ δ (mixGrid J V W U) (flipGrid J V W U))
    (v : bias J V ≤ 1/100) (w : TwoTraces J W) : Strong N M₀ L₂ (V*U*W*U⁻¹) :=
  t.light E J _ (mix_start s v W U) (flip_start s u w V) (mix_row J V W U)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
