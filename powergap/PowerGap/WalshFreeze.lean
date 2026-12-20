/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshProbe
public import PowerGap.TurnArray

/-! Record each exceptional direction once across all slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
open TensorProduct

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : Finset D} {f : D → L → Bool} {V : Rot E} {δ : ℝ}

omit [FiniteDimensional ℝ E] [Fintype M] [DecidableEq L] in
theorem tagged_probe_change [Nonempty D] (b : OrthonormalBasis D ℝ E) (u : Table M D)
    (tag : GoodTag q f) (p : 0 ≤ δ) (m : M) (w : L → Bool)
    (free : ‖V (goodProbe b q u m)-goodProbe b q u m‖ ≤ δ)
    (fix : ∀ x ∈ qᶜ, ‖V (b x)-b x‖ ≤ δ) :
    ‖V (probe b (tagged f u) (m,w))-probe b (tagged f u) (m,w)‖ ≤ 2*δ := by
  obtain ⟨z,h⟩ := common_tag tag
  rw [probe_split b u h,map_add,add_sub_add_comm,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,walsh_abs,one_mul]
    exact free
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity),map_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have le := sum_le_sum (s := qᶜ) fix
  simp only [sum_const,nsmul_eq_mul] at le
  simp only [map_smul,← smul_sub,norm_smul,sign_norm,one_mul]
  exact le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) p)

end Sketch
end BGT.Gap.Power.Rotations
