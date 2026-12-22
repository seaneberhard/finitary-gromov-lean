/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierGuard
public import PowerGap.GramApprox

/-! Room for the variable order of the doubled tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

theorem tier_space {u : ℕ} (bound : u ≤ 398050) (a : Ready big n h l U J K)
    (ord : Fintype.card I ≤ t^(u+1)) (i : I) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))) :
    0 < finrank ℝ E ∧
    2*(Fintype.card ({j // j ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ) ∧
    2*(Fintype.card ({j // j ≠ i} × UnitIndex J K):ℝ) ≤ (power t (u/2+20))^2 ∧
    8*(4*(finrank ℝ (forbidden J K Q):ℝ)+Fintype.card ({j // j ≠ i} × UnitIndex J K)) ≤
      (finrank ℝ E:ℝ) := by
  have p : 0 < t := by omega
  have pos := (pow_pos p _).trans_le a.rank
  have m : Fintype.card ({j // j ≠ i} × UnitIndex J K) ≤ 4*t^(u+1) := by
    rw [Fintype.card_prod,mul_comm 4]
    exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ord)
      ((Fintype.card_fin _).le.trans (pair_dim _ _))
  have charge : 2*Fintype.card ({j // j ≠ i} × UnitIndex J K) ≤ t^(u+2) := by
    refine (show _ ≤ 8*t^(u+1) by omega).trans ?_
    rw [pow_succ' t (u+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨pos,Real.le_sqrt_of_sq_le ?_,?_,?_⟩
  · have v := (Nat.pow_le_pow_left charge 2).trans (show (t^(u+2))^2 ≤ finrank ℝ E by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right p (by omega)).trans a.rank)
    exact_mod_cast v
  · unfold power
    exact_mod_cast charge.trans (show t^(u+2) ≤ (t^(u/2+20))^2 by rw [← pow_mul]; exact Nat.pow_le_pow_right p (by omega))
  have y := (forbidden_rank J K Q).trans (Nat.mul_le_mul_left 4 rank)
  have w := m.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right p (by have := splitSize_lo t (finrank ℝ E); omega : (u+1) ≤ (splitSize t (finrank ℝ E)))))
  have r : 160*t^(splitSize t (finrank ℝ E)) ≤ finrank ℝ E := by
    refine (Nat.mul_le_mul_right _ (by omega : 160 ≤ t)).trans ?_
    rw [← pow_succ']
    exact split_power big a.rank (by omega)
  exact_mod_cast (show 8*(4*finrank ℝ (forbidden J K Q)+
    Fintype.card ({j // j ≠ i} × UnitIndex J K)) ≤ finrank ℝ E by omega)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
