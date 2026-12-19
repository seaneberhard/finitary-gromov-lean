/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscCoordinates
public import PowerGap.DiscRight

/-! The exception contributes two polynomial perturbations for each scalar and each orientation of the cut. -/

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

variable {l w₀ : Fin 4}

theorem regular_difference (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Y) (p : m < N) (u : ‖z‖ ≤ 1)
    (q : Both N (momentsOf J X Y) b z) (r : Both N (momentsOf J Y X) (!b) z)
    (v : regular N P J K X Y z) (lo : w₀ = 0 ∨ w₀ = 1) :
    ‖testedRow N (units4 J K) X Y m w₀ z -
       testedRow N (screen P (units4 J K)) X Y m w₀ z‖ ≤ 160*tol*2^m := by
  rw [testedRow,testedRow,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin 4, 40*tol*2^m) (sum_le_sum ?_) ?_
  · intro l _
    obtain ⟨a,c⟩ := left_bounds s x y cx cy (by omega) q r l
    obtain ⟨d,e⟩ := right_bounds s x y cx cy p u q lo l
    obtain ⟨⟨f,g⟩,h⟩ := v l
    obtain ⟨i,j⟩ := h w₀
    rw [tested_eq,tested_eq,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (pairing u a d f (i m p.le))
      (pairing u c e g (j m p.le))).trans_eq (by ring))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem entry_complex (s : ScalarList J K) (cx : Commute J X) (cy : Commute J Y)
    (m i j : ℕ) :
    convolutionTerm (momentsOf J X Y) (momentsOf J Y X) m i j =
      entry (units4 J K) X Y m 0 i j + Complex.I * entry (units4 J K) X Y m 1 i j := by
  rw [← loop_coordinate s cx cy]
  simp only [entry,← Complex.ofReal_sum,units4,Matrix.cons_val_zero,Matrix.cons_val_one,adj_id,one_mul]
  apply Complex.ext <;> simp

theorem residual_complex (s : ScalarList J K) (cx : Commute J X) (cy : Commute J Y)
    (N m : ℕ) (z : ℂ) :
    residual N (momentsOf J X Y) (momentsOf J Y X) m z =
      testedRow N (units4 J K) X Y m 0 z + Complex.I * testedRow N (units4 J K) X Y m 1 z := by
  rw [← grid_residual,tested_row,tested_row,← grid_scale,← grid_add]
  exact congrArg (fun f => grid N f z) (funext fun i => funext fun j => entry_complex s cx cy m i j)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
