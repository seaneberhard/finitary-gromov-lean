/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscShift
public import PowerGap.DiscBlocks

/-! The omitted endpoint and the excess tail in the shift cost at most three per short index. -/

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

theorem high_end (V : Rot E) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol) (l : i < N) :
    ‖∑ j ∈ range (i+1), place V z i (N+j)‖ ≤ 1 := by
  have p (j : ℕ) : ‖place V z i (N+j)‖ ≤ ‖z‖^N := by
    rw [place_norm]
    have a : |corr V i (N+j)| ≤ 1 := (tau_bound _).trans (norm_op _)
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) u)).trans
      ((mul_le_of_le_one_right (by positivity) a).trans
        (pow_le_pow_of_le_one (norm_nonneg _) u (by omega)))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => p j).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  have h := (Nat.cast_le (α := ℝ)).mpr (show i+1 ≤ N from l)
  have r : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact (mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ r (by decide : 2 ≠ 0)))
    (by positivity)).trans (d.trans (by norm_num [tol]))

variable [Nontrivial E]

theorem Tiny.one_row (t : Tiny L V) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol)
    (l : L ≤ N) (j : i < L) :
    ‖(↑((‖z‖^2)^i):ℂ) * signal N V z - ∑ k ∈ range N, place V z i k‖ ≤ 3 := by
  have eq := congrArg (fun m => ∑ k ∈ range m, place V z i k) (Nat.add_comm (i+1) N)
  rw [sum_range_add _ (i+1) N,sum_range_add _ N (i+1),shifted] at eq
  rw [show (↑((‖z‖^2)^i):ℂ) * signal N V z - ∑ k ∈ range N, place V z i k =
      (∑ k ∈ range (i+1), place V z i (N+k)) -
        ∑ k ∈ range (i+1), place V z i k by linear_combination eq]
  exact (norm_sub_le _ _).trans ((add_le_add (high_end V u d (j.trans_le l))
    (t.low u j.le)).trans (by norm_num))

theorem Tiny.all_rows (t : Tiny L V) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol)
    (l : L ≤ N) (r : L ∣ N) :
    (∑ i ∈ range L, (‖z‖^2)^i) * ‖signal N V z‖ ≤ 11*(N:ℝ) := by
  have a : ‖(↑(∑ i ∈ range L, (‖z‖^2)^i):ℂ) * signal N V z - rect V L N z‖ ≤ (L:ℝ)*3 := by
    rw [Complex.ofReal_sum,sum_mul,rect,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi =>
      t.one_row u d l (mem_range.mp hi)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  have c := (norm_le_norm_sub_add _ _).trans (add_le_add a (t.rect_norm u r))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)] at c
  linarith only [c,(Nat.cast_le (α := ℝ)).mpr l]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
