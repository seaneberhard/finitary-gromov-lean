/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscGram

/-! Weighted sums of consecutive shifts have Hilbert–Schmidt norm at most the square root of twice the length. -/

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

open TensorProduct
variable {a b' : ℕ → ℝ}

def packet (V : Rot E) (L n : ℕ) (a : ℕ → ℝ) :=
  ∑ i ∈ range L, a i • frame (op (V^(n+i)))

theorem packet_inner (V : Rot E) (L n m : ℕ) (a b : ℕ → ℝ) :
    ⟪packet V L n a,packet V L m b⟫ =
      ∑ i ∈ range L, ∑ j ∈ range L, a i*(b j*corr V (n+i) (m+j)) := by
  rw [packet,packet,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  erw [real_inner_smul_left (frame _) _ (a i),real_inner_smul_right (frame _) (frame _) (b j),
    frame_pair,corr]

variable [Nontrivial E]

theorem Tiny.packet_norm (t : Tiny L V) (n : ℕ) (p : ∀ i, |a i| ≤ 1) :
    ‖packet V L n a‖^2 ≤ 2*(L:ℝ) := by
  rw [← real_inner_self_eq_norm_sq,packet_inner]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_).trans (t.gram le_rfl)
  rw [corr_move]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (p i)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (p j))

theorem Tiny.packet_pair (t : Tiny L V) (n : ℕ) (p : ∀ i, |a i| ≤ 1) (q : ∀ i, |b' i| ≤ 1) :
    |∑ i ∈ range L, ∑ j ∈ range L, a i * (b' j * corr V i (n+j))| ≤ 2*(L:ℝ) := by
  have h := abs_real_inner_le_norm (packet V L 0 a) (packet V L n b')
  rw [packet_inner] at h
  simp only [zero_add] at h
  refine h.trans ?_
  linarith only [t.packet_norm 0 p,t.packet_norm n q,
    sq_nonneg (‖packet V L 0 a‖ - ‖packet V L n b'‖)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
