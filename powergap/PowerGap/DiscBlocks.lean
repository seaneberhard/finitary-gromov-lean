/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscVectors

/-! The rectangular Cesàro sum is bounded linearly in the long side, even on bad phases. -/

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

def block (V : Rot E) (L n : ℕ) (a b : ℕ → ℂ) :=
  ∑ i ∈ range L, ∑ j ∈ range L, a i * (b j * corr V i (n+j))

variable [Nontrivial E]

theorem Tiny.block_norm (t : Tiny L V) (n : ℕ) {a b : ℕ → ℂ} (p : ∀ i, ‖a i‖ ≤ 1)
    (q : ∀ i, ‖b i‖ ≤ 1) : ‖block V L n a b‖ ≤ 8*(L:ℝ) := by
  have ax (i : ℕ) := (Complex.abs_re_le_norm (a i)).trans (p i)
  have ay (i : ℕ) := (Complex.abs_im_le_norm (a i)).trans (p i)
  have bx (i : ℕ) := (Complex.abs_re_le_norm (b i)).trans (q i)
  have by' (i : ℕ) := (Complex.abs_im_le_norm (b i)).trans (q i)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [block,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,zero_add,sum_sub_distrib,sum_add_distrib]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  linarith only [t.packet_pair n ax bx,t.packet_pair n ay by',t.packet_pair n ax by',
    t.packet_pair n ay bx]

def rect (V : Rot E) (L N : ℕ) (z : ℂ) :=
  ∑ i ∈ range L, ∑ j ∈ range N, (conj z)^i*(z^j*corr V i j)

theorem Tiny.rect_norm (t : Tiny L V) (u : ‖z‖ ≤ 1) (l : L ∣ N) :
    ‖rect V L N z‖ ≤ 8*(N:ℝ) := by
  obtain ⟨k,rfl⟩ := l
  induction k with
  | zero => simp [rect]
  | succ k ih =>
    have eq : rect V L (L*(k+1)) z = rect V L (L*k) z +
        block V L (L*k) (fun i => conj z ^ i) (fun i => z ^ (L*k+i)) := by
      simp only [rect,block,Nat.mul_succ,sum_range_add,sum_add_distrib]
    have p (i : ℕ) : ‖conj z ^ i‖ ≤ 1 := by
      rw [norm_pow,Complex.norm_conj];exact pow_le_one₀ (norm_nonneg _) u
    have q (i : ℕ) : ‖z ^ (L*k+i)‖ ≤ 1 := by
      rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) u
    rw [eq]
    exact (norm_add_le _ _).trans
      ((add_le_add ih (t.block_norm _ p q)).trans_eq (by rw [Nat.mul_succ,Nat.cast_add,mul_add]))

end Disc

end Sketch
end BGT.Gap.Power.Rotations
