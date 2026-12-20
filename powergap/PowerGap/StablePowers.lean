/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeightedGcd
public import PowerGap.ClippedOrder

/-! A stable order-weighted trace controls the mean square on every shorter interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}

def localOrder (A : ℕ → Prop) (M k : ℕ) := clipped (fun i => A (k*i)) M

def quality (A : ℕ → Prop) (W : ℕ → ℝ) (M k : ℕ) :=
  (localOrder A M k:ℝ)*(W k)^2

theorem local_bound (A : ℕ → Prop) (M k : ℕ) : localOrder A M k ≤ M :=
  clipped_le _ _

theorem local_clear {k j : ℕ} (jp : 0 < j) (low : j < localOrder A M k) :
    ¬ A (k*j) := fun h => low.not_ge (clipped_min (A := fun i => A (k*i)) jp h)

theorem initial_order (clear : ∀ j, 0 < j → j ≤ M → ¬ A j) : localOrder A M 1 = M := by
  rcases (clipped_mem (A := fun i => A (1*i)) (M := M)) with a|a
  · exact a
  exact False.elim ((clear _ a.1.1 a.1.2) (by simpa using a.2))

theorem quality_le (A : ℕ → Prop) (W : ℕ → ℝ) (M k : ℕ)
    (l : 0 ≤ W k) (p : W k ≤ 1) : quality A W M k ≤ M := by
  have u : W k ^ 2 ≤ 1 := pow_le_one₀ l p
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) u).trans
    (by exact_mod_cast local_bound A M k)

theorem stable_powers (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (mp : 0 < M) (ms : M ≤ t^1100362)
    {k L : ℕ} (le : L ≤ M)
    (step : ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (gain : ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k) :
    ∑ j ∈ range L, W (k*(j+1))^2 ≤ (L:ℝ)*((t:ℝ)^313*(W k)^2) := by
  obtain ⟨q,qp,rq,div⟩ := clipped_orders (A := fun i => A (k*i)) mp step
  refine weighted_total (S := fun j => localOrder A M (k*(j+1))) big scale qp rq
    (local_bound A M k) ((local_bound A M k).trans ms) (sq_nonneg _)
    (fun _ _ => sq_nonneg _) (fun _ _ => clipped_pos _ mp) ?_ ?_
  · intro j hj
    simpa only [localOrder,mul_assoc] using div j ((mem_range.mp hj).trans_le le)
  · intro j hj
    have a := gain j ((mem_range.mp hj).trans_le le)
    rw [quality,quality,mul_left_comm (t:ℝ)] at a
    exact a

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
