/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscSplitCost

/-! Doubling the complementary triangles and interpolating odd lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


theorem sweep_both (a : n ≤ N) (l : N ≤ 2^h) (b : n ≤ 2^d)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    SweepBound N n z₀ (powerCoeff T x y) ((2*(d:ℝ)+1) * (((h:ℝ)+1)^2 * N)) := by
  let c := ((h:ℝ)+1)^2 * N
  have p : (N:ℝ) ≤ c := le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by simp))
  have u : 0 ≤ c := (Nat.cast_nonneg N).trans p
  have zero : SweepBound N 0 z₀ (powerCoeff T x y) 0 := by simp [SweepBound,down,up]
  induction d generalizing n y with
  | zero =>
    rw [pow_zero] at b
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · exact zero.mono (by positivity)
    simpa using zero.next (by norm_num) p q r s w
  | succ d ih =>
    let m := n / 2
    have am : m ≤ N := by omega
    have bm : m ≤ 2^d := by rw [pow_succ] at b; omega
    have h₁ := (ih am bm s (by simp [SweepBound,down,up])).1
    have s' : ‖(T^m) y‖ ≤ 1 :=
      ((T^m).le_opNorm y).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_small q m)).trans s)
    have h₂ := (ih am bm s' (by simp [SweepBound,down,up])).2
    have e : (fun j => powerCoeff T x y (m+j)) = powerCoeff T x ((T^m) y) := by
      funext j
      rw [powerCoeff,add_comm m j,pow_add]
      rfl
    have v : ∑ k ∈ range N, ‖hankelSq m (powerCoeff T x y) (z₀ k)‖ ≤ c*m := by
      exact (coeff_rect am (am.trans l) q r s w).trans_eq (by unfold c;ring)
    have even : SweepBound N (m+m) z₀ (powerCoeff T x y) ((2*(d:ℝ)+1)*c+c) := by
      constructor
      · simp only [down_double]
        simpa using double_cost (c := fun _ => 1) h₁ v u (by simp)
      simp only [up_double,e]
      refine double_cost h₂ v u (fun k hk => ?_)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (radial_norm ((Nat.zero_le _).trans_lt (mem_range.mp hk)) (w k hk))
    rcases (show n=m+m ∨ n=m+m+1 by omega) with hx|hx
    · rw [hx]
      exact even.mono (by rw [Nat.cast_succ];linarith only [u])
    rw [hx]
    exact (even.next (by positivity) p q r s w).mono (by rw [Nat.cast_succ];exact le_of_eq (by ring))
end Disc

end Sketch
end BGT.Gap.Power.Rotations
