/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscDebit

/-! To ensure goodness on every radius it suffices to bound every independent choice of a point on each one. -/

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

theorem choose_arc (F : ℂ → ℝ) (e : ℝ) (w : ℂ) :
    ∃ z, OnRadius w z ∧ (F z ≤ e → ∀ v, OnRadius w v → F v ≤ e) := by
  by_cases a : ∀ v, OnRadius w v → F v ≤ e
  · exact ⟨w,⟨1,zero_le_one,le_rfl,Or.inl (by simp)⟩,fun _ => a⟩
  push Not at a
  obtain ⟨z,p,q⟩ := a
  exact ⟨z,p,fun t => False.elim ((not_le.mpr q) t)⟩

theorem chosen_bound (F : ℂ → ℝ) (p : ∀ z, 0 ≤ F z)
    (v : ∀ z₀ : ℕ → ℂ, (∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) →
      ∑ k ∈ range N, F (z₀ k) ≤ ε) (m : ℕ) :
    Charge N (ε/tol*(1/2)^m) (fun z => F z ≤ tol*2^m) := by
  choose z a b using fun k => choose_arc F (tol*2^m) (phase N k)
  have q := tol_pos
  refine ⟨fun k => F (z k)/tol*(1/2)^m,?_,?_⟩
  · rw [← sum_mul,← sum_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (v z (fun k _ => a k)) q.le) (by positivity)
  intro k _
  refine ⟨mul_nonneg (div_nonneg (p _) q.le) (by positivity),fun t => b k ?_⟩
  dsimp only at t
  rwa [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,
    div_le_iff₀ q,mul_comm _ tol] at t
end Disc

end Sketch
end BGT.Gap.Power.Rotations
