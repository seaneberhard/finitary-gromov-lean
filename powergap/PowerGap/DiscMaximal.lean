/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscBisect

/-! The Rademacher–Menshov estimate for coefficients bounded in modulus, with an explicit weight for every phase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem poly_charge (a : n ≤ N) {f : ℕ → ℂ} (b : ∀ i < n, ‖f i‖ ≤ ε) :
    ∑ k ∈ range N, ‖poly n f (phase N k)‖^2 ≤ (N:ℝ)*(n*ε^2) := by
  rw [parseval a]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (b _ (mem_range.mp hi)) 2).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

theorem maximal_exists (a : n ≤ N) (l : n ≤ 2^h) {f : ℕ → ℂ} (b : ∀ i < n, ‖f i‖ ≤ ε) :
    ∃ A : ℕ → ℝ, Maximal N n f A ∧
      ∑ k ∈ range N, A k ≤ ((h:ℝ)+1)^2*((N:ℝ)*(n*ε^2)) := by
  induction h generalizing f n with
  | zero =>
    refine ⟨fun k => ‖poly n f (phase N k)‖^2,?_,?_⟩
    · intro k _ i hi
      rw [pow_zero] at l
      rcases (show i=0 ∨ i=n by omega) with rfl|rfl
      · simp [poly]
      exact le_rfl
    simpa using poly_charge a b
  | succ h ih =>
    let u := min n (2^h)
    let v := n-u
    have un : u ≤ n := min_le_left _ _
    have uv : u+v=n := by omega
    have len : v ≤ 2^h := by unfold v u; rw [pow_succ] at l; omega
    have bf (i : ℕ) (w : i < u) := b i (by omega)
    obtain ⟨A,r,d⟩ := ih (un.trans a) (min_le_right _ _) bf
    obtain ⟨B,s,e⟩ := ih (f := fun i => f (u+i)) (by omega) len (fun i w => b (u+i) (by omega))
    have p : 0 < (h:ℝ)+1 := by positivity
    refine ⟨_,uv ▸ (Maximal.join p r s),?_⟩
    refine (joined_sum p d e (poly_charge (un.trans a) bf) (by positivity)).trans_eq ?_
    rw [← uv,Nat.cast_add u v,Nat.cast_succ]
    ring

end Disc

end Sketch
end BGT.Gap.Power.Rotations
