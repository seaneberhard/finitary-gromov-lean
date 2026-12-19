/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscAbel

/-! Joining two families of maximal partial sums incurs a controlled quadratic cost. -/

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

def joined (H A B C : ℝ) := ((H+1)/H)*(A+B) + (H+1)*C

theorem joined_left {H A B C : ℝ} (p : 0 < H) (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) :
    A ≤ joined H A B C := by
  have g := (one_le_div p).mpr (show H ≤ H+1 by linarith)
  exact ((le_add_of_nonneg_right b).trans (le_mul_of_one_le_left (add_nonneg a b) g)).trans
    (le_add_of_nonneg_right (by positivity))

theorem joined_right {H A B x y : ℝ} (p : 0 < H) (a : 0 ≤ A) (b : y^2 ≤ B) :
    (x+y)^2 ≤ joined H A B (x^2) := by
  have q : (x+y)^2 ≤ (H+1)/H * (0+y^2) + (H+1)*x^2 := by
    field_simp
    linarith only [sq_nonneg (H*x-y)]
  exact q.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity)) _)

theorem joined_sum {H x y : ℝ} {A B C : ℕ → ℝ} (p : 0 < H)
    (a : ∑ k ∈ range N, A k ≤ H^2 * x)
    (b : ∑ k ∈ range N, B k ≤ H^2 * y)
    (c : ∑ k ∈ range N, C k ≤ x) (d : 0 ≤ y) :
    ∑ k ∈ range N, joined H (A k) (B k) (C k) ≤ (H+1)^2 * (x+y) := by
  simp only [joined,sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity))
    (mul_le_mul_of_nonneg_left (c.trans (le_add_of_nonneg_right d)) (by positivity))).trans_eq ?_
  field_simp

def Maximal (N n : ℕ) (f : ℕ → ℂ) (A : ℕ → ℝ) :=
  ∀ k ∈ range N, ∀ i ≤ n, ‖poly i f (phase N k)‖^2 ≤ A k

variable {A B : ℕ → ℝ} {f : ℕ → ℂ}

theorem Maximal.join {H : ℝ} (p : 0 < H) (a : Maximal N n f A)
    (b : Maximal N m (fun j => f (n+j)) B) :
    Maximal N (n+m) f (fun k => joined H (A k) (B k) (‖poly n f (phase N k)‖^2)) := by
  intro k hk i hi
  have ap := (sq_nonneg _).trans (a k hk 0 (Nat.zero_le n))
  by_cases l : i ≤ n
  · exact (a k hk i l).trans (joined_left p ap
      ((sq_nonneg _).trans (b k hk 0 (Nat.zero_le m))) (sq_nonneg _))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge l)
  rw [poly_append]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul,norm_pow,phase_norm ((Nat.zero_le k).trans_lt (mem_range.mp hk)),one_pow,one_mul]
  exact joined_right p ap (b k hk j (by omega))

end Disc

end Sketch
end BGT.Gap.Power.Rotations
