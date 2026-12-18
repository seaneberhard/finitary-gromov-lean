/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpectralDegree
public import PowerGap.ChebyshevSlope

/-! A recurrence in moving coordinates costs at most one additional degree per step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

omit [Fintype A] in
theorem row_power_mono (unit : (1 : I → ℝ) ∈ W) (h : m ≤ n) :
    W ^ m ≤ W ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  intro x hx
  simpa only [one_pow,mul_one] using Submodule.mul_mem_mul hx (W.pow_mem_pow unit k)

variable (b : I → OrthonormalBasis A ℝ E)

theorem liftRows_mult [FiniteDimensional ℝ E] {z w : I → A → ℝ}
    (a : z ∈ liftRows b (W^m)) (p : w ∈ liftRows b (W^n)) :
    z*w ∈ liftRows b (W^(m+n)) := by
  rw [pow_add]
  exact liftRows_mul b (Submodule.mul_mem_mul a p)

theorem liftRows_step [FiniteDimensional ℝ E] {z w : I → A → ℝ}
    (a : z ∈ liftRows b W) (p : w ∈ liftRows b (W^n)) :
    z*w ∈ liftRows b (W^(n+1)) := by
  rw [pow_succ']
  exact liftRows_mul b (Submodule.mul_mem_mul a p)

theorem turnCos_degree [FiniteDimensional ℝ E] (unit : (1 : I → ℝ) ∈ W)
    (z : I → A → ℝ) (p : z ∈ liftRows b W) (k : ℕ) :
    (fun i j => turnCos k (z i j)) ∈ liftRows b (W^k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero]
    exact liftRows_one b (Submodule.one_le.mp le_rfl)
  | one =>
    rw [pow_one]
    exact p
  | more k u v =>
    have q := liftRows_step b p v
    have r := liftRows_mono b (row_power_mono unit (show k ≤ k+2 by omega)) u
    have w := (liftRows b (W^(k+2))).sub_mem ((liftRows b (W^(k+2))).smul_mem (2:ℝ) q) r
    convert w using 1
    ext i j
    simp only [turnCos,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations
