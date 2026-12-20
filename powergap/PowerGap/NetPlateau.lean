/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoverMargin

/-! Telescope exactly t^1164650 steps. The endpoint bound equals the product of the allowable factors, so a strict excess at every step is impossible. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

theorem telescope_card {f : ℕ → ℕ} {N A : ℕ} (p : 0 < N) (start : 1 ≤ f 0)
    (stop : f N ≤ 2^(A*N)) : ∃ j < N, f (j+1) ≤ 2^A*f j := by
  by_contra! h
  have g (i : ℕ) (l : i ≤ N) : 2^(A*i) ≤ f i ∧ (0 < i → 2^(A*i) < f i) := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have b := (Nat.mul_le_mul_left (2^A) (ih (by omega)).1).trans_lt (h i l)
      rw [Nat.mul_succ,Nat.add_comm,pow_add]
      exact ⟨b.le,fun _ => b⟩
  exact (g N le_rfl).2 p |>.not_ge stop

end Sketch
end BGT.Gap.Power.Rotations
