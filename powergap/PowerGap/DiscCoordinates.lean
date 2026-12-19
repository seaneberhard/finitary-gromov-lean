/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscPairs
public import PowerGap.DiscHigh

/-! Screened coordinate polynomials on the smaller disc satisfy the loop estimate including their high coefficients. -/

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

variable {l w₀ : Fin 4}

def testedRow (N : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Y : E →L[ℝ] E) (m : ℕ) (w₀ : Fin 4) (z : ℂ) :=
  ∑ l, tested N (R l) (R w₀) X Y m z

def entry (R : Fin 4 → E →L[ℝ] E) (X Y : E →L[ℝ] E) (m : ℕ) (w₀ : Fin 4) (i j : ℕ) : ℂ :=
  ∑ l, (loopTerm (R l) (adjoint (R w₀)*X^(m+1)) X Y i j:ℂ)

theorem tested_row (N : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Y : E →L[ℝ] E)
    (m : ℕ) (w₀ : Fin 4) (z : ℂ) :
    testedRow N R X Y m w₀ z = grid N (entry R X Y m w₀) z :=
  (grid_of_sum N (fun l i j => (loopTerm (R l) (adjoint (R w₀)*X^(m+1)) X Y i j:ℂ)) z).symm

theorem tested_small (p : ∀ i, ‖R i‖ ≤ 1) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1)
    (m : ℕ) (w₀ : Fin 4) (i j : ℕ) : ‖entry R X Y m w₀ i j‖ ≤ 8 := by
  have b := mul_small ((adjoint.norm_map _).le.trans (p w₀)) (pow_small x (m+1))
  refine (norm_sum_le _ _).trans ?_
  simp_rw [Complex.norm_real,Real.norm_eq_abs]
  refine (sum_le_sum fun l _ => loopTerm_bound (p l) b x y i j).trans ?_
  norm_num

theorem screened_grid (p : ∀ i, ‖R i‖ ≤ 1) (x : ‖X‖ ≤ 1) (y : ‖spun Z U‖ ≤ 1)
    (v : GoodTrace N η R X Z U) (e : η ≤ tol)
    (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol) (g : m ≤ N) (w₀ : Fin 4) :
    ‖testedRow N R X (spun Z U) m w₀ z‖ ≤ 9*tol*2^m := by
  have l : ∑ k ∈ range N, ‖∑ i ∈ range (k+1), entry R X (spun Z U) m w₀ i (k-i)‖ ≤ η*2^m := by
    simp only [entry,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact v _ g w₀
  rw [tested_row]
  refine (grid_estimate (tested_small p x y m w₀) l u d).trans ?_
  have q := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (2:ℝ)^m)
  have a := le_mul_of_one_le_right tol_pos.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m))
  linarith only [q,a]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
