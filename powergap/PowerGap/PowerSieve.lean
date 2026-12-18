/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AngleFilter

/-! Taking the product over several powers and recording the cost once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

def angleSieve (s : Finset ℕ) (h : ℕ) (U : Rot E) := ∏ q ∈ s, angleFilter h q U

variable {s : Finset ℕ} {h Q q : ℕ}

theorem sieve_one (pos : ∀ j ∈ s, 0 < j) (lim : h ≤ finrank ℝ E) :
    angleSieve s h (1 : Rot E) = 1 :=
  prod_eq_one fun j hj => angleFilter_one (pos j hj) lim

theorem sieve_unit (pos : ∀ j ∈ s, 0 < j) (lim : h ≤ finrank ℝ E) (U : Rot E) :
    |angleSieve s h U| ≤ 1 := by
  rw [angleSieve,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j hj => angleFilter_unit (pos j hj) lim U

theorem sieve_le (pos : ∀ j ∈ s, 0 < j) (lim : h ≤ finrank ℝ E) (U : Rot E) (e : q ∈ s) :
    |angleSieve s h U| ≤ |angleFilter h q U| := by
  rw [angleSieve,← mul_prod_erase _ _ e,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (sieve_unit (fun j hj => pos j (mem_of_mem_erase hj)) lim U)

theorem sieve_degree {I : Type} {W : Submodule ℝ (I → ℝ)}
    (f : I → Rot E) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) (lim : h ≤ finrank ℝ E) (top : ∀ j ∈ s, j ≤ Q) :
    (fun i => angleSieve s h (g⁻¹*f i)) ∈ W^(Q*finrank ℝ E*h*s.card) := by
  let v (q : ℕ) (i : I) := angleFilter h q (g⁻¹*f i)
  have p (q : ℕ) (hq : q ∈ s) : v q ∈ W^(Q*finrank ℝ E*h) :=
    row_power_mono one (Nat.mul_le_mul_right _ <| Nat.mul_le_mul_right _ <|
      (Nat.sub_le _ _).trans (top q hq)) (angleFilter_degree f one rows g lim q)
  have e : (fun i => angleSieve s h (g⁻¹*f i)) = ∏ q ∈ s, v q := by
    ext
    rw [Finset.prod_apply]
    rfl
  rw [e,pow_mul]
  exact row_prod p

end Sketch
end BGT.Gap.Power.Rotations
