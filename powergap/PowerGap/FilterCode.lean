/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PowerSieve

/-! A version of the code bound allowing exceptional pairs detected by the determinant at a single power. -/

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

variable {F I : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype I] {s : Finset ℕ} {h Q k M : ℕ} {a : ℝ}

def filterRank (d e k M : ℕ) := (e+k-1).choose k * (d^2+1)^M

omit [FiniteDimensional ℝ F] in
theorem filter_code_b (b : OrthonormalBasis A ℝ F) (f : I → Rot E) (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (pos : ∀ j ∈ s, 0 < j) (top : ∀ j ∈ s, j ≤ Q) (lim : h ≤ finrank ℝ E)
    (deg : Q*finrank ℝ E*h*s.card ≤ M)
    (pair : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ a ∨
       ∃ q ∈ s, |angleFilter h q ((f i)⁻¹*f j)| ≤ a^k)
    (small : 2*((Fintype.card (Sym A k) * (finrank ℝ E^2+1)^M):ℝ)*(a^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*(Fintype.card (Sym A k) * (finrank ℝ E^2+1)^M) := by
  obtain ⟨W,p,one,rows⟩ := coordinate_space f (stdOrthonormalBasis ℝ E)
  rw [Fintype.card_fin] at p
  refine polynomial_code (a := a) b v unit p M k
    (fun i j => angleSieve s h ((f i)⁻¹*f j))
    (fun i => row_power_mono one deg (sieve_degree f one rows (f i) lim top)) ?_ ?_ ?_
  · intro i
    rw [inv_mul_cancel,sieve_one pos lim]
  · intro i j e
    rw [abs_mul,abs_pow]
    rcases pair i j e with l|⟨q,hq,r⟩
    · exact (mul_le_of_le_one_right (by positivity) (sieve_unit pos lim _)).trans
        (pow_le_pow_left₀ (abs_nonneg _) l _)
    · have b : |⟪v i,v j⟫| ≤ 1 := by simpa [unit] using abs_real_inner_le_norm (v i) (v j)
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) b)).trans
        ((sieve_le pos lim _ hq).trans r)
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small

theorem filter_code (f : I → Rot E) (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (pos : ∀ j ∈ s, 0 < j) (top : ∀ j ∈ s, j ≤ Q) (lim : h ≤ finrank ℝ E)
    (deg : Q*finrank ℝ E*h*s.card ≤ M)
    (pair : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ a ∨
       ∃ q ∈ s, |angleFilter h q ((f i)⁻¹*f j)| ≤ a^k)
    (small : 2*(filterRank (finrank ℝ E) (finrank ℝ F) k M:ℝ)*(a^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*filterRank (finrank ℝ E) (finrank ℝ F) k M := by
  have y := filter_code_b (stdOrthonormalBasis ℝ F) f v unit pos top lim deg pair
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at y
  exact y (by simpa only [filterRank,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small)

end Sketch
end BGT.Gap.Power.Rotations
