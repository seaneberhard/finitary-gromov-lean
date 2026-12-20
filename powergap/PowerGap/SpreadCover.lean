/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadNumbers

/-! The uniform starting convolution costs a polynomial in the inverse accuracy. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem spread_box {l : ℕ} (h : 100 ≤ n) (eq : n = 2^l) :
    2+((n:ℝ)^5)⁻¹ ≤ 2^(5*l+2)*((n:ℝ)^5)⁻¹ := by
  have b : (100:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  have e : (n:ℝ) = 2^l := by exact_mod_cast eq
  have c : (2:ℝ)^(5*l+2) = 4*(n:ℝ)^5 := by
    rw [pow_add,mul_comm 5,pow_mul,← e];ring
  have p : 0 < (n:ℝ) := by linarith
  obtain ⟨_,_,_,small,_,_⟩ := restart_small b
  rw [c,mul_assoc,mul_inv_cancel₀ (by positivity)]
  linarith only [small]

variable [FiniteDimensional ℝ E]

theorem spread_law {l : ℕ} (H : Finset (Rot E)) (h : 100 ≤ n) (eq : n = 2^l)
    (dim : finrank ℝ E ≤ n) :
    ∃ μ : Law E, μ.Short H (n^9) ∧ μ.Compares H ((n:ℝ)^5)⁻¹ ((n:ℝ)^5)⁻¹ ((n:ℝ)^5)⁻¹ := by
  have p : 0 < n := by omega
  have q : 0 < ((n:ℝ)^5)⁻¹ := by positivity
  have f : (1:ℝ) ≤ (↑(n^5:ℕ):ℝ)*((n:ℝ)^5)⁻¹ := by
    rw [Nat.cast_pow,mul_inv_cancel₀ (by positivity)]
  have k : l ≤ n := eq ▸ (Nat.lt_two_pow_self (n := l)).le
  obtain ⟨μ,a,b⟩ := short_law (a := 0) (q := n^9) (j := n^5) (l := 5*l+2) H q q (spread_box h eq) f (restart_length h k dim)
  refine ⟨μ,a,?_⟩
  simpa only [pow_zero,inv_one,mul_one] using b

theorem spread_budget (h : 100 ≤ n) : n^6*(n^9+1) ≤ n^16 := by
  have a : 1 ≤ n^9 := one_le_pow₀ (by omega)
  have b := Nat.mul_le_mul_right (n^9) (show 2 ≤ n by omega)
  rw [show n^16=n^6*(n*n^9) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem spreading {l : ℕ} [Nontrivial E] (high : 100 ≤ n) (eq : n = 2^l)
    (size : finrank ℝ E ≤ n) (one : 1 ∈ H) (letters : ∀ i ∈ law.atoms, i.2⁻¹ ∈ H)
    (big : 6000001 ≤ t) (mom : MomentLaw law t Q J K) (s : ScalarList J K)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E) (p : P = forbidden J K Q)
    (dust : dR E*(tower t 1164810)⁻¹ ≤ ((n:ℝ)^5)⁻¹) :
    ∃ ν : Law E, ν.Short H (n^16) ∧ ∀ U ∈ H, ∀ W ∈ H,
      RecordedPair P U W (n:ℝ)⁻¹ → ∀ b, ‖vector (U⁻¹ * W)‖^2 + 4*(n:ℝ)⁻¹ ≤ b →
        StepMix ν b (U⁻¹ * W) := by
  obtain ⟨μ,a,b⟩ := spread_law H high eq size
  have hn : (100:ℝ) ≤ (n:ℝ) := by exact_mod_cast high
  obtain ⟨dp,ds,tp,ts,td,root⟩ := restart_small hn
  have data : SpreadData law μ H P (n:ℝ)⁻¹ ((n:ℝ)^5)⁻¹ :=
    ⟨dp,ds,tp,ts,td,root,b,letters,t,Q,J,K,big,mom,s,dim,p,dust⟩
  obtain ⟨ν,h,m⟩ := data.mixing one a _ (restart_decay n hn)
  refine ⟨ν,?_,m⟩
  intro i hi
  have u := mem_marks.mp (h hi)
  exact mem_marks.mpr ⟨u.1.trans (spread_budget high),u.2⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
