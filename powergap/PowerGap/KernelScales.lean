/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelTree
public import PowerGap.LocalFitUnits

/-! Costs for one leaf and the logarithmic number of binary steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {u t d x y z f : ℕ}
set_option exponentiation.threshold 25000000

theorem restore_tree_pay (big : 6000001 ≤ u) (j₀ : j ≤ u)
    (cut : f ≤ u) (dim : d ≤ u^3000001) :
    (2^(u^3000007))^j*2^(f*d) ≤ 2^(u^3000009) := by
  have a : 1 < u := by omega
  rw [← pow_mul,← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  have b := Nat.mul_le_mul_left (u^3000007) j₀
  rw [← pow_succ] at b
  have c := Nat.mul_le_mul cut dim
  rw [← pow_succ'] at c
  refine (Nat.add_le_add b (c.trans (Nat.pow_le_pow_right a.le
    (by decide : 3000002 ≤ 3000008)))).trans ?_
  rw [← two_mul,pow_succ' u 3000008]
  exact Nat.mul_le_mul_right _ a

theorem leaf_cardinality (size : 2^y ≤ z^u)
    (scope : (x+u^3000009)*u < y) (cell : z ≤ 2^x*d) : 2^(u^3000009) < d := by
  by_contra! le
  have g := size.trans (Nat.pow_le_pow_left (cell.trans (Nat.mul_le_mul_left (2^x) le)) u)
  rw [← pow_add,← pow_mul] at g
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) scope).not_ge g

theorem tree_duration {a L : ℕ} (big : 6000001 ≤ t) (p : t^12 ≤ a)
    (q : 120000000*a ≤ L) :
    ((2^L+2^L)*(2^(t^8)+2^(t^8)) ≤ 2^(L+L)) ∧
    (2^L+2^L)*2^(t^8)*(2^(t^8)*2^(t^8))^(t^3) ≤ 2^(L+L) := by
  have tp : 0 < t := by omega
  have ap := (pow_pos tp 12).trans_le p
  have t₀ := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 12)).trans p
  have b := (Nat.pow_le_pow_right tp (by decide : 11 ≤ 12)).trans p
  have k : (t^8+t^8)*t^3 = 2*t^11 := by ring
  refine ⟨?_,?_⟩
  · rw [← two_mul,← two_mul,← pow_succ',← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← two_mul,← pow_succ',← pow_add,← pow_add,← pow_mul,← pow_add,k]
    exact Nat.pow_le_pow_right (by decide) (by omega)


theorem tree_accuracy {a : ℕ} (big : 6000001 ≤ t) (p : t^12 ≤ a) :
    ((((2^(t^8):ℕ):ℝ))*((2^(t^8):ℕ):ℝ))^(t^3) * wordEps (104*a) ≤ 1/2000 := by
  have tp : 0 < t := by omega
  have ap := (pow_pos tp 12).trans_le p
  have b := (Nat.pow_le_pow_right tp (by decide : 11 ≤ 12)).trans p
  have k : (t^8+t^8)*t^3 = 2*t^11 := by ring
  have h := wordEps_mul (le_refl (2^(2*t^11):ℕ)) (by omega : 2*t^11+11 ≤ 104*a)
  rw [← Nat.cast_mul,← Nat.cast_pow,← pow_add,← pow_mul,k]
  exact h.trans (by norm_num [wordEps])

end Sketch
end BGT.Gap.Power.Rotations
