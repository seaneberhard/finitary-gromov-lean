/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelBudget
public import PowerGap.LocalExponent

/-! The word probes and the restoring step cost only powers of the logarithm. -/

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

variable {u t d : ℕ}
set_option exponentiation.threshold 25000000

theorem order_kernel_cost (big : 6000001 ≤ u) (dim : d ≤ u^3000001) (j₀ : j ≤ u) :
    let L := 2^(112*d)*2^(u^3000004)
    let base := 2^(u^3000007)
    L^j*L ≤ base ∧ base^j*L < 2^(u^3000010) := by
  have up : 1 < u := by omega
  have a : 112*d ≤ u^3000004 := by
    exact (Nat.mul_le_mul (by omega : 112 ≤ u) dim).trans
      ((pow_succ' u 3000001).symm.trans_le (Nat.pow_le_pow_right up.le (by decide)))
  have b (i : ℕ) : u^i+u^i < u^(i+1) := by
    rw [← two_mul,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have top : 112*d+u^3000004 ≤ u^3000005 := (Nat.add_le_add a le_rfl).trans (b 3000004).le
  have v (k : ℕ) : u^k*j ≤ u^(k+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ j₀
  dsimp only
  rw [← pow_add,← pow_mul,← pow_add,← pow_mul,← pow_add]
  constructor
  · refine Nat.pow_le_pow_right (by decide) ?_
    have r := (Nat.mul_le_mul_right j top).trans (v 3000005)
    have s := top.trans (Nat.pow_le_pow_right up.le (by decide : 3000005 ≤ 3000006))
    exact (Nat.add_le_add r s).trans (b 3000006).le
  · apply Nat.pow_lt_pow_right (by decide)
    exact ((Nat.add_le_add (v 3000007)
      (top.trans (Nat.pow_le_pow_right up.le (by decide : 3000005 ≤ 3000008)))).trans_lt
        (b 3000008)).trans_le (Nat.pow_le_pow_right up.le (by decide))

theorem order_kernel_probe (big : 6000001 ≤ t) (hi : n ≤ (2^t)^14350000) :
    4*(n^6130)^(t^4) ≤ 2^(t^8) := by
  have t₀ : 2 ≤ t^7 := (by omega : 2 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have x : 2*t^7 ≤ t^8 := (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans_eq
    (pow_succ' t 7).symm
  refine (Nat.mul_le_mul_left 4 (local_probe_size big hi)).trans ?_
  rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem kernel_budget [Nontrivial E] (one : 1 ∈ C) (sym : C⁻¹ = C)
    (big : 6000001 ≤ t) (lo : t^14350000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (sparse : SparseWords C l (invPower (u^3000001) 5) (2^(u^3000004)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5))
    (many : 2^(u^3000010) ≤ S.card) :
    KernelBudget C S l (2^(t^8)) (2^(u^3000007)) (invPower (u^3000001) 5) := by
  have tp : 0 < t := by omega
  have j₀ := (Nat.pow_le_pow_right tp (by decide : 4 ≤ 14350000)).trans lo
  have tu := (Nat.le_self_pow (by decide : 4 ≠ 0) t).trans j₀
  have ub := big.trans tu
  have un : u ≤ u^3000001 := Nat.le_self_pow (by decide) _
  have nb := ub.trans un
  have top := (Nat.pow_le_pow_left hi 3000001).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 3000001 ≤ 14350000))
  have w := order_kernel_probe big top
  have pr := probe_cost_scale (E := E) nb dim (j₀.trans un)
    (local_cost_gain big nb top) (by decide : 0+4 ≤ 990)
  rw [show invPower (u^3000001) 0 = 1 by simp [invPower,power]] at pr
  obtain ⟨a,b⟩ := order_kernel_cost ub dim j₀
  have g : 1 ≤ ((u^3000001)^6130)^(t^4) := one_le_pow₀ (one_le_pow₀ (one_le_pow₀ (by omega)))
  refine ⟨one,sym,(invPower_pos nb _).le,by omega,inside,sep,
    _,_,_,_,g,w,?_,pr,sparse,by positivity,a,b.trans_le many⟩
  rw [← two_mul]
  exact invPower_gain nb (by decide : 4 < 5) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
