/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FirstAscent
public import PowerGap.RestartBudget
public import PowerGap.OpeningSafe

/-! The first ascent uses the common signed trace of all conjugates and a smaller number of steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

omit [DecidableEq (Rot E)] in
theorem common_trace [Nontrivial E] (h : a.Nonempty)
    (s : ∀ X ∈ a, tau (op X) = r) (p : 0 ≤ ε) (hi : ε ≤ |r|) :
    ε^2 ≤ meanScore a := by
  have eq : tau (rotMean a) = r := by
    rw [← mean_trace]
    calc
      _ = 𝔼 _ ∈ a, r := expect_congr rfl s
      _ = _ := expect_const h _
  have f := inner_estimate (frame (rotMean a)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul,eq] at f
  exact pow_le_pow_left₀ p (hi.trans f) _

theorem opening_fee {v : ℕ} (top : v ≤ 44265) (e : ℕ) :
    (openGain e v+42)*800 ≤ (openGain e v+155)*799 := by have := openIndex_range e; unfold openGain; omega

theorem opening_budget (big : 600001 ≤ t) {d v : ℕ} (base : t^211498 ≤ d)
    (low : openIndex e+2 ≤ v) (top : v ≤ 44265) (small : n ≤ rounds t (openGain e v)) :
    charges t (2*(d*t^(openPrice e v))) n+20*d ≤ d*t^211300 := by
  have dp := (pow_pos (by omega : 0 < t) _).trans_le base
  have := openIndex_range e
  exact charge_budget big dp (by unfold openPrice; omega)
    (by unfold openPrice openGain; omega) small (opening_fee top e)

theorem opening_cost (big : 600001 ≤ t) {d v : ℕ} (base : t^211498 ≤ d)
    (low : openIndex e+2 ≤ v) (top : v ≤ 44265) (small : n ≤ rounds t (openGain e v)) :
    charges t (2*(d*t^(openPrice e v))) n+1 ≤ d*t^211300 := by
  have p : 0 < d := (pow_pos (by omega : 0 < t) _).trans_le base
  exact (Nat.add_le_add_left (by omega : 1 ≤ 20*d) _).trans (opening_budget big base low top small)

end Sketch
end BGT.Gap.Power.Rotations
