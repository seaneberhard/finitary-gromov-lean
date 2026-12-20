/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JoinedPowers
public import PowerGap.LoopTest

/-! Keep the coefficients common to all terms in the differentiated trace recurrence. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I : Type} [Fintype I] {V : I → I → Rot E} {A : I → I → Rot E → ℝ}
  {m n t : ℕ} {C D : ℝ} {u v : Rot E → ℝ}

open Submodule
variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P X Y Z B S : E →L[ℝ] E} {H : I → I → E →L[ℝ] E}
  {k : ℕ} {ε : ℝ} {law : Law E}

set_option exponentiation.threshold 25000000
variable [Nontrivial E]

theorem joined_loop_term (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (s : ‖S‖ ≤ 1) (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (i j : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*(i+j)+10) ((i+j+2:ℝ)*(4*ε))
      (fun U => loopTerm S B X (Sketch.spun Z U) i j) := by
  have a := (adjoint.norm_map _).le.trans s
  have c := mul_small b s
  have p := (joined_power_left h big dim x z a e l i).mul (joined_trace h big dim x z c l j) big
    (fun U => trace_small a (pow_small (mul_small (spun_small z U) x) i))
    (fun U => trace_small c (alt_small x (spun_small z U) j))
  have q := (joined_trace h big dim x z a l i).mul (joined_power_right h big dim x z c e l j) big
    (fun U => trace_small a (alt_small x (spun_small z U) i))
    (fun U => trace_small c (pow_small (mul_small x (spun_small z U)) j))
  exact (p.sub q big).weaken (by omega) (le_of_eq (by ring))

theorem joined_loop_weight (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (r : ∀ i, ‖R i‖ ≤ 1) (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (small : k+1 ≤ momentOrder t (finrank ℝ E)) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+12) ((k+1:ℝ)*(k+2)*16*ε)
      (fun U => loopSum R B X (Sketch.spun Z U) k) := by
  have d : (↑(range (k+1)).card:ℝ) ≤ tower t 4 := by
    rw [card_range]
    exact strong_dim big ((small.trans (moment_order_le big _)).trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
  have c : (↑(univ : Finset (Fin 4)).card:ℝ) ≤ tower t 4 := by
    simpa using four_cost big
  have p (i : ℕ) (hi : i ∈ range (k+1)) (j : Fin 4) (_ : j ∈ (univ : Finset (Fin 4))) :
      Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+10) ((k+2:ℝ)*(4*ε))
        (fun U => loopTerm (R j) B X (Sketch.spun Z U) i (k-i)) := by
    have u : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have a := joined_loop_term h big dim x z b (r j) e l i (k-i)
    rw [Nat.add_sub_of_le u,Nat.cast_sub u,add_sub_cancel] at a
    exact a
  have w := joined_sum (range (k+1)) (fun i hi => joined_sum univ (p i hi) c) d
  exact w.weaken le_rfl (le_of_eq (by simp only [card_range,card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring))

end Sketch
end BGT.Gap.Power.Rotations
