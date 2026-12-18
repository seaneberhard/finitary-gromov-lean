/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PhaseCluster
public import PowerGap.JointCluster

/-! Either a relative letter has controlled first and second traces, or a word of length two has bias separated from both zero and one. -/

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

set_option exponentiation.threshold 1600000
variable {t n d : ℕ}

variable [DecidableEq (Rot E)] {D : Finset (Rot E)}
  {i h q : ℕ} {big : 600001 ≤ t} {I : Type} [Finite I]
  {s₀ : Finset I} {R : I → Rot E} {law : Law E} {Q : Submodule ℝ E}

def TraceStart (t : ℕ) (J : E →L[ℝ] E) (D : Finset (Rot E)) : Prop :=
  (∃ V ∈ D^2, 1/100 < bias J V ∧ invPower t 24000 ≤ 1-bias J V) ∨
  ∃ V ∈ D, invPower t 9386 ≤ |tau (op V)| ∧ TwoTraces J V

theorem near_or_low (one : 1 ∈ D) (bad : ¬ TraceStart t J D)
    (v : V ∈ D) (hi : invPower t 9386 ≤ |tau (op V)|) :
    1-bias J V ≤ invPower t 24000 ∨
      bias J V ≤ 1/100 ∧ 1-bias J (V*V) ≤ invPower t 24000 := by
  by_cases h : bias J V ≤ 1/100
  · refine Or.inr ⟨h,?_⟩
    by_contra! l
    have y : 1/100 < bias J (V*V) := by
      by_contra! z
      refine bad (Or.inr ⟨V,v,hi,by linarith only [h],?_⟩)
      rw [traces,sq]
      exact z.trans (by norm_num)
    exact bad (Or.inl ⟨V*V,by rw [sq]; exact mul_mem_mul v v,y,l.le⟩)
  refine Or.inl (le_of_not_gt fun l => bad (Or.inl ⟨V,?_,lt_of_not_ge h,l.le⟩))
  rw [sq]
  simpa using mul_mem_mul v one

theorem phase_bad [Nontrivial E] (big : 600001 ≤ t) (p : ScalarList J K) (one : 1 ∈ D)
    (bad : ¬ TraceStart t J D) (v : V ∈ D) (hi : invPower t 9386 ≤ |tau (op V)|) :
    PhaseClose J V (invPower t 12000) := by
  have r := near_or_low one bad v hi
  apply phase_close p (invPower_pos big _).le
  rw [sq,invPower_mul]
  exact r.imp_right And.right

theorem phase_decides [Nontrivial E] (big : 600001 ≤ t) (p : ScalarList J K) (one : 1 ∈ D)
    (bad : ¬ TraceStart t J D) (c : Commute J (op U)) (d : Commute J (op V))
    (u : PhaseClose J U (invPower t 12000)) (v : PhaseClose J V (invPower t 12000))
    (e : ‖rotTrace J (V*V)-rotTrace J (U*U)‖ ≤ invPower t 12000)
    (mem : U⁻¹*V ∈ D)
    (lo : invPower t 9386 ≤ |tau (op (U⁻¹*V))|)
    (det : invPower t 601^finrank ℝ E < ⟪blade U,blade V⟫^2) :
    1-bias J (U⁻¹*V) ≤ invPower t 24000 := by
  rcases near_or_low one bad mem lo with a | a
  · exact a
  refine (det.not_ge (phase_excluded p c d u v (phase_bad big p one bad mem lo) e
    ((invPower_pos big _).trans_le lo) ((real_le_bias J _).trans (a.1.trans (by norm_num)))
    (invPower_pos big _) ((invPower_tiny big (by decide)).trans (by norm_num)) ?_)).elim
  exact (phase_slack big (by decide : (600+1)*4+(9382+4) < 12000)).trans
    (mul_le_mul_of_nonneg_left lo (pow_nonneg (invPower_pos big _).le _))

end Sketch
end BGT.Gap.Power.Rotations
