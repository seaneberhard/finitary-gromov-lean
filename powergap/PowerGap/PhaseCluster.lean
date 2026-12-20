/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarDeviation

/-! Concentrating the squared traces in one small disk forces relative traces to be almost real. A large remaining trace then fixes the phase of its square. -/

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

set_option exponentiation.threshold 25000000
variable {t n d : ℕ}

theorem pair_aligned (p : ScalarList J K) (c : Commute J (op U)) (d : Commute J (op V))
    (u : PhaseClose J U ε) (v : PhaseClose J V ε)
    (e : ‖rotTrace J (V*V)-rotTrace J (U*U)‖ ≤ ε) :
    ‖rotTrace J (U⁻¹*V) - conj (rotTrace J (U⁻¹*V))‖ ≤ 13*ε := by
  let W := U⁻¹*V⁻¹
  have a := u W
  have b := v W
  have r : rotTrace J (U*U*W) = conj (rotTrace J (U⁻¹*V)) := by
    rw [← rotTrace_inv p,mul_inv_rev,inv_inv,← rotTrace_cycle p c]
    congr 1
    unfold W
    group
  have s : rotTrace J (V*V*W) = rotTrace J (U⁻¹*V) := by
    rw [mul_assoc,rotTrace_cycle p d,← rotTrace_cycle p d U⁻¹]
    congr 1
    unfold W
    group
  rw [r] at a
  rw [s] at b
  have z : ‖rotTrace J (V*V)*rotTrace J W-rotTrace J (U*U)*rotTrace J W‖ ≤ ε := by
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (rotTrace_bound p W)).trans e
  rw [norm_sub_rev] at a
  have m := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add z a)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add b m).trans_eq (by ring))

theorem pair_real (p : ScalarList J K) (v : PhaseClose J V ε)
    (e : ‖rotTrace J V - conj (rotTrace J V)‖ ≤ 13*ε) :
    (1-tau (op (V*V)))*|tau (op V)| ≤ 19*ε := by
  have w := v V⁻¹
  rw [mul_assoc,mul_inv_cancel,mul_one,rotTrace_inv p] at w
  have r : ‖rotTrace J (V*V)*conj (rotTrace J V)-rotTrace J (V*V)*rotTrace J V‖ ≤
      13*ε := by
    rw [← mul_sub,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rotTrace_bound p _)).trans e
  have l := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add w r)
  rw [← one_sub_mul,norm_mul] at l
  have t : 1-tau (op (V*V)) ≤ ‖1-rotTrace J (V*V)‖ := by
    simpa only [rotTrace,Complex.sub_re,Complex.one_re,ctau_re] using
      Complex.re_le_norm (1-rotTrace J (V*V))
  exact (mul_le_mul t (Complex.abs_re_le_norm (rotTrace J V)) (abs_nonneg _) (norm_nonneg _)).trans
    (l.trans_eq (by ring))

theorem phase_excluded [Nontrivial E] (p : ScalarList J K) (c : Commute J (op U)) (d : Commute J (op V))
    (u : PhaseClose J U ε) (v : PhaseClose J V ε) (w : PhaseClose J (U⁻¹*V) ε)
    (e : ‖rotTrace J (V*V)-rotTrace J (U*U)‖ ≤ ε)
    (lo : 0 < |tau (op (U⁻¹*V))|) (hi : tau (op (U⁻¹*V)) ≤ 1/5)
    (s0 : 0 < s) (s1 : s ≤ 1) (cost : 19*ε ≤ s^4*|tau (op (U⁻¹*V))|) :
    ⟪blade U,blade V⟫^2 ≤ s^finrank ℝ E := by
  have l := pair_real p w (pair_aligned p c d u v e)
  rw [blade_inner]
  exact graph_decay s0 s1 hi (le_of_mul_le_mul_right (l.trans cost) lo)

theorem phase_slack (big : 6000001 ≤ t) {a i z : ℕ} (h : (z+1)*4+(i+4) < a) :
    19*invPower t a ≤ invPower t (z+1)^4*invPower t (i+4) := by
  have e : invPower t (z+1)^4 = invPower t ((z+1)*4) := by
    rw [invPower,invPower,inv_pow,power,power,pow_mul]
    push_cast
    rfl
  rw [e,invPower_mul]
  exact invPower_gain big h (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
