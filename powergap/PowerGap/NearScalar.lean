/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FactorPrice

/-! For an almost maximal scalar trace, subtract its exact scalar projection. The trace of the Gram matrix of the remainder pays for two short rectangular factors. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {t i h : ℕ} {big : 6000001 ≤ t}

def deviation (J : E →L[ℝ] E) (V : Rot E) := op V - scaleMatrix J (ctau J (op V))

theorem scale_difference (h : J = 0 ∨ Imaginary J) (z w : ℂ) :
    ‖scaleMatrix J z-scaleMatrix J w‖ ≤ ‖z-w‖ := by
  have x : scaleMatrix J z-scaleMatrix J w = scaleMatrix J (z-w) := by
    simp only [scaleMatrix,Complex.sub_re,Complex.sub_im,sub_smul]
    abel
  rw [x]
  exact scale_bound h _

theorem deviation_norm (s : ScalarList J K) (V : Rot E) :
    ‖deviation J V‖ ≤ 2 := by
  have a := (scale_bound (scalar_cases s).1 _).trans (ctau_small s (norm_op V))
  exact (norm_sub_le _ _).trans ((add_le_add (norm_op V) a).trans_eq (by norm_num))

theorem rank_room {u : ℕ} (big : 6000001 ≤ t) :
    power t (1619989+u) * (2*invPower t u) ≤ power t 1619994 * (1/100000)^2 := by
  rw [mul_left_comm,show power t (1619989+u) * invPower t u = power t 1619989 by
    rw [invPower,← div_eq_mul_inv,div_eq_iff (power_pos big _).ne',power_mul]]
  have a := power_gain big (by decide : 1619989 < 1619990) (by norm_num : (200000:ℝ) ≤ 6000001)
  have b := power_gain big (by decide : 1619990 < 1619994) (by norm_num : (100000:ℝ) ≤ 6000001)
  linarith only [a,b]

variable [Nontrivial E]

theorem deviation_square (s : ScalarList J K) (V : Rot E) :
    ‖frame (deviation J V)‖^2 = 1 - (bias J V)^2 := by
  rw [deviation,frame_sub,norm_sub_sq_real,frame_unit,real_inner_comm,frame_inner,trace_pairing,
    frame_square,ctau_conj_mul (scalar_cases s).1,map_smul,smul_eq_mul,tau_one,bias]
  ring

theorem deviation_trace {u : ℕ} (big : 6000001 ≤ t) (d : finrank ℝ E ≤ t^(1619989+u))
    (s : ScalarList J K) (v : 1-bias J V ≤ invPower t u) :
    realTr (adjoint (deviation J V)*deviation J V) ≤
      power t 1619994 * (1/100000)^2 := by
  rw [← vec_square,vec_scale,deviation_square s]
  have a : dR E ≤ power t (1619989+u) := by unfold dR power; exact_mod_cast d
  have b : 1-bias J V ^2 ≤ 2*invPower t u := by
    linarith only [v,sq_nonneg (1-bias J V)]
  exact (mul_le_mul_of_nonneg_left b (dR_nonneg E)).trans
    ((mul_le_mul_of_nonneg_right a (mul_nonneg (by norm_num) (invPower_pos big _).le)).trans
      (rank_room big))

end Sketch
end BGT.Gap.Power.Rotations
