/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FirstPowers

/-! The two orders for a group commutator. The initial column is the sequence of power traces or its complex conjugate. -/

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

def traces (J : E →L[ℝ] E) (V : Rot E) (m : ℕ) := ctau J ((op V)^m)

def bias (J : E →L[ℝ] E) (V : Rot E) := ‖ctau J (op V)‖

def startGrid (J : E →L[ℝ] E) (V U : Rot E) :=
  momentsOf J (op V) (spun (adjoint (op V)) U)

def endGrid (J : E →L[ℝ] E) (V U : Rot E) :=
  momentsOf J (spun (adjoint (op V)) U) (op V)

theorem traces_first (J : E →L[ℝ] E) (V : Rot E) : traces J V 1 = ctau J (op V) := by
  rw [traces,pow_one]

theorem start_row (J : E →L[ℝ] E) (V U : Rot E) (m : ℕ) :
    startGrid J V U 0 m = traces J ⁅V,U⁆ m := by
  rw [startGrid,moments_zero,spun,adj_op_inv,adj_op_inv,traces,commutatorElement_def,
    map_mul,map_mul,map_mul,mul_assoc,mul_assoc,mul_assoc]

theorem start_col (J : E →L[ℝ] E) (V U : Rot E) (m : ℕ) :
    startGrid J V U m 0 = traces J V m := moments_base _ _ _ _

theorem end_col (s : ScalarList J K) (u : Commute J (op U)) (V : Rot E) (m : ℕ) :
    endGrid J V U m 0 = conj (traces J V m) := by
  have h := scalar_skew (scalar_cases s).1
  rw [endGrid,moments_base,← spun_pow,ctau_spin u.eq h,traces,← ctau_adj h,
    adj_op_inv,← map_pow,← map_pow,adj_op_inv,inv_pow]

theorem end_col_norm (s : ScalarList J K) (u : Commute J (op U)) (V : Rot E) (m : ℕ) :
    ‖endGrid J V U m 0‖ = ‖traces J V m‖ := by rw [end_col s u,Complex.norm_conj]

theorem start_bound (s : ScalarList J K) (V U : Rot E) (m k : ℕ) :
    ‖startGrid J V U m k‖ ≤ 1 :=
  moments_bound s (norm_op V) (spun_small (by rw [adj_op_inv]; exact norm_op _) U) _ _

theorem end_bound (s : ScalarList J K) (V U : Rot E) (m k : ℕ) :
    ‖endGrid J V U m k‖ ≤ 1 :=
  moments_bound s (spun_small (by rw [adj_op_inv]; exact norm_op _) U) (norm_op V) _ _

variable [Nontrivial E]

theorem start_init (s : ScalarList J K) (V U : Rot E) : startGrid J V U 0 0 = 1 := by
  rw [start_col,traces,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]

theorem end_init (s : ScalarList J K) (V U : Rot E) : endGrid J V U 0 0 = 1 := by
  rw [endGrid,moments_base,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]

end Sketch
end BGT.Gap.Power.Rotations
