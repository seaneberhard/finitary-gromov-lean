/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Marginal

/-! Two-slot reduction of a nearly fixed harmonic tensor. All remaining slots are bundled into an arbitrary real Hilbert space with its own orthogonal action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open TensorProduct ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  {v w : E ⊗[ℝ] F}

theorem marginal_lip (x : ‖v‖ ≤ 1) (y : ‖w‖ ≤ 1) :
    ‖marginal v-marginal w‖ ≤ 2*‖v-w‖ := by
  have d : ‖mat v-mat w‖ ≤ ‖v-w‖ := by rw [← map_sub]; exact mat_op _
  have eq : marginal v - marginal w =
      (mat v-mat w).comp (adjoint (mat v)) + (mat w).comp (adjoint (mat v - mat w)) := by
    rw [map_sub,sub_comp,comp_sub]
    unfold marginal
    abel
  rw [eq,two_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((opNorm_comp_le _ _).trans ?_) ((opNorm_comp_le _ _).trans ?_)
  · rw [adjoint.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mat_op _).trans x)).trans d
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mat_op _).trans y)).trans d

theorem marginal_comm (x : ‖v‖ ≤ 1) (U : Rot E) (V : Rot F) :
    commError (marginal v) U ≤ 2*‖v-congrIsometry U V v‖ := by
  rw [commError_as_conjugate]
  change ‖marginal v - act U (marginal v)‖ ≤ _
  rw [← marginal_move U V]
  exact marginal_lip x (((congrIsometry U V).norm_map _).le.trans x)

theorem mat_slice_le (u : E ⊗[ℝ] F ⊗[ℝ] G) {z : G} (p : ‖z‖ ≤ 1) :
    ‖mat (mat u z)‖ ≤ ‖mat (assocIsometry ℝ E F G u)‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro y
  rw [mat_slice]
  refine ((mat _).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_tmul]
  exact mul_le_of_le_one_right (norm_nonneg _) p

set_option exponentiation.threshold 1200000

variable {t i h : ℕ} {big : 600001 ≤ t}
  {I : Type} [Finite I] [DecidableEq (Rot E)] {s : Finset I} {B : I → Rot E}
  {J K : E →L[ℝ] E} {T : E ⊗[ℝ] E ⊗[ℝ] F}

theorem Ready.flat_pair (a : Ready big i h s B J K) (norm : ‖T‖ ≤ 1)
    (fixed : ∀ U ∈ relatives s B, ∃ W : Rot F,
      2*‖T-congrIsometry (congrIsometry U U) W T‖ ≤ scalarTrack t i h*tower t 55600)
    (flat : (finrank ℝ E:ℝ)*‖marginal (assocIsometry ℝ E E F T)‖ ≤ 10)
    (kill : ∀ z, PairHarmonic J K (mat T z)) :
    ‖marginal T‖ ≤ 2*threshold t := by
  apply a.pair_bound (marginal_cov norm)
  · intro U hu
    obtain ⟨W,c⟩ := fixed U hu
    exact (marginal_comm norm _ W).trans c
  intro y n
  have b := (mat_op _).trans norm
  have q : ‖adjoint (mat T) y‖ ≤ 1 :=
    ((adjoint (mat T)).le_opNorm _).trans (by rw [adjoint.norm_map,n,mul_one]; exact b)
  refine ⟨((mat T).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) q).trans b),
    kill _,?_⟩
  rw [marginal_norm] at flat
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (mat_slice_le T q) 2) (by positivity)).trans flat

end BGT.Gap.Power.Rotations
