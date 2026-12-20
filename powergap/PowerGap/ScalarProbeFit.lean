/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeParts

/-! Bound the size of the scalar in a symmetric median cut by using its nearly full-dimensional support. This gives uniform Hilbert–Schmidt control of the low-rank error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Y Z D X : F →L[ℝ] F} {Q T : Submodule ℝ F}
  {t k r : ℕ} {big : 6000001 ≤ t} {s ε : ℝ}
  {I : Type} {u : Finset I} {B : I → Rot F}

theorem probe_room (big : 6000001 ≤ t) {d : ℕ} (dim : t^293598 ≤ d) :
    4*(2*t^280668) ≤ d := by
  have p : 0 < t := by omega
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans
    ((pow_succ' t 280668).symm.le.trans ((Nat.pow_le_pow_right p (by decide)).trans dim))

theorem probe_vec_tiny (big : 6000001 ≤ t) (dim : finrank ℝ F ≤ t^300000)
    (p : ‖X‖ ≤ invPower t 300000) : ‖vec X‖ ≤ 1 := by
  have d : (finrank ℝ F:ℝ) ≤ power t 300000 := Nat.cast_le.mpr dim
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  refine (vec_bound X).trans ((mul_le_mul d (pow_le_pow_left₀ (norm_nonneg _) p _)
    (sq_nonneg _) (power_pos big _).le).trans ?_)
  rw [invPower_pow]
  exact (power_inv_bound big (by decide : 300000+0 ≤ 300000*2)).trans (invPower_one big _)

theorem probe_vec_cut (big : 6000001 ≤ t) (dim : finrank ℝ F ≤ t^300000)
    (p : ‖vec D‖ ≤ 1) (e : ‖D-X-Y‖ ≤ invPower t 300000) :
    ‖vec (Y+X)‖ ≤ 2 := by
  have u := probe_vec_tiny big dim e
  have h : vec (Y+X) = vec D-vec (D-X-Y) := by
    rw [vec_add,vec_sub,vec_sub]
    abel
  rw [h]
  exact (norm_sub_le _ _).trans (by linarith only [p,u])

theorem scalar_small_hs (big : 6000001 ≤ t) (rank : t^293598 ≤ finrank ℝ F)
    (m : ‖vec (s • (1:F →L[ℝ] F))‖ ≤ 6) : |s| ≤ invPower t 146797 := by
  have d : power t 293598 ≤ (finrank ℝ F:ℝ) := Nat.cast_le.mpr rank
  have p := (power_pos big _).trans_le d
  have y := pow_le_pow_left₀ (norm_nonneg _) m 2
  rw [vec_smul,norm_smul,Real.norm_eq_abs,mul_pow,vec_id_sq] at y
  apply le_of_sq_le_sq _ (invPower_pos big _).le
  refine le_of_mul_le_mul_right (y.trans ?_) p
  rw [invPower_pow,invPower,mul_comm,← div_eq_mul_inv,le_div_iff₀ (power_pos big _)]
  exact (power_gain big (by decide) (by norm_num)).trans d

theorem probe_scalar_hs (big : 6000001 ≤ t) (rank : t^293598 ≤ finrank ℝ F)
    (dim : finrank ℝ F ≤ t^300000) (b : ‖vec X‖ ≤ 1)
    (e : RankError (X-s • 1) (2*t^280668) (invPower t 300000)) :
    ‖vec (s • (1:F →L[ℝ] F))‖ ≤ 6 ∧ |s| ≤ invPower t 146797 := by
  obtain ⟨P,Y,k,range,c⟩ := e
  have d := probe_room big rank
  have v := probe_vec_cut big dim b c
  have z := low_hs (scaled_one.smul s) range (by omega) v
  have a : ‖vec (s • (1:F →L[ℝ] F))‖ ≤ 6 := by
    rw [vec_add] at v
    have l := norm_sub_le (vec Y+vec (s • (1:F →L[ℝ] F))) (vec Y)
    rw [add_sub_cancel_left] at l
    linarith only [v,z,l]
  exact ⟨a,scalar_small_hs big rank a⟩

end Sketch
end BGT.Gap.Power.Rotations
