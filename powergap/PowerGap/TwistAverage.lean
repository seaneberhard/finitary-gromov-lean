/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarDeviation

/-! Cesàro averaging of twisted powers gives a sharp inverse-length error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

def twistAverage (X : E →L[ℝ] E) (H : ℕ) := (H:ℝ)⁻¹ • ∑ i ∈ range H, X^i

omit [FiniteDimensional ℝ E] in
theorem twist_error (X : E →L[ℝ] E) (H : ℕ) (le : ‖X‖ ≤ 1) :
    ‖(X-1)*twistAverage X H‖ ≤ 2/H := by
  rw [twistAverage,mul_smul_comm,mul_geom_sum,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)⁻¹),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have n : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  have h : ‖X^H‖ ≤ 1 := by
    induction H with
    | zero => rw [pow_zero]; exact n
    | succ i ih =>
      rw [pow_succ]; exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) le).trans ih)
  exact (norm_sub_le _ _).trans ((add_le_add h n).trans_eq (by norm_num))

theorem frame_sum_bound (f : ℕ → E →L[ℝ] E) (H : ℕ) (b : ℝ)
    (h : ∀ j < H, ‖frame (f j)‖ ≤ b) :
    ‖frame (∑ j ∈ range H, f j)‖ ≤ H*b := by
  induction H with
  | zero =>
    have z : frame (0:E →L[ℝ] E) = 0 := by
      simpa only [sub_self] using frame_sub (0:E →L[ℝ] E) 0
    simp [z]
  | succ H ih =>
    have e (X Y : E →L[ℝ] E) : frame (X+Y) = frame X+frame Y := by
      rw [frame,vec_add,smul_add]; rfl
    rw [sum_range_succ,e,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (ih (fun j hj => h j (by omega))) (h H (by omega)))

theorem twist_close (X : E →L[ℝ] E) (pos : 0 < H) (b : ℝ)
    (h : ∀ j < H, ‖frame (X^j - 1)‖ ≤ b) :
    ‖frame (twistAverage X H-1)‖ ≤ b := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast pos
  have q := frame_sum_bound (fun i => X^i-1) H b h
  have a : twistAverage X H - 1 = (H:ℝ)⁻¹ • ∑ i ∈ range H, (X^i-1) := by
    rw [twistAverage,sum_sub_distrib,sum_const,card_range,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hp.ne']
  rw [a,frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)⁻¹),inv_mul_le_iff₀ hp]
  exact q

end Sketch
end BGT.Gap.Power.Rotations
