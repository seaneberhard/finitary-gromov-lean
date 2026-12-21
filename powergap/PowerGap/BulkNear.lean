/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkEnergy

/-! Two nearby phases give nearby values of the truncated sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem compare_power (a : ‖z‖ ≤ 1) (b : ‖w‖ ≤ 1) (i : ℕ) :
    ‖z^i-w^i‖ ≤ (i:ℝ)*‖z-w‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show z^(i+1)-w^(i+1) = (z^i-w^i)*z+w^i*(z-w) by rw [pow_succ,pow_succ]; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) a).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) b))

theorem compare_lens (a : ‖z‖ ≤ 1) (b : ‖w‖ ≤ 1) (l : m ≤ N) :
    |lens m z - lens m w| ≤ (N:ℝ)^2*‖z-w‖ := by
  rw [lens,lens,add_sub_add_left_eq_sub,← Complex.sub_re,← sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have q (j : ℕ) (hj : j ∈ range m) : ‖z^(j+1)-w^(j+1)‖ ≤ (N:ℝ)*‖z-w‖ :=
    (compare_power a b _).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_trans (mem_range.mp hj : j+1 ≤ m) l)) (norm_nonneg _))
  refine (sum_le_sum q).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (by positivity)

theorem lens_close {c : ℂ} (a : ‖z‖ = 1) (b : ‖w‖ = 1)
    (f : ‖c‖ ≤ 1) (l : m ≤ N) (near : (N:ℝ)^2*‖z-w‖ ≤ ε) :
    lens m (z*c) ≤ lens m (w*c) + ε := by
  have h := compare_lens (z := z*c) (w := w*c)
    (by rw [norm_mul,a,one_mul];exact f) (by rw [norm_mul,b,one_mul];exact f) l
  rw [← sub_mul,norm_mul] at h
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) f)
      (sq_nonneg _)).trans near)))

end BGT.Gap.Power.Rotations.Sketch.Bulk
