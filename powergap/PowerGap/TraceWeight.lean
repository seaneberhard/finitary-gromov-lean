/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeightedDerivative

/-! Differentiable weights built from normalized traces. The cost of one insertion is measured by its trace against contractions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

variable {ε η : ℝ}

section
omit [FiniteDimensional ℝ E]
theorem Weight.mul (p : Weight V t m C u) (q : Weight V t n D v) (big : 6000001 ≤ t)
    (a : ∀ U, |u U| ≤ 1) (b : ∀ U, |v U| ≤ 1) :
    Weight V t (m+n+1) (C+D) (fun U => u U*v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  refine ⟨_,h.mul k big,fun U => (abs_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b _)).trans (c _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (a _)).trans (d _)

theorem Weight.sub (p : Weight V t m C u) (q : Weight V t m D v) (big : 6000001 ≤ t) :
    Weight V t (m+1) (C+D) (fun U => u U-v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  exact ⟨_,h.sub k big,fun U => (abs_sub _ _).trans (add_le_add (c _) (d _))⟩

theorem weight_sum {I : Type} (a : Finset I) {x : I → Rot E → ℝ}
    (p : ∀ i ∈ a, Weight V t m C (x i)) (c : (a.card:ℝ) ≤ tower t 4) :
    Weight V t (m+1) (a.card*C) (fun U => ∑ i ∈ a, x i U) := by
  choose! w h b using p
  refine ⟨_,real_word_sum a h c,fun U => (abs_sum_le_sum_abs _ _).trans ?_⟩
  exact (sum_le_sum fun i hi => b i hi U).trans_eq (by simp)
end

variable [Nontrivial E]

theorem Tangent.power_right (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : Thin H ε) (k : ℕ) :
    Weight (h.cayley (stride t)) t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(X*Sketch.spun Z U)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (weight_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [← alt_power,← mul_assoc B X]
    exact (h.weight big dim x z (mul_small b x) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tau_reverse_succ (B X Y : E →L[ℝ] E) (k : ℕ) :
    tau (B*(Y*X)^(k+1)) = tau (X*B*altWord X Y k) := by
  rw [pow_succ,← mul_assoc,← mul_assoc,tau_comm _ X,alt_reverse]
  simp only [mul_assoc]

theorem Tangent.power_left (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : Thin H ε) (k : ℕ) :
    Weight (h.cayley (stride t)) t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(Sketch.spun Z U*X)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (weight_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [tau_reverse_succ]
    exact (h.weight big dim x z (mul_small x b) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

end Sketch
end BGT.Gap.Power.Rotations
