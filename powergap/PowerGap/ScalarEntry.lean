/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceExpand

/-! Control each coordinate of a product of traced matrices before perturbing its scalar factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem unit_entry (s : ScalarList J K) (c : Commute J M) (j : Fin 4) :
    |tau (adjoint (units4 J K j)*M)| ≤ ‖ctau J M‖ := by
  obtain ⟨h,w⟩ := missing_terms s c.eq
  fin_cases j
  · change |tau (adjoint 1*M)| ≤ _
    rw [adj_id,one_mul]
    exact Complex.abs_re_le_norm (ctau J M)
  · exact Complex.abs_im_le_norm (ctau J M)
  · change |tau (adjoint K*M)| ≤ _
    rw [h,abs_zero]
    exact norm_nonneg _
  change |tau (adjoint (J*K)*M)| ≤ _
  rw [w,abs_zero]
  exact norm_nonneg _

theorem unit_raw (s : ScalarList J K) (c : Commute J M) (j : Fin 4) :
    |tau (units4 J K j*M)| ≤ ‖ctau J M‖ := by
  have a := unit_entry s c j
  by_cases h : j = 0
  · subst j
    simpa only [units4,Matrix.cons_val_zero,adj_id] using a
  rwa [unit_skew s j h,neg_mul,map_neg,abs_neg] at a

theorem unit_action (s : ScalarList J K) {i : Fin 4} (lo : i = 0 ∨ i = 1)
    (M : E →L[ℝ] E) :
    ‖ctau J (adjoint (units4 J K i)*M)‖ ≤ ‖ctau J M‖ := by
  rcases lo with rfl|rfl
  · simp [units4,adj_id]
  change ‖ctau J (adjoint J*M)‖ ≤ _
  rw [scalar_skew (scalar_cases s).1,neg_mul]
  rcases (scalar_cases s).1 with hj|hj
  · simp [hj,ctau_zero]
  have neg : ctau J (-(J*M)) = -ctau J (J*M) := by
    apply Complex.ext <;> simp [ctau]
  rw [neg,norm_neg,ctau_imaginary hj,norm_mul,Complex.norm_I,one_mul]

theorem comm_unit (s : ScalarList J K) {i : Fin 4} (lo : i = 0 ∨ i = 1) :
    Commute J (adjoint (units4 J K i)) := by
  rcases lo with rfl|rfl
  · simp [units4,adj_id]
  change Commute J (adjoint J)
  rw [scalar_skew (scalar_cases s).1]
  exact (Commute.refl _).neg_right

theorem mixed_entry (s : ScalarList J K) (c : Commute J B) (e : Commute J D)
    {i : Fin 4} (lo : i = 0 ∨ i = 1) (j : Fin 4) :
    |tau (adjoint (units4 J K i)*B*units4 J K j*D)| ≤ ‖ctau J (B*D)‖ := by
  let T := adjoint (units4 J K i)*B
  have b : Commute J T := (comm_unit s lo).mul_right c
  have h := unit_raw s (e.mul_right b) j
  rw [← ctau_cycle b.eq (scalar_skew (scalar_cases s).1)] at h
  change |tau (T*units4 J K j*D)| ≤ _
  rw [mul_assoc T (units4 J K j),tau_comm T, mul_assoc (units4 J K j)]
  unfold T at h
  rw [mul_assoc (adjoint _) B D] at h
  exact h.trans (unit_action s lo _)

end Sketch
end BGT.Gap.Power.Rotations
