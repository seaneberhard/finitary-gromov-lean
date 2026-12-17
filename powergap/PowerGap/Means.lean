/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LawCost

/-! Almost invariance of the same finite average in every Hilbert space representation satisfying a modulus of continuity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped RealInnerProductSpace

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {law : Law E} {A : Finset (Rot E)} {X : Rot E} {ε ρ β δ : ℝ}

theorem Law.mean_const (law : Law E) (c : ℝ) : law.mean (fun _ => c) = c := by
  rw [mean,← sum_smul,law.total,one_smul]

theorem Law.mean_add (law : Law E) (f g : Rot E → ℝ) :
    law.mean (fun x => f x + g x) = law.mean f + law.mean g := by
  simp only [mean,smul_add,sum_add_distrib]

theorem Law.mean_le (law : Law E) {f : Rot E → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    law.mean f ≤ c := by
  refine le_trans ?_ (law.mean_const c).le
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _) (law.pos _ hi)

theorem Law.mean_inner (law : Law E) (f : Rot E → V) (v : V) :
    ⟪law.mean f,v⟫ = law.mean (fun x => ⟪f x,v⟫) := by
  simp only [mean,sum_inner,real_inner_smul_left,smul_eq_mul]

theorem Law.Compares.scalar (h : law.Compares A ρ ε β) (ep : 0 ≤ ε)
    (x : X ∈ A) {f : Rot E → ℝ} (small : ∀ U, |f U| ≤ 1)
    (move : ∀ U V, ‖op U-op V‖ ≤ ρ → f U - f V ≤ δ) (dp : 0 ≤ δ) :
    law.mean (fun U => f (X*U)) - law.mean f ≤ 2*ε+(1+ε)*δ+2*β := by
  have bounds U := abs_le.mp (small U)
  have a := h _ x (fun U => 1+f U) (fun U => (1+f U)+δ) 2
    (fun U => by linarith [bounds U]) (fun U => by linarith [bounds U])
    (fun U => by linarith [bounds U]) (fun U V hv => by linarith [move U V hv])
  rw [Law.mean_add,Law.mean_add,Law.mean_add,Law.mean_const,Law.mean_const] at a
  have b := mul_le_mul_of_nonneg_left (law.mean_le (fun U => (bounds U).2)) ep
  linarith

theorem norm_from_tests (v : V) {c : ℝ} (h : ∀ y : V, ‖y‖ ≤ 1 → ⟪v,y⟫ ≤ c) :
    ‖v‖ ≤ c := by
  by_cases eq : v = 0
  · simpa [eq] using h 0 (by simp)
  have p := norm_pos_iff.mpr eq
  have q := h (‖v‖⁻¹ • v) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ p.ne'])
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,
    inv_mul_cancel₀ p.ne',one_mul] at q
  exact q

theorem inner_estimate (v : V) {y : V} (bound : ‖y‖ ≤ 1) :
    |⟪v,y⟫| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) bound)

theorem Law.Compares.vector (h : law.Compares A ρ ε β) (ep : 0 ≤ ε)
    (x : X ∈ A) {f : Rot E → V} (small : ∀ U, ‖f U‖ ≤ 1)
    (move : ∀ U W, ‖op U-op W‖ ≤ ρ → ‖f U - f W‖ ≤ δ) (dp : 0 ≤ δ) :
    ‖law.mean (fun U => f (X*U)) - law.mean f‖ ≤ 2*ε+(1+ε)*δ+2*β := by
  apply norm_from_tests
  intro v hv
  rw [inner_sub_left,Law.mean_inner,Law.mean_inner]
  refine h.scalar ep x (f := fun U => ⟪f U,v⟫)
    (fun U => (inner_estimate _ hv).trans (small U)) ?_ dp
  intro U W c
  rw [← inner_sub_left]
  exact (le_abs_self _).trans ((inner_estimate _ hv).trans (move U W c))

theorem Law.Compares.fixed (h : law.Compares A ρ ε β) (ep : 0 ≤ ε)
    (x : X ∈ A) {f : Rot E → V} (small : ∀ U, ‖f U‖ ≤ 1)
    (move : ∀ U W, ‖op U-op W‖ ≤ ρ → ‖f U - f W‖ ≤ δ) (dp : 0 ≤ δ)
    (T : V →ₗ[ℝ] V) (covariant : ∀ U, T (f U) = f (X*U)) :
    ‖T (law.mean f) - law.mean f‖ ≤ 2*ε+(1+ε)*δ+2*β := by
  have eq : T (law.mean f) = law.mean (fun U => f (X*U)) := by
    simp only [Law.mean,map_sum,map_smul,covariant]
  rw [eq]
  exact h.vector ep x small move dp

end BGT.Gap.Power.Rotations
