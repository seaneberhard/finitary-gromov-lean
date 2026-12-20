/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ColumnControl

/-! An operator-norm tube around a subspace gives a mean-square bound for the normalized vectors of the conjugated displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E} {i h : ℕ} {big : 6000001 ≤ t}

def asTensor : (E →L[ℝ] E) →ₗ[ℝ] E ⊗[ℝ] E where
  toFun := vec
  map_add' x y := mat_injective (by rw [mat_vec,map_add,mat_vec,mat_vec])
  map_smul' c x := mat_injective (by simp only [mat_vec,map_smul,RingHom.id_apply])

theorem span_residual (h : ∀ z ∈ law.atoms, ∃ D ∈ H, ‖act z.2⁻¹ B - D‖ ≤ ε) :
    ∃ T : Submodule ℝ (E ⊗[ℝ] E), finrank ℝ T ≤ finrank ℝ H ∧
      residualAd law T (frame B) ≤ ε^2 := by
  let T := H.map asTensor
  refine ⟨T,finrank_map_le _ _,?_⟩
  refine le_trans ?_ (law.mean_const (ε^2)).le
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (law.pos _ hi)
  obtain ⟨D,d,m⟩ := h _ hi
  have u : frame D ∈ T := T.smul_mem _ (show vec D ∈ T from ⟨D,d,rfl⟩)
  have v : Tᗮ.starProjection (frame D) = 0 := by
    rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
    exact u
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [ad_frame,← sub_zero (Tᗮ.starProjection _),← v,← map_sub,← frame_sub]
  exact (Tᗮ.norm_starProjection_apply_le _).trans ((frame_small _).trans m)

omit [FiniteDimensional ℝ E] in
theorem act_displacement (V U : Rot E) :
    act V (offset U) = offset (V*U*V⁻¹) := by
  rw [act,offset,offset,map_mul op,map_mul op,mul_sub,mul_one,sub_mul,
    ← map_mul op (V) (V⁻¹),mul_inv_cancel,map_one]

omit [FiniteDimensional ℝ E] in
theorem act_invariant_norm (V : Rot E) (A : E →L[ℝ] E) : ‖act V A‖ = ‖A‖ := by
  have h := act_isometry V A 0
  simpa [act] using h

omit [FiniteDimensional ℝ E] in
theorem rescale_tube (p : 0 < ‖A‖) (v : ∃ D ∈ H, ‖act V A-D‖ ≤ ε*‖A‖) :
    ∃ D ∈ H, ‖act V (‖A‖⁻¹ • A) - D‖ ≤ ε := by
  obtain ⟨D,d,m⟩ := v
  refine ⟨_,H.smul_mem ‖A‖⁻¹ d,?_⟩
  rw [act,mul_smul_comm,smul_mul_assoc,← smul_sub,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr p.le),inv_mul_le_iff₀ p,mul_comm]
  exact m

variable {x y : E} [Nontrivial E]

theorem entry_scale (p : 0 < ‖A‖) (u : 0 ≤ r)
    (h : ⟪mat (frame (‖A‖⁻¹ • A)) x,y⟫^2 ≤ r^2) :
    |⟪A x,y⟫| ≤ (√(dR E)*r)*‖A‖ := by
  have a := le_of_sq_le_sq ((sq_abs _).le.trans h) u
  rw [frame,map_smul,mat_vec,smul_apply,smul_apply,real_inner_smul_left,
    real_inner_smul_left,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr (sqrt_pos_of_pos dR_pos)),
    abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ (sqrt_pos_of_pos dR_pos),
    inv_mul_le_iff₀ p,mul_comm ‖A‖] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations
