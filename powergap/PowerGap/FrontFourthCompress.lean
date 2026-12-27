/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFourthProjection

/-! Scale and compress matrix approximants in Hilbert–Schmidt norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


theorem ApproxRank.rescale (h : ApproxRank W r δ) (p : 0 ≤ a) :
    ApproxRank (a • W) r (δ*a) := by
  obtain ⟨P,Z,rank,mem,n⟩ := h
  refine ⟨P,a • Z,rank,fun v => P.smul_mem a (mem v),?_⟩
  rw [← smul_sub,vec_smul,norm_smul,Real.norm_of_nonneg p,mul_comm]
  exact mul_le_mul_of_nonneg_right n p

theorem ApproxRank.shrink (h : ApproxRank W r δ) (l : ‖Z‖ ≤ 1) (g : ‖T‖ ≤ 1) :
    ApproxRank (Z*W*T) r δ := by
  obtain ⟨P,O,rank,mem,n⟩ := h
  refine ⟨P.map Z.toLinearMap,Z*O*T,(Submodule.finrank_map_le _ _).trans rank,
    fun v => Submodule.mem_map.mpr ⟨_,mem (T v),rfl⟩,?_⟩
  rw [← sub_mul,← mul_sub]
  exact (vec_right_contraction _ g).trans ((vec_left_contraction l _).trans n)

def squash (Q : Submodule ℝ E) : (E ⊗[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun x := Q.starProjection * mat x * Q.starProjection
  map_add' _ _ := by rw [map_add,mul_add,add_mul]
  map_smul' _ _ := by rw [map_smul,mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

theorem rank_all {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)}
    (h : ∀ x ∈ D, ‖x‖ ≤ 1 → ApproxRank (f x) r δ) (y : F) (hy : y ∈ D) :
    ApproxRank (f y) r (δ*‖y‖) := by
  have p : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases e : ‖y‖ = 0
    · simp [e]
    rw [inv_mul_cancel₀ e]
  have q := (h _ (D.smul_mem ‖y‖⁻¹ hy) p).rescale (norm_nonneg y)
  rw [← map_smul] at q
  by_cases e : y = 0
  · simpa only [e,smul_zero] using q
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr e)] at q


end Front
end BGT.Gap.Power.Rotations
