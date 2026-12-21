/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkScattered
public import PowerGap.PlanePolar
public import PowerGap.ProbeBudget
public import PowerGap.PairBudget
public import PowerGap.BiasLoss

/-! The complementary polar correction and two independent dimension bounds. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

variable {Y₀ : Rot P} {t D κ L₀ i M : ℕ}

theorem other_polar (h : commError P.starProjection U ≤ ε) (q : ε < 1) :
    ∃ V : Rot Pᗮ, Shadows Pᗮ.subtypeₗᵢ U V (4*ε) := by
  have p := (commError_nonneg _ _).trans h
  have r : commError Pᗮ.starProjection U ≤ ε := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      commError,sub_mul,mul_sub,mul_one,one_mul,sub_sub_sub_cancel_left,norm_sub_rev]
    exact h
  obtain ⟨V,a⟩ := plane_polar r q
  exact ⟨V,shadows_relax a (by linarith only [p])⟩

theorem scales (big : 6000001 ≤ t) (bound : L₀ ≤ 1200000) (high : 3 ≤ κ) :
    power t (L₀+6)^2 * (4*(tower t κ)⁻¹) ≤ 1 ∧
      4096*power t (L₀+6)^4 * invPower t 2600000 ≤ power t L₀ ^ 2 := by
  constructor
  · rw [← mul_assoc,mul_comm _ (4:ℝ),power_pow,← div_eq_mul_inv,
      div_le_iff₀ (by unfold tower; positivity : 0 < tower t κ),one_mul]
    exact (power_gain big (by omega : (L₀+6)*2 < 3000000) (by norm_num)).trans
      (polynomial_le_tower big (by decide) _ high)
  rw [power_pow,power_pow,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),power_mul]
  exact power_gain big (by omega) (by norm_num)

theorem sizes (big : 6000001 ≤ t) (ceil : D ≤ t^(i+1))
    (j : r+3 ≤ L₀) (g : M+L₀/2+17 ≤ L₀) :
    1024*D < t^(i-r)*t^L₀ ∧
      1024*D*t^(Disc.prefixDegree L₀) < t^(i-M)*t^L₀ := by
  have h := Nat.mul_le_mul (by omega : 1024 ≤ t) ceil
  rw [← pow_succ'] at h
  constructor
  · refine h.trans_lt ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  refine (Nat.mul_le_mul_right _ h).trans_lt ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by unfold Disc.prefixDegree; omega)

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
