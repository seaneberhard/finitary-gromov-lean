/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandPairs
public import PowerGap.BulkSignal

/-! Comparison of the traces on a subspace and its orthogonal complement with the ambient trace. -/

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

variable {Y₀ : Rot P} {Y₁ : Rot Pᗮ}

theorem dimensions (P : Submodule ℝ E) :
    dR P + dR Pᗮ = dR E := by
  unfold dR
  exact_mod_cast P.finrank_add_finrank_orthogonal

theorem trace_pair (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε) :
    |realTr (op Y₀) + realTr (op Y₁) - realTr (op U)| ≤ dR E * ε := by
  have h := (realTr_bound (compress P (op U)-op Y₀)).trans (mul_le_mul_of_nonneg_left
    (shadows_compress a p) (dR_nonneg _))
  have k := (realTr_bound (compress Pᗮ (op U)-op Y₁)).trans (mul_le_mul_of_nonneg_left
    (shadows_compress b p) (dR_nonneg _))
  rw [trace_complement P (op U),abs_sub_comm,add_sub_add_comm,← map_sub,← map_sub,
    ← dimensions P,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem trace_moment (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (q : ‖v‖ ≤ 1) (l : j ≤ m) :
    realTr (op (Y₀^j)) * (v^j).re + realTr (op (Y₁^j)) * (v^j).re ≤
      realTr (op (U^j)) * (v^j).re + dR E * (m*ε) := by
  have h := trace_pair (shadows_repeat a j) (shadows_repeat b j) (by positivity)
  have k : |(v^j).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) q)
  rw [← add_mul]
  apply sub_le_iff_le_add'.mp
  rw [← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) k).trans (h.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) p) (dR_nonneg _)))

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
