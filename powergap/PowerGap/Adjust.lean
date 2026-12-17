/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Compress

/-! Restricting a large block to the spectral subspace, correcting the letters and tracking a previous exact symmetry. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J K : E →L[ℝ] E}
  {s : Finset I} {A : I → Rot E} {r : ℕ} {g ε δ σ : ℝ}

def correctionCost (d : ℕ) (g ε : ℝ) := cutError d g ε + polarError d g ε

theorem compressed_action {U : Rot E} (low : commError P.starProjection U ≤ δ)
    (v : P) : ‖U v - (compress P (op U) v : E)‖ ≤ δ*‖v‖ := by
  rw [coe_compress,norm_sub_rev]
  have e := ((P.starProjection*op U-op U*P.starProjection).le_opNorm (v:E)).trans
    (mul_le_mul_of_nonneg_right low (norm_nonneg _))
  change ‖P.starProjection (op U v) - op U (P.starProjection v)‖ ≤ _ at e
  rwa [starProjection_mem_subspace_eq_self] at e

theorem ComplexOn.adjust {U : Rot E} (j : ComplexOn P J)
    (low : commError P.starProjection U ≤ δ) (e : commError J U ≤ σ)
    (small : δ+σ ≤ 1/2) :
    ∃ V : Rot P, Shadows P.subtypeₗᵢ U V (2*(δ+σ)) ∧
      compress P J * op V = op V * compress P J ∧
      ∀ K : E →L[ℝ] E, Imaginary K → P.starProjection*K = K*P.starProjection →
        J*K = -(K*J) → K*op U = op U*K → compress P K * op V = op V * compress P K := by
  have a := j.left.trans j.supp.symm
  obtain ⟨V,t,c,more⟩ := correct_unit (L := P.subtypeₗᵢ) (W := U) j.restrict
    ((compress_le P _).trans (norm_op U)) ((commError_nonneg _ _).trans low) small
    (compressed_action low) ((compress_comm a (op U)).trans e)
  refine ⟨V,t,c,fun K k b anti comm => more _ (k.restrict b).skew
    (compress_anti b anti) ?_⟩
  rw [compress_left b,compress_right b,comm]

theorem Extension.adjust (j : Extension s A r g ε P J)
    (small : correctionCost (finrank ℝ E) g ε ≤ 1/2) :
    ∃ B : I → Rot P,
      (∀ i ∈ s, Shadows P.subtypeₗᵢ (A i) (B i) (2*correctionCost (finrank ℝ E) g ε)) ∧
      Central s B (compress P J) ∧
      ∀ K : E →L[ℝ] E, Imaginary K → P.starProjection*K = K*P.starProjection →
        J*K = -(K*J) → Central s A K → Central s B (compress P K) := by
  classical
  let c := 2*correctionCost (finrank ℝ E) g ε
  have pick (i) : ∃ V : Rot P, i ∈ s →
      Shadows P.subtypeₗᵢ (A i) V c ∧
      compress P J * op V = op V * compress P J ∧
      ∀ K : E →L[ℝ] E, Imaginary K → P.starProjection*K = K*P.starProjection →
        J*K = -(K*J) → K*op (A i) = op (A i)*K →
          compress P K * op V = op V * compress P K := by
    by_cases hi : i ∈ s
    · obtain ⟨V,a⟩ := j.skew.adjust (j.proj _ hi) (j.structure_fixed _ hi) small
      exact ⟨V,fun _ => a⟩
    exact ⟨1,fun z => (hi z).elim⟩
  choose B h using pick
  exact ⟨B,fun i hi => (h i hi).1,fun i hi => (h i hi).2.1,
    fun K k b anti t i hi => (h i hi).2.2 K k b anti (t i hi)⟩

end BGT.Gap.Power.Rotations
