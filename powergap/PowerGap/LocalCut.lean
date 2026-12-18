/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LiftRigid

/-! A spectral cut for an arbitrary adjusted block, after restricting the original labels and rebasing. All losses in the intertwining bound are explicit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {s u : Finset I} {r w : ℕ} {ρ τ ε δ g : ℝ} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {b : I} {D : E →L[ℝ] E}

theorem NoSplitAfter.block (h : NoSplitAfter s A r w ρ τ)
    (sub : u ⊆ s) (keep : price s A ρ ≤ 2^w * price u A ρ) (base : b ∈ u)
    (a : Tracks u A B L R δ) (p : 0 ≤ δ) :
    Rigid u (fun i => op ((B b)⁻¹ * B i)) r (τ-4*δ) := by
  have orig : Rigid u (fun i => op ((A b)⁻¹ * A i)) r τ := h.rigid sub keep base
  exact orig.transfer (L := L) (δ := 2*δ) (fun i hi => track_pair a base hi)
    (by positivity) (by linarith)

theorem NoSplitAfter.median (h : NoSplitAfter s A r w ρ τ)
    (sub : u ⊆ s) (keep : price s A ρ ≤ 2^w * price u A ρ) (base : b ∈ u)
    (a : Tracks u A B L R δ) (p : 0 ≤ δ) (rp : 0 < r) (room : r ≤ finrank ℝ E)
    (symm : D.toLinearMap.IsSymmetric)
    (fixed : ∀ i ∈ u,
      ‖D * op ((B b)⁻¹ * B i) - op ((B b)⁻¹ * B i) * D‖ ≤ ε)
    (gp : 0 < g) (fit : (finrank ℝ E : ℝ)^2 * (g⁻¹ * ε) + 4*δ ≤ τ) :
    ∃ (c : ℝ) (P : Submodule ℝ E), |c| ≤ ‖D‖ ∧ finrank ℝ P < 2*r ∧
      (∀ i ∈ u,
        ‖P.starProjection * op ((B b)⁻¹ * B i) - op ((B b)⁻¹ * B i) * P.starProjection‖ ≤
          (finrank ℝ E : ℝ)^2 * (g⁻¹ * ε)) ∧
      ‖Pᗮ.starProjection * (D - c • 1)‖ ≤ (finrank ℝ E : ℝ) * g :=
  (h.block sub keep base a p).median rp room symm fixed gp (le_sub_iff_add_le.mpr fit)

set_option exponentiation.threshold 1200000

variable {t i : ℕ} {big : 600001 ≤ t}

theorem Strong.stable (h : Strong big i s A) :
    NoSplitAfter s A (t^119175) (t^396655) ((strong big).ρ i) ((strong big).τ i) :=
  fun u sub keep b base P l k a c => h.stop ⟨u,sub,
    keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) split_base)),b,base,P,l,k,a,c⟩

theorem Weak.stable (h : Weak big i s A) :
    NoSplitAfter s A (t^280668) (t^567860) ((weak big).ρ i) ((weak big).τ i) :=
  fun u sub keep b base P l k a c => h.stop ⟨u,sub,
    keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) split_base)),b,base,P,l,k,a,c⟩

end BGT.Gap.Power.Rotations
