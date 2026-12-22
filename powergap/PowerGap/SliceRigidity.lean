/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceSupport
public import PowerGap.SliceDigits

/-! A packing cap suppresses paired entries despite arbitrary motion on the exceptional block. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

open TensorProduct
variable [Nontrivial E] {μ : Law E} {t k n m : ℕ} {ε δ : ℝ}
  {H : Submodule ℝ (E →L[ℝ] E)}

theorem restricted_displacement (d : MomentLaw μ t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E)
    (err : dR E^8 * (tower t 796810)⁻¹ ≤ ε^2)
    (p : 0 ≤ ε) (norm : ‖A‖ ≤ 1) (rank : 2*finrank ℝ H < n^2)
    (tube : ∀ z ∈ μ.atoms, ∃ D ∈ H, ‖act z.2⁻¹ A - D‖ ≤ ε) :
    OnPairs J K Q A (√(dR E)*(2*ε)) := by
  obtain ⟨T,w,b⟩ := span_residual tube
  intro x y a
  have l := a.small_cross units dim (by omega : 2*finrank ℝ T < n^2)
    (residual_uniform d ord err ((frame_small _).trans norm) b)
  have v : ⟪mat (frame A) x,y⟫^2 ≤ (2*ε)^2 := l.trans_eq (by ring)
  have i := le_of_sq_le_sq ((sq_abs _).le.trans v) (by positivity)
  rw [frame,map_smul,mat_vec,smul_apply,real_inner_smul_left,abs_mul,
    abs_of_pos (inv_pos.mpr (sqrt_pos_of_pos dR_pos)),inv_mul_le_iff₀ (sqrt_pos_of_pos dR_pos)] at i
  exact i

variable [DecidableEq (Rot E)] {S : Finset (Rot E)}

set_option maxHeartbeats 500000 in
theorem relative_slice_rigidity (d : MomentLaw μ t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E)
    (fee : 2*(k+2*finrank ℝ Pᗮ*finrank ℝ E) ≤ n^2)
    (err : dR E^8 * (tower t 796810)⁻¹ ≤ ε^2) (p : 0 ≤ ε)
    (one : 1 ∈ S) (cap : SmallPacking S k m δ) (dn : 0 ≤ δ)
    (word : ∀ z ∈ μ.atoms, z.2⁻¹ * U * z.2 ∈ S)
    (small : ∀ z ∈ μ.atoms, SliceNorm P (offset (z.2⁻¹*U*z.2)) r)
    (norm : ‖offset U‖ ≤ 1) (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) :
    OnPairs J K Q (offset U) (√(dR E)*(2*ε)) := by
  obtain ⟨H,b,h⟩ := slice_span (k := k) (m := m) (P := P) one dn cap rn room
  have f := finrank_sup_add_finrank_inf_eq H (LinearMap.range (sideMap Pᗮ))
  have e := side_rank Pᗮ
  refine restricted_displacement d ord units dim err p norm (H := H ⊔ LinearMap.range (sideMap Pᗮ))
    (by omega) ?_
  intro z hz
  rw [act_displacement,inv_inv]
  exact side_restore (H := H) (P := P) (h _ (word z hz) (small z hz))

end Sketch
end BGT.Gap.Power.Rotations
