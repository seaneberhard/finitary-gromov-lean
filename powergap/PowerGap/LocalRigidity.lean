/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpanResidual

/-! A short law of degree four and a packing bound for powers force tiny displacements to have only small coefficients between orthogonal field lines. -/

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

theorem residual_uniform (d : MomentLaw law t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (err : dR E^8 * (tower t 1164810)⁻¹ ≤ ε^2)
    (p : ‖X‖ ≤ 1) (base : residualAd law T X ≤ ε^2)
    (V : Rot E) (v : Admissible Q J K V) :
    residualAd law T (adRot V X) ≤ ε^2+ε^2 := by
  have a : dR Tᗮ ≤ dR E^2 := by
    have w := Tᗮ.finrank_le
    rw [finrank_tensorProduct] at w
    unfold dR
    rw [sq]
    exact_mod_cast w
  refine (residual_rotate d ord p v T).trans (add_le_add base (le_trans ?_ err))
  rw [show (8:ℕ)=2+6 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity))
    (inv_nonneg.mpr (tower_pos _ _).le)

variable [Nontrivial E]

theorem small_displacement (d : MomentLaw law t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E) (fee : 2*k ≤ n^2)
    (err : dR E^8 * (tower t 1164810)⁻¹ ≤ ε^2)
    (p : 0 ≤ ε) (cost : √(dR E)*(2*ε) ≤ r)
    (norm : 0 < ‖A‖)
    (rank : finrank ℝ H < k)
    (tube : ∀ z ∈ law.atoms, ∃ D ∈ H, ‖act z.2⁻¹ A - D‖ ≤ ε*‖A‖) :
    OnPairs J K Q A (r*‖A‖) := by
  obtain ⟨T,w,b⟩ := span_residual (law := law) (H := H) (B := ‖A‖⁻¹ • A)
    (ε := ε) fun z hz => rescale_tube norm (tube z hz)
  have y := frame_small (‖A‖⁻¹ • A)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr norm.le),inv_mul_cancel₀ norm.ne'] at y
  intro x z a
  have l := a.small_cross units dim (by omega : 2 * finrank ℝ T < n^2)
    (residual_uniform d ord err y b)
  exact (entry_scale norm (show 0 ≤ 2*ε by positivity) (l.trans_eq (by ring))).trans
    (mul_le_mul_of_nonneg_right cost norm.le)

variable [DecidableEq (Rot E)] {P : Finset (Rot E)}

def SmallPacking (P : Finset (Rot E)) (k m : ℕ) (δ : ℝ) :=
  ∀ D ⊆ P^(k*m), (∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ‖op U-op V‖) → D.card < m^k

theorem local_rigidity (d : MomentLaw law t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E) (fee : 2*k ≤ n^2)
    (err : dR E^8 * (tower t 1164810)⁻¹ ≤ ε^2)
    (p : 0 ≤ ε) (cost : √(dR E)*(2*ε) ≤ r)
    (one : 1 ∈ P) (cap : SmallPacking P k m δ) (dn : 0 ≤ δ)
    (word : ∀ z ∈ law.atoms, z.2⁻¹ * U * (z.2⁻¹)⁻¹ ∈ P)
    (norm : 0 < ‖offset U‖)
    (room : δ+2*((k*m:ℕ)*‖offset U‖)^2 ≤ ε*‖offset U‖) :
    OnPairs J K Q (offset U) (r*‖offset U‖) := by
  obtain ⟨H,b,h⟩ := tiny_span one dn cap norm.le room
  refine small_displacement d ord units dim fee err p cost norm b ?_
  intro z hz
  rw [act_displacement]
  exact h _ (word z hz) (by rw [← act_displacement,act_invariant_norm])

end Sketch
end BGT.Gap.Power.Rotations
