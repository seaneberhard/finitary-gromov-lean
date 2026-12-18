/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LineRead
public import PowerGap.EdgeRead

/-! Separate differences that obey both the local entry tests and an approximate conjugacy equation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

variable [Nontrivial E]
  {D : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)}

theorem joint_separation (a : ScalarList J K) (p : 0 ≤ r) (q : 0 ≤ s)
    (l : 8*dR E^2*r ≤ 1) (f : 64*dR E^2*s ≤ δ) (m : 8*ε ≤ δ)
    (bound : ‖D‖ ≤ 1) (low : ‖edges (forbidden J K Q) * D * Hᗮ.starProjection‖ ≤ 1/2)
    (cost : ‖D X-X‖ ≤ 2*ε) (pair : OnPairs J K Q (mat X) (r*‖X‖))
    (sep : δ < ‖X‖) :
    s+s ≤ ‖(H ⊔ lineTest J K (forbidden J K Q) : Submodule ℝ _).starProjection X‖ := by
  let P := forbidden J K Q
  let T := H ⊔ lineTest J K P
  by_contra! d
  have u : ‖T.starProjection X‖ ≤ s+s := d.le
  have b := edge_read bound cost low le_sup_left u
  have c := line_read a p q pair le_sup_right u
  apply sep.not_ge
  apply read_balance dR_one q (norm_nonneg _) l f m
  have y := (norm_add_le (edges P (Tᗮ.starProjection X))
    (tensorBoth Pᗮ.starProjection (Tᗮ.starProjection X))).trans (add_le_add b c)
  rw [edges,sub_apply,sub_add_cancel] at y
  change ‖Tᗮ.starProjection X‖ ≤ _ at y
  have w := (norm_add_le _ _).trans (add_le_add u y)
  rw [starProjection_add_starProjection_orthogonal] at w
  exact w

theorem joint_card {F : Finset (Rot E)} (a : ScalarList J K) (p : 0 ≤ r) (q : 0 < s)
    (l₁ : 8*dR E^2*r ≤ 1) (f : 64*dR E^2*s ≤ δ) (m : 8*ε ≤ δ)
    (bound : ‖D‖ ≤ 1) (low : ‖edges (forbidden J K Q) * D * Hᗮ.starProjection‖ ≤ 1/2)
    (fit : 1+s ≤ 2^l*s) (near : ∀ V ∈ F, ‖D (point V) - point V‖ ≤ ε)
    (pair : ∀ V ∈ F, ∀ W ∈ F, V ≠ W → OnPairs J K Q (op V-op W) (r*‖op V-op W‖))
    (apart : Apart F δ) :
    F.card ≤ 2^(l*(finrank ℝ H+4*finrank ℝ E)) := by
  let P := forbidden J K Q
  let T := H ⊔ lineTest J K P
  have v : finrank ℝ T ≤ finrank ℝ H + 4*finrank ℝ E :=
    (add_rank_bound _ _).trans (Nat.add_le_add le_rfl (lineTest_rank _ _ _))
  refine (ball_count F (fun V => T.orthogonalProjectionOnto (point V)) q fit
    (fun V _ => (T.norm_starProjection_apply_le _).trans (point_unit _).le) ?_).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ v))
  intro V hv W hw ne
  have cost : ‖D (point V-point W) - (point V-point W)‖ ≤ 2*ε := by
    rw [map_sub,sub_sub_sub_comm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (near V hv) (near W hw))
  change s+s ≤ ‖T.starProjection (point V) - T.starProjection (point W)‖
  rw [← map_sub]
  exact joint_separation a p q.le l₁ f m bound low cost
    ((pair V hv W hw ne).tensor_diff p) (apart V hv W hw ne)

end Sketch
end BGT.Gap.Power.Rotations
