/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayOperator
public import PowerGap.MiddleLetter

/-! One short rotation bounds both a projected cross term and the loss on the exceptional columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {A : Type} [Finite A] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
    {S : Finset A} {R : A → Rot E}

def exceptionalRatio (P : Submodule ℝ E) := (dR P + 1)*(dR E)⁻¹

omit [DecidableEq (Rot E)] in
theorem ray_ratio (P : Submodule ℝ E) :
    ‖frame P.starProjection‖^2 ≤ exceptionalRatio P :=
  (ray_frame_cut P).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (inv_nonneg.mpr (dR_nonneg E)))

omit [DecidableEq (Rot E)] in
theorem ray_design_error [Nontrivial E] (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (P : Submodule ℝ E) :
    dR E * (tower t 1164810)⁻¹ ≤ exceptionalRatio P := by
  have p := dR_pos (E := E)
  have v : dR E*dR E ≤ tower t 1164810 := by
    refine le_trans ?_ (polynomial_le_tower (k := 6000002) big (by decide) _ (by decide))
    have e := Nat.mul_le_mul dim dim
    rw [← pow_add] at e
    unfold dR
    exact_mod_cast e
  unfold exceptionalRatio
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) p]
  exact v.trans (le_mul_of_one_le_left (tower_pos _ _).le (le_add_of_nonneg_left (dR_nonneg _)))

theorem ray_capacity (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K) :
    8*finrank ℝ Q + 8 ≤ finrank ℝ E := by
  have tp : 0 < t := by omega
  have z := split_power big p.rank (by omega : (splitSize t (finrank ℝ E))+1 ≤ (splitSize t (finrank ℝ E))+2047)
  rw [pow_succ'] at z
  have lo : 1 ≤ t^(splitSize t (finrank ℝ E)) := Nat.one_le_pow _ _ tp
  have a := (Nat.mul_le_mul_right (t^(splitSize t (finrank ℝ E))) (show 16 ≤ t by omega)).trans z
  have r := d.rank
  omega

theorem ray_middle (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (n : ‖B‖ ≤ 1) (u : ∀ x, adjoint B x ∈ Pᗮ) :
    ∃ V ∈ (relatives S R)^(2*q), ‖frame (B*op V*adjoint B)‖^2 +
      ‖frame (P.starProjection*op V*adjoint B)‖^2 ≤
      4*‖frame B‖^2*(‖frame B‖^2 + exceptionalRatio P) := by
  let := Ready.nontrivial p
  subst P
  let P := forbidden J K Q
  have f := ray_operator big d.moments p.units (ray_capacity p d) n u
  have g := ray_operator big d.moments p.units (ray_capacity p d) P.starProjection_norm_le u
  have m := add_le_add f g
  rw [← Law.mean_add,ray_frame_adjoint] at m
  have b := ray_ratio P
  have r := ray_design_error big p.dim P
  obtain ⟨x,hx,v⟩ := atom_witness m
  refine ⟨x.2⁻¹,word_inv (relatives_inv _ _) (atom_word p d hx),v.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg ‖frame B‖),
    mul_le_mul_of_nonneg_left r (sq_nonneg ‖frame B‖),
    mul_nonneg (sq_nonneg ‖frame B‖) (sq_nonneg ‖frame B‖)]

end Sketch
end BGT.Gap.Power.Rotations
