/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SecondReady

/-! Recording a nearly invariant subspace and making all its vectors almost fixed after one restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {I F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U V : Rot E}
  {X : E →L[ℝ] E} {ρ σ τ ε δ : ℝ}

def act (U : Rot E) (X : E →L[ℝ] E) := op U * X * op U⁻¹

theorem act_isometry (U : Rot E) (X Y : E →L[ℝ] E) :
    ‖act U X-act U Y‖ = ‖X-Y‖ := by
  rw [act,act,← sub_mul,← mul_sub,op_right,op_left]

theorem act_mul (U V : Rot E) (X : E →L[ℝ] E) : act (U*V) X = act U (act V X) := by
  rw [act,act,act,map_mul,mul_inv_rev,map_mul]
  simp only [mul_assoc]

theorem comm_relative (U V : Rot E) (X : E →L[ℝ] E) :
    commError X (U⁻¹*V) = ‖act U X-act V X‖ := by
  rw [commError_as_conjugate,← act_isometry U]
  change ‖act U X-act U (act (U⁻¹*V) X)‖ = _
  rw [← act_mul,mul_inv_cancel_left]

theorem act_rebase (W U V : Rot E) (X : E →L[ℝ] E) :
    ‖act (W⁻¹*U) X-act (W⁻¹*V) X‖ = commError X (U⁻¹*V) := by
  rw [act_mul,act_mul,act_isometry,comm_relative]

variable [Finite I] [FiniteDimensional ℝ F] {u s : Finset I} {l w : ℕ}
  {A : I → Rot F} {P : Submodule ℝ F}

theorem record (a : Fixed s A P.starProjection δ) (_dp : 0 ≤ δ)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P)^2 ≤ w) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ∀ v : P, ‖A i v - A j v‖ ≤ ε*‖v‖ := by
  let C := fun i => compress P (op (A i))
  have m := unit_family_cost s C (fun _ _ => (compress_le P _).trans (norm_op _)) l
  rw [BGT.Walks.end_dim] at m
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq v
  have b := close_in_cell (by positivity) h i hi j hj eq
  have e : ‖(C i v:F) - (C j v:F)‖ ≤ ((2:ℝ)^l)⁻¹*‖v‖ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact ((C i - C j).le_opNorm v).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  refine (three_distances (A i v) (A j v) (C i v:F) (C j v:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) v) e)
    (compressed_action (a _ hj) v)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right fit (norm_nonneg v)])

variable [FiniteDimensional ℝ E] {r : ℕ} {B : I → Rot E} {J K : E →L[ℝ] E}

theorem ScalarCells.matrix_space (a : ScalarCells s B J K r w τ ε ρ)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ b ∈ s, Fixed s (fun i => R ((B b)⁻¹*B i)) P.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P)^2 ≤ w)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K r ρ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record (fixed z hz) dp fit room
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  have k (y : F) : ‖T y‖ ≤ ‖y‖ :=
    (T.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  refine (ok _ hb).2 _ ⟨(k _).trans norm,fun i hi => ?_⟩
  rw [← act_rebase (B z),← action,← action,← map_sub]
  have ep := le_trans (by positivity) fit
  exact (k _).trans ((h _ (sub hb) _ (sub hi) (same _ hb _ hi) v).trans
    (mul_le_of_le_one_right ep norm))

end BGT.Gap.Power.Rotations
