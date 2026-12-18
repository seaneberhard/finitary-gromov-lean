/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Record

/-! For each test vector record only its own orbit in the nearly invariant space. The logarithmic cost is linear in the dimension of that space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module ContinuousLinearMap Submodule

variable {I F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U V : Rot E}
  {X : E →L[ℝ] E} {ρ σ τ ε δ : ℝ}

variable [Finite I] [FiniteDimensional ℝ F] {u s : Finset I} {l w : ℕ}
  {A : I → Rot F} {P : Submodule ℝ F}

theorem record_one (a : Fixed s A P.starProjection δ) (dp : 0 ≤ δ)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ P ≤ w) (v : P) (norm : ‖v‖ ≤ 1) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ‖A i v - A j v‖ ≤ ε := by
  let C := fun i => compress P (op (A i)) v
  have b (i : I) : ‖C i‖ ≤ 1 :=
    ((compress P (op (A i))).le_opNorm v).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((compress_le P _).trans (norm_op _))).trans norm)
  have m := unit_family_cost s C (fun i _ => b i) l
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq
  have e : ‖(C i:F) - (C j:F)‖ ≤ ((2:ℝ)^l)⁻¹ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact close_in_cell (by positivity) h i hi j hj eq
  refine (three_distances (A i v) (A j v) (C i:F) (C j:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) v) e)
    (compressed_action (a _ hj) v)).trans (by
      linarith only [mul_le_of_le_one_right dp norm,fit])

variable [FiniteDimensional ℝ E] {r : ℕ} {B : I → Rot E} {J K : E →L[ℝ] E}

theorem ScalarCells.fixed_vector (a : ScalarCells s B J K r w τ ε ρ)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ b ∈ s, Fixed s (fun i => R ((B b)⁻¹*B i)) P.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ P ≤ w)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K r ρ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record_one (fixed z hz) dp fit room v norm
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  have k (y : F) : ‖T y‖ ≤ ‖y‖ :=
    (T.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  refine (ok _ hb).2 _ ⟨(k _).trans norm,fun i hi => ?_⟩
  rw [← act_rebase (B z),← action,← action,← map_sub]
  exact (k _).trans (h _ (sub hb) _ (sub hi) (same _ hb _ hi))

end BGT.Gap.Power.Rotations
