/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Purity

/-! Use the verified pair bound on one chosen slot. Every other input is bundled into a second coefficient space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap

variable {A B X E F : Type} [Fintype A] [Fintype B] [Fintype X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ F) (v : X → E)

def slice (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E)
    (c : OrthonormalBasis B ℝ F) (v : X → E) := pack c (reframe e b v)

theorem slice_mass :
    ‖slice e b c v‖^2 = ∑ x, ‖v x‖^2 := by
  rw [slice,pack_norm,reframe_total]

omit [Fintype X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem slice_assoc :
    assocIsometry ℝ E E F (slice e b c v) =
      pack (b.tensorProduct c) (fun p => v (e.symm p)) := by
  simp only [slice,reframe,pack,Fintype.sum_prod_type,TensorProduct.sum_tmul,
    map_sum,OrthonormalBasis.tensorProduct_apply]
  rw [sum_comm]
  rfl

theorem slice_cov :
    marginal (assocIsometry ℝ E E F (slice e b c v)) = mat (raw v) := by
  rw [slice_assoc,pack_cov]
  unfold raw
  rw [e.symm.sum_comp (fun x => v x ⊗ₜ[ℝ] v x)]

variable {t i h : ℕ} {big : 600001 ≤ t}
  {I : Type} [Finite I] [DecidableEq (Rot E)] {s : Finset I} {U : I → Rot E}
  {J K : E →L[ℝ] E}

set_option exponentiation.threshold 1200000

theorem slice_bound (a : Ready big i h s U J K) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (fixed : ∀ V ∈ relatives s U, ∃ W : Rot F,
      2*‖slice e b c v-congrIsometry (congrIsometry V V) W (slice e b c v)‖ ≤
        scalarTrack t i h*tower t 122240)
    (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (harm : ∀ y, PairHarmonic J K (reframe e b v y)) :
    purity e v ≤ 2*threshold t := by
  have n : ‖slice e b c v‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [slice_mass,one_pow]
    exact norm
  have u : ∀ z, PairHarmonic J K (mat (slice e b c v) z) := by
    intro z r l m n'
    rw [← c.sum_repr' z,map_sum,inner_sum]
    refine sum_eq_zero fun y _ => ?_
    rw [map_smul,slice,pack_at]
    have q := real_inner_smul_right (vec (r • (1:E →L[ℝ] E) + l • J + m • K + n' • (J*K)))
      (reframe e b v y) ⟪c y,z⟫
    rw [harm y r l m n',mul_zero] at q
    exact q
  have w := a.flat_pair n fixed (by rwa [slice_cov]) u
  rw [slice,pack_cov] at w
  rw [purity_eq e b]
  exact (raw_sq _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((reframe_total e b v).le.trans norm)).trans w)

end Sketch
end BGT.Gap.Power.Rotations
