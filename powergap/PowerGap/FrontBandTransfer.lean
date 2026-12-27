/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandAscent

/-! Comparing corrected matrices in operator and Hilbert--Schmidt distance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}


theorem Tracks.norm (u : Tracks e π₀ X g₁ δ) (p : 0 ≤ δ) :
    ‖op X-bandOp e π₀ g₁‖ ≤ dR E^2 * δ := by
  unfold dR
  rw [finrank_eq_card_basis e.toBasis]
  apply entry_bound e _ p
  intro i j
  have z : ‖⟪e i,(op X-bandOp e π₀ g₁) (e j)⟫‖ ≤ ‖e i‖*‖(op X-bandOp e π₀ g₁) (e j)‖ :=
    norm_inner_le_norm _ _
  rw [Real.norm_eq_abs,e.orthonormal.norm_eq_one,one_mul] at z
  refine z.trans ?_
  let v : axis e (bandSet π₀ (π₀ j)) := ⟨e j,band_axis e π₀ j⟩
  change ‖op X (e j)-bandOp e π₀ g₁ (v:E)‖ ≤ _
  rw [band_op_on]
  have a := u (π₀ j) v
  exact a.trans_eq (by change δ*‖e j‖ = _;rw [e.orthonormal.norm_eq_one,mul_one])

omit [FiniteDimensional ℝ E] in
theorem matrix_compare {N₁ N₂ : E →L[ℝ] E} (h : ‖M-N₁‖ ≤ δ) (w : ‖N-N₂‖ ≤ δ) :
    ‖M-N‖ ≤ ‖N₁-N₂‖+2*δ := by
  have a := (norm_sub_le_norm_sub_add_norm_sub M N₁ N).trans
    (add_le_add h (norm_sub_le_norm_sub_add_norm_sub N₁ N₂ N))
  rw [norm_sub_rev N₂ N] at a
  linarith only [a,w]

theorem hs_compare {N₁ N₂ : E →L[ℝ] E} (h : ‖M-N₁‖ ≤ δ) (w : ‖N-N₂‖ ≤ δ) :
    ‖vec (M-N)‖^2 ≤ 2*‖vec (N₁-N₂)‖^2 + 8*dR E*δ^2 := by
  have e : M-N = (N₁-N₂) + ((M-N₁)-(N-N₂)) := by abel
  have a := (norm_sub_le (M-N₁) (N-N₂)).trans (add_le_add h w)
  rw [e,vec_add]
  refine (norm_pair_sq _ _).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left ((vec_bound _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a 2)
      (Nat.cast_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold dR
  exact le_of_eq (by ring)

end Front
end BGT.Gap.Power.Rotations
