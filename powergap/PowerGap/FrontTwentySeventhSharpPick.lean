/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSharpThreshold

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A spectral cut with a linear bound on the reciprocal purity. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {y : B₀ × C₀ → E} {d ρ γ : ℝ}

theorem split_projected (f : OrthonormalBasis ι ℝ E) (s : Finset ι) (y : B₀ × C₀ → E) :
    ‖raw (groupedRows y)‖^2 ≤
      2*((Fintype.card C₀:ℝ)*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2) +
      2*‖raw (groupedRows ((axis f s).starProjection ∘ y))‖^2 := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (trace_loss ((axis f s)ᗮ.starProjection ∘ y)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  simp only [raw_gram, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [grouped_split (axis f s) y]
  exact (show ∀ r v : ℝ, (r+v)^2 ≤ 2*r^2 + 2*v^2 from
    fun r v => by nlinarith only [sq_nonneg (r-v)]) _ _

theorem pick_weighted (diag : Diagonal f (mat (raw y)) l)
    (en : ∑ j, ‖y j‖^2 ≤ 1) (ac : Across y (3/d))
    (cost : ‖raw (groupedRows y)‖^2 = ρ) (dp : 0 < d) (card : (Fintype.card C₀:ℝ) = d)
    (gp : 0 < γ) (margin : ∀ w : ℝ, 1 ≤ w → 2*w/d+(Fintype.card ι:ℝ)*γ ≤ w*(3/d)) :
    ∃ (w : ℝ) (s : Finset ι), 1 ≤ w ∧ Separated s l γ ∧
      (∀ i ∈ s, 2*w/d < l i) ∧ (∀ i ∉ s, l i ≤ w*(3/d)) ∧
      ρ*w^2 ≤ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 := by
  by_contra bad
  have below (w : ℝ) (h : 1 ≤ w) : ∃ s : Finset ι,
      (∀ i ∈ s, 2*w/d < l i) ∧ 16*d*‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 < ρ*w^2 := by
    have wp : 0 < w := by linarith
    obtain ⟨s,sep,hi,lo⟩ := cut_position (by positivity) gp diag en (margin w h)
    exact ⟨s,hi,lt_of_not_ge fun q => bad ⟨w,s,h,sep,hi,lo,q⟩⟩
  obtain ⟨s,h,price⟩ := below 1 le_rfl
  rw [mul_one] at h
  rw [one_pow,mul_one] at price
  have rp : 0 ≤ ρ := by rw [← cost]; positivity
  have z : 0 ≤ ρ*d/64 := by positivity
  have tr : ∑ i ∈ s, l i ≤ 1 := by
    rw [← axis_trace diag]
    exact le_trans (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((axis f s).norm_starProjection_apply_le (y i)) 2) en
  have tail := tail_min z (fun i hi => lt_trans (by positivity) (h i hi)) tr
    (fun _ us _ bp cap => weighted_small diag dp h below us bp cap rp)
  have hi := (ac.trimmed_sum (by positivity) diag s).trans
    (mul_le_mul_of_nonneg_right tail (by positivity))
  rw [show 8*(ρ*d/64)*(3/d)=3*ρ/8 by field_simp;ring] at hi
  have p := split_projected f s y
  rw [card,cost] at p
  linarith only [rp,hi,price,p]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
