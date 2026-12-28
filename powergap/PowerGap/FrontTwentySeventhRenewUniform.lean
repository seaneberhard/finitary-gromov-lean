/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhAddedFee

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A uniform bound for the marked terms. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z q : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem uniform_weight {r : ℝ}
    (fee : ∀ B, up (owed b J K q T i) B ≤ r/256) (rp : 0 ≤ r)
    (p : 0 ≤ β) (budget : (Fintype.card I:ℝ)*β ≤ 1) :
    CutGram.weight (2*β) (omitOne i (incident b J K q T i)) ≤ 2*β*(r*1) := by
  have part : ∀ B, up (owed b J K q T i) B ≤ (r/256)*CutGram.dust 0 B := by
    intro B
    refine (fee B).trans (le_mul_of_one_le_right (by positivity) ?_)
    simp only [CutGram.dust,pow_zero,inv_one,mul_one]
    exact one_le_pow₀ (by norm_num)
  have v := weight_le (by positivity : 0 ≤ 2*β) part
  rw [weight_mul,weight_dust,pow_zero,inv_one,mul_one] at v
  rw [← down_owed,down_weight]
  refine mul_le_mul_of_nonneg_left (v.trans ?_) (by positivity)
  have e := absorb_exp p 1 (by simpa using budget : (Fintype.card I:ℝ)*β ≤ ((1:ℕ):ℝ))
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ r/256)).trans (by linarith)

theorem uniform_marked_sum [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    {r : ℝ} (fee : ∀ B, up (owed b J K q T i) B ≤ r/256) (rp : 0 ≤ r) (p : 0 ≤ β)
    (budget : (Fintype.card I:ℝ)*β ≤ 1) :
    CutGram.weight β (surplus (mark i (values q T))) ≤
      256*(2*β*(r*(1:ℝ))) +
      32*(finrank ℝ E:ℝ)⁻¹*(β*((Fintype.card I:ℝ)*CutGram.weight β (mark i (values q T))) +
        2*CutGram.weight (2*β) (surplus (values q T))) + CutGram.weight β (CutGram.dust (I := I) H) := by
  have a := weight_le p (branch s pos g norm err i)
  rw [weight_add,weight_add,weight_mul,weight_mul,weight_add,weight_mul] at a
  have w := (weight_card p (incident_omit_pos b J K q T i)).trans
    (uniform_weight fee rp p budget)
  have v := weight_card p (surplus_pos (values_pos q T))
  have z := down_const p (mark_pos i (values_pos q T))
  exact a.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add z (mul_le_mul_of_nonneg_left v (by norm_num)))
      (by positivity))) le_rfl)
end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
