/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlicePulse

/-! Mixed Gram comparison with the error measured relative to the detected column. -/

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

variable {q : ℝ} {a c : E} {μ : Law E}

theorem gram_relative (μ : Law E) (cl : ‖a‖*‖a+c‖ ≤ q) :
    ‖a‖^4 ≤ (finrank ℝ E:ℝ)*(2*twoDraw μ (fun R S => ⟪R.symm a,S.symm c⟫^2)+2*q^2) := by
  refine (drawn_gram μ a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let f (R S : Rot E) := 2*⟪R.symm a,S.symm c⟫^2+2*q^2
  have b (R S : Rot E) : ⟪R.symm a,S.symm a⟫^2 ≤ f R S := by
    have t := norm_inner_le_norm (𝕜 := ℝ) (R.symm a) (S.symm (a+c))
    rw [Real.norm_eq_abs, R.symm.norm_map, S.symm.norm_map] at t
    have u := t.trans cl
    rw [map_add,inner_add_right] at u
    have j := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at j
    unfold f
    nlinarith only [j,sq_nonneg (⟪R.symm a,S.symm a⟫+2*⟪R.symm a,S.symm c⟫)]
  refine (two_draw_le (g := f) μ (fun R _ S _ => b R.2 S.2)).trans_eq ?_
  have l (Z : Rot E → ℝ) :
      μ.mean (fun X => 2*Z X+2*q^2) = 2*μ.mean Z + 2*q^2 := by
    rw [Law.mean_add,Law.mean_const]
    simp only [Law.mean,smul_eq_mul,mul_sum,mul_left_comm (2:ℝ)]
  unfold f twoDraw
  simp_rw [l]

def SliceOrbit (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (μ : Law E)
    (Y : Rot E) (h w : ℝ) :=
  ∀ r ∈ μ.atoms, ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J (r.2⁻¹*Y*r.2) u h w

theorem SliceOrbit.estimate (o : SliceOrbit J K Q μ Y h w) (s : ScalarList J K)
    (l : h ≤ 1) (b : 18*h*w^2 ≤ q) (p : LinePair J K Q x z)
    (m : ∀ r ∈ μ.atoms, ∀ t ∈ μ.atoms, OnPairs J K Q (offset (pulse Y r.2 t.2)) q) :
    twoDraw μ (fun R S => bracketEntry (offset Y) (offset Y) x z R S ^ 2) ≤
      (2*q)^2 := by
  refine (two_draw_le μ (g := fun _ _ => (2*q)^2) ?_).trans_eq ?_
  · intro r hr t ht
    obtain ⟨u,a⟩ := o r hr
    obtain ⟨v,d⟩ := o t ht
    have j := (a.cubic s l d).unit (field_in_slice s p.first) (field_in_slice s p.second)
      p.left p.right
    have k := m r hr t ht x z p
    rw [sub_apply,inner_sub_left] at j
    have l₁ : offset (r.2⁻¹*Y*r.2) = back r.2 (offset Y) := shift_back r.2 Y
    have l₂ : offset (t.2⁻¹*Y*t.2) = back t.2 (offset Y) := shift_back t.2 Y
    rw [l₁,l₂] at j
    change |⟪offset (pulse Y r.2 t.2) x,z⟫ - bracketEntry (offset Y) (offset Y) x z r.2 t.2| ≤ _ at j
    refine (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
    rw [abs_sub_comm] at j
    have e := (abs_sub_abs_le_abs_sub _ _).trans (j.trans b)
    linarith only [e,k]
  · simp only [twoDraw,Law.mean_const]

end Sketch
end BGT.Gap.Power.Rotations
