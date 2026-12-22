/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceAdjoint
public import PowerGap.SliceGram

/-! Fourth moment obstruction with precision set by the off-line displacement. -/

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

variable {q : ℝ} {μ : Law E} {t : ℕ} {u : ℂ}

theorem relative_fourth (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ) (n : ‖x‖ = 1)
    (a : SliceFit (forbidden J K Q)ᗮ J Y u h w) (b : h ≤ 1)
    (o₁ : SliceOrbit J K Q μ Y h w) (p : 0 ≤ w)
    (g : 18*h*w^2 ≤ q) (na : ‖offLine J K (offset Y) x‖ ≤ w)
    (l : MomentLaw μ t Q J K) (o : 4 ≤ momentOrder t (finrank ℝ E))
    (d : 12*(finrank ℝ Q+20) < finrank ℝ E)
    (e : 8*(dR E)^6*(tower t 852810)⁻¹ ≤ q^2)
    (m : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, OnPairs J K Q (offset (pulse Y r.2 s.2)) q) :
    ‖offLine J K (offset Y) x‖^4 ≤ (finrank ℝ E:ℝ)*
       (10*((finrank ℝ E:ℝ)^2+1)^4 + 2)*q^2 := by
  have hp := (norm_nonneg _).trans a.bound
  let a₀ := offLine J K (offset Y) x
  let c₀ := offLine J K (adjoint (offset Y)) x
  let F (R S : Rot E) := ⟪R.symm a₀,S.symm c₀⟫^2
  have pf : twoDraw μ F ≤ ((finrank ℝ E:ℝ)^2+1)^4*(5*q^2) := by
    apply bracket_budget _ _ (by positivity)
    intro r hr u hu
    obtain ⟨x₀,z₀,U,V,i,j,k,y⟩ := mixed_witness s f n (offset Y) r.2 u.2 d
    refine ⟨_,_,_,_,y,(shift_bracket l j k o (a.bound.trans b) i.left.le i.right.le).trans ?_⟩
    have z := o₁.estimate s b g i m
    linarith only [z,e]
  have j := a.off_line s p f n
  have k : ‖a₀‖*‖a₀+c₀‖ ≤ q := by
    refine (mul_le_mul na j (norm_nonneg _) p).trans (le_trans ?_ g)
    linarith only [mul_nonneg hp (sq_nonneg w)]
  refine (gram_relative μ k).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change 2*twoDraw μ F + 2*q^2 ≤ _
  linarith only [pf]

end Sketch
end BGT.Gap.Power.Rotations
