/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeakCapture

/-! For each input direction cut the covariance of the transverse residual at its median, away from an exceptional subspace. Every exceptional subspace is captured by the same projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

theorem median_gap (big : 6000001 ≤ t) (k : ℕ) {d : ℕ} (dim : d ≤ t^300000) :
    (d:ℝ)^2 * (((tower t 5)⁻¹)⁻¹ * slack big k 102) ≤ slack big k 103 := by
  rw [inv_inv,← mul_assoc]
  refine slack_grows big k (by decide) ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (weak_dim big dim 5 (by decide)) 2) (tower_pos t 5).le).trans ?_
  rw [← pow_succ]
  exact tower_raise big (by decide) (by omega)

theorem median_width (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^300000) :
    (d:ℝ)*(tower t 5)⁻¹ ≤ (tower t 4)⁻¹ := by
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_right (weak_dim big dim 4 (by decide))
    (tower_pos t 4).le).trans ?_
  rw [← sq]
  exact tower_raise big (by decide) (by omega)

structure MedianCut (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (f : F → F)
    (T : Submodule ℝ F) : Prop where
  rank : finrank ℝ T ≤ 2*t^280668
  stable : Fixed P id T.starProjection (slack big k 103)
  scalar : ∃ θ : ℝ, ‖Tᗮ.starProjection * (mat (moment f) - θ • 1)‖ ≤ (tower t 4)⁻¹

theorem WeakFamily.cut [Nontrivial F] (a : WeakFamily big k u B)
    (law : WeakLaw big k (relatives u B) ν) (p : ‖x‖ ≤ 1)
    (fix : correction e ν (temp t) M = M) :
    ∃ T, MedianCut big k (relatives u B) (transverse ν (temp t) x M) T := by
  have space := weak_space big a.rank
  have rp : 0 < t^280668 := pow_pos (by omega) _
  have symm := moment_symmetric (transverse_cont ν (temp_pos big) p M)
    (transverse_le ν (temp t) p M)
  have near := median_gap big k a.dim
  obtain ⟨θ,T,_,rank,c,res⟩ := a.rotation_rigid.median rp (by omega) symm
    (law.fixed_residual p fix) (inv_pos.mpr (tower_pos _ _))
    (near.trans (slack_bound big k (by decide)))
  exact ⟨T,rank.le,fun V h => (c V h).trans near,θ,res.trans (median_width big a.dim)⟩

omit [MeasurableSpace F] [BorelSpace F] [DecidableEq (Rot F)] in
theorem capture_sq {m : ℕ} (a : Captures P id m s δ Q) (rank : finrank ℝ T ≤ m)
    (c : Fixed P id T.starProjection s) (dp : 0 ≤ δ) (p : ‖y‖ ≤ 1) :
    ‖T.starProjection y‖^2 ≤ 2*‖Q.starProjection y‖^2 + 2*δ^2 := by
  have l := a.unit rank c (Qᗮ.starProjection_apply_mem y)
  have d := l.trans (mul_le_of_le_one_right dp ((Qᗮ.norm_starProjection_apply_le y).trans p))
  have b : ‖T.starProjection y‖ ≤ ‖Q.starProjection y‖ + δ := by
    nth_rw 1 [← starProjection_add_starProjection_orthogonal (K := Q) y]
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (T.norm_starProjection_apply_le _) d)
  exact (pow_le_pow_left₀ (norm_nonneg _) b _).trans (by
    linarith only [sq_nonneg (‖Q.starProjection y‖-δ)])

end Sketch
end BGT.Gap.Power.Rotations
