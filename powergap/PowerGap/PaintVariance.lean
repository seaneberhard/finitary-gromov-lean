/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Paint
public import PowerGap.QuarticTest
public import PowerGap.PartialOverlap

/-! Compute the mean square deviation of each sum over monochromatic blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

def colorCell (S : I → Finset J) (a : Fin 5) (f : J → Fin 5) : Finset I :=
  univ.filter fun i => ∀ j ∈ S i, f j = a

theorem color_disjoint {a b : Fin 5} {f : J → Fin 5} {i j : I} (ne : a ≠ b)
    (p : i ∈ colorCell S a f) (r : j ∈ colorCell S b f) : Disjoint (S i) (S j) := by
  apply disjoint_left.mpr
  intro k u v
  exact ne (((mem_filter.mp p).2 k u).symm.trans ((mem_filter.mp r).2 k v))

theorem paint_product (s t : Finset J) (a : Fin 5) :
    (univ.expect fun f =>
      (painted s a f-paintMean s.card)*(painted t a f-paintMean t.card)) = paintCov s t := by
  simp only [sub_mul,mul_sub,paint_union,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,paint_mean,paintCov]
  ring

omit [FiniteDimensional ℝ E] in
theorem cell_deviation (a : Fin 5) (f : J → Fin 5) (g : I → E)
    (sz : ∀ i, (S i).card = h) :
    (∑ i ∈ colorCell S a f, g i)-paintMean h • (∑ i, g i) =
      ∑ i, (painted (S i) a f-paintMean (S i).card) • g i := by
  simp only [sub_smul,sum_sub_distrib,sz,← smul_sum]
  rw [colorCell,sum_filter]
  simp only [painted,ite_smul,one_smul,zero_smul]

omit [FiniteDimensional ℝ E] in
theorem paint_variance (a : Fin 5) (g : I → E)
    (sz : ∀ i, (S i).card = h) :
    (univ.expect fun f =>
      ‖(∑ i ∈ colorCell S a f, g i)-paintMean h • (∑ i, g i)‖^2) =
      ∑ i, ∑ j, paintCov (S i) (S j) * ⟪g i,g j⟫ := by
  simp only [cell_deviation _ _ g sz,← real_inner_self_eq_norm_sq,sum_inner,
    inner_sum,real_inner_smul_left,real_inner_smul_right,← mul_assoc,expect_sum_comm,
    ← expect_mul,paint_product]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (_ * ·) (real_inner_comm (g i) (g j))

end Sketch
end BGT.Gap.Power.Rotations
