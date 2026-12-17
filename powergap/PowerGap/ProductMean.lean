/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PartialMotion
public import PowerGap.Means

/-! A finite weighted average of product tensors is almost fixed by every letter used for the comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {z w : I → E} {δ ρ ε β : ℝ} {law : Law E} {S : Finset (Rot E)}

def productAt (z : I → E) (U : Rot E) := mono b c (fun i => U (z i))

theorem productAt_bound (n : ∀ i, ‖z i‖ ≤ 1) (U : Rot E) : ‖productAt b c z U‖ ≤ 1 := by
  rw [productAt,mono_norm]
  simp only [U.norm_map]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => n i)).trans_eq (by simp)

theorem productAt_move (n : ∀ i, ‖z i‖ ≤ 1) {U W : Rot E} (rp : 0 ≤ ρ)
    (close : ‖op U - op W‖ ≤ ρ) :
    ‖productAt b c z U-productAt b c z W‖ ≤
      Fintype.card (I → D) * (Fintype.card I * ρ) := by
  apply onb_bound c
  intro x
  rw [real_inner_comm,inner_sub_left,productAt,productAt,mono_entry,mono_entry]
  have small (v : E) (i : I) : |⟪v,b (x i)⟫| ≤ ‖v‖ :=
    inner_estimate _ (b.orthonormal.norm_eq_one _).le
  have e := product_change univ
    (fun i => ⟪U (z i),b (x i)⟫) (fun i => ⟪W (z i),b (x i)⟫)
    rp zero_le_one (fun i => (small _ i).trans ((U.norm_map _).le.trans (n i)))
      (fun i => (small _ i).trans ((W.norm_map _).le.trans (n i))) fun i => by
        rw [← inner_sub_left,one_mul]
        exact (small _ _).trans (((op U-op W).le_opNorm (z i)).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (n i)).trans close))
  rwa [card_univ,one_pow,mul_one] at e

theorem mean_norm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Rot E → G}
    (law : Law E) (n : ∀ X, ‖f X‖ ≤ 1) : ‖law.mean f‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum ?_).trans_eq law.total
  intro x hx
  rw [norm_smul,Real.norm_of_nonneg (law.pos x hx)]
  exact mul_le_of_le_one_right (law.pos _ hx) (n _)

variable [DecidableEq D] [FiniteDimensional ℝ F]

theorem productAt_fixed (n : ∀ i, ‖z i‖ ≤ 1) (v : V ∈ S) (ep : 0 ≤ ε)
    (rp : 0 ≤ ρ) (h : law.Compares S ρ ε β) :
    ‖law.mean (productAt b c z) - liftRot b c V (law.mean (productAt b c z))‖ ≤
      2*ε+(1+ε)*(Fintype.card (I → D)*(Fintype.card I*ρ))+2*β := by
  rw [norm_sub_rev]
  exact h.fixed ep v (productAt_bound b c n) (fun _ _ => productAt_move b c n rp)
    (by positivity) (liftRot b c V).toLinearEquiv.toLinearMap fun U => by
      change liftRot b c V (mono b c _) = mono b c _
      rw [lift_pure]
      rfl

end Sketch
end BGT.Gap.Power.Rotations
