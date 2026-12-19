/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinRows
public import PowerGap.PairSpace
public import PowerGap.SlotTest

/-! For slots in the other copy, the contraction of a pure density is bounded by an operator norm. A normalization lets the two factors be estimated separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

variable {U : Type} (c : OrthonormalBasis (I → D) ℝ F)

omit [DecidableEq D] in
theorem outer_slot (j : I) (M : E ⊗[ℝ] E) (X : Tail j D)
    (l : (I → D) → U) (z : U → E) (g : (I → D) → ℝ)
    (skip : ∀ x y : I → D, (∀ k, k ≠ j → x k = y k) → l x = l y)
    {r : ℝ} (p : 0 ≤ r) (mass : ∑ x, (g x * ‖z (l x)‖)^2 ≤ r^2) :
    |∑ x, ⟪mat (insertPair b c j M X) (c x),g x • z (l x)⟫| ≤
      r * (‖X‖ * ‖mat M‖) := by
  by_cases d : Nonempty D
  · let e := splitAt j D
    let a : D := Classical.choice d
    let w := fun y => z (l (e.symm (a,y)))
    let u := fun y => ‖w y‖⁻¹ • w y
    have h (y) : ‖u y‖ ≤ 1 := by
      rw [show u y = _ from rfl,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
      exact inv_mul_le_one
    have t := slot_test b c j M X u h
    rw [mul_one] at t
    have eq (x : I → D) : g x • z (l x) = (g x * ‖z (l x)‖) • u (e x).2 := by
      have q : l (e.symm (a,(e x).2)) = l x :=
        skip _ _ fun k hk => by simp [e,splitAt,Equiv.piSplitAt_symm_apply,hk]
      unfold u w
      rw [q,← mul_smul, mul_assoc]
      by_cases k : z (l x) = 0
      · simp [k]
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr k),mul_one]
    simp_rw [eq,real_inner_smul_right]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq univ _ _).trans
      (mul_le_mul mass t (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have : IsEmpty (I → D) := ⟨fun f => d ⟨f j⟩⟩
  rw [Fintype.sum_empty,abs_zero]
  positivity

omit [DecidableEq D] [Fintype I] [FiniteDimensional ℝ E] in
theorem outer_mass (w : (s → D) → E) :
    ∑ x : Twin s → D, (⟪w (twinEquiv s D x).1.2,b (twinEquiv s D x).2⟫ *
      ‖w (twinEquiv s D x).1.1‖)^2 = (∑ a, ‖w a‖^2)^2 := by
  rw [← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,mul_pow,← sum_mul,parse_sq]
  rw [sq,mul_sum]

omit [DecidableEq D] in
theorem twin_outer (d : OrthonormalBasis (Twin s → D) ℝ F)
    (j : Twin s) (hj : ∀ u : s, Sum.inl (Sum.inl u) ≠ j)
    (M : E ⊗[ℝ] E) (X : Tail j D) :
    |⟪insertPair b d j M X,pack d (twinRows b s v)⟫| ≤
      (∑ x, ‖v x‖^2) * (‖X‖ * ‖mat M‖) := by
  let e := splitSet s D
  let W := insertPair b d j M X
  let w := fun (z : {i // i ∉ s} → D) (a : s → D) => v (e.symm (a,z))
  rw [pair_inner d]
  simp only [pack_at,twinRows,mixedRows_basis,inner_sum]
  rw [sum_comm,← e.symm.sum_comp (fun x => ‖v x‖^2),Fintype.sum_prod_type,sum_comm
      (f := fun a z => ‖v (e.symm (a,z))‖^2),sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  refine outer_slot b d j M X (fun x => (twinEquiv s D x).1.1) (w z)
    (fun x => ⟪w z (twinEquiv s D x).1.2,b (twinEquiv s D x).2⟫) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (outer_mass b s (w z)).le
  intro x y h
  exact funext fun i => h _ (hj i)

end Sketch
end BGT.Gap.Power.Rotations
