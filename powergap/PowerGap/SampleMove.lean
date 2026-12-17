/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Response

/-! Group the sampled matrix by its second index. Fixing each short list of probes nearly fixes every grouped column. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct

variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

def TracksTest (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (V : Rot E) (ε : ℝ) :=
  ∀ z : I → E, (∀ i, ‖z i‖ ≤ Fintype.card D) →
    ‖V (test b v z)-test b v (fun i => V (z i))‖ ≤ ε*(Fintype.card D : ℝ)^Fintype.card I

theorem grouped (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (u : I → Table M D) :
    sampled u v = ∑ y, test b v (fun i => column b (u i) (y i)) ⊗ₜ[ℝ] v y := by
  simp only [sampled,mix,Fintype.sum_prod_type,pairs,weight,test,column_inner,
    TensorProduct.sum_tmul,smul_tmul']
  rw [sum_comm]

variable [Nonempty M] [Nonempty D] {b : OrthonormalBasis D ℝ E}
  {v : (I → D) → E} {u : I → Table M D}

theorem test_column (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 ≤ δ)
    (a : TracksTest b v V ε)
    (fix : ∀ i j, ‖V (probe b (u i) j)-probe b (u i) j‖ ≤ δ) (y : I → D) :
    let w := test b v (fun i => column b (u i) (y i))
    ‖V w-w‖ ≤ ε*(Fintype.card D:ℝ)^Fintype.card I +
      Fintype.card (I → D)*(Fintype.card I*δ*(Fintype.card D:ℝ)^Fintype.card I) := by
  let z := fun i => column b (u i) (y i)
  have h (i) : ‖z i‖ ≤ Fintype.card D := column_norm _ _ _
  have k (i) : ‖V (z i)‖ ≤ Fintype.card D := (V.norm_map _).le.trans (h i)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (test b v (fun i => V (z i))) _).trans
    (add_le_add (a z h) (test_change b v norm dp (by positivity) k h
      (fun i => column_change _ _ _ (fix i))))

variable [FiniteDimensional ℝ E]

theorem group_move {X : Type} [Fintype X] {w f : X → E} {r : ℝ}
    (norm : ∑ x, ‖f x‖^2 ≤ 1) (fix : ∀ y, ‖V (w y)-w y‖ ≤ r) :
    let Y := mat (∑ y, w y ⊗ₜ[ℝ] f y)
    ‖op V * Y - Y‖ ≤ Fintype.card X * r := by
  let L : E ⊗[ℝ] E := ∑ y, (V (w y)-w y) ⊗ₜ[ℝ] f y
  have e : op V * mat (∑ y, w y ⊗ₜ[ℝ] f y) - mat (∑ y, w y ⊗ₜ[ℝ] f y) = mat L := by
    simp only [L,map_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    ext z
    change V (mat (w x ⊗ₜ[ℝ] f x) z) - mat (w x ⊗ₜ[ℝ] f x) z =
      mat ((V (w x)-w x) ⊗ₜ[ℝ] f x) z
    simp only [mat_pure,InnerProductSpace.rankOne_apply,map_smul,smul_sub]
  dsimp only
  rw [e]
  refine (mat_op _).trans ((norm_sum_le _ _).trans ?_)
  rw [← card_univ (α := X),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => ?_
  have h : ‖f y‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (single_le_sum (f := fun j => ‖f j‖^2) (fun _ _ => sq_nonneg _) (mem_univ y)).trans norm
  rw [norm_tmul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (fix y)

theorem sample_move (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 ≤ δ)
    (a : TracksTest b v V ε)
    (fix : ∀ i j, ‖V (probe b (u i) j)-probe b (u i) j‖ ≤ δ) :
    ‖op V * mat (sampled u v) - mat (sampled u v)‖ ≤
      ((Fintype.card D:ℝ)^Fintype.card I)^2 *
        (ε + (Fintype.card D:ℝ)^Fintype.card I*Fintype.card I*δ) := by
  rw [grouped b]
  refine (group_move norm (test_column norm dp a fix)).trans_eq ?_
  rw [Fintype.card_fun,Nat.cast_pow]
  ring

end Sketch
end BGT.Gap.Power.Rotations
