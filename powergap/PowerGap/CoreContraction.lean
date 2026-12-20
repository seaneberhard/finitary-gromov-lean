/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreAverage
public import PowerGap.AlternatingWord

/-! A contraction pointwise almost fixed by a short family of products. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)]

theorem core_contraction (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (short : ∀ k ≤ m, ∀ V ∈ C^k, ‖vec (op V-1)‖^2 ≤ a) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ a ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  by_contra! bad
  have descend (k : ℕ) (le : k ≤ m) : ∃ A : E →L[ℝ] E,
      ‖A‖ ≤ 1 ∧ ‖vec A‖^2 + k*δ^2/4 ≤ finrank ℝ E ∧
      ∀ j : ℕ, j+k ≤ m → ∀ V ∈ C^j, ‖vec (op V*A-1)‖^2 ≤ a := by
    induction k with
    | zero =>
      refine ⟨1,opNorm_le_bound _ zero_le_one (fun x => by simp),by simp [vec_id_sq],?_⟩
      intro j h V v
      rw [mul_one]
      exact short j (by omega) V v
    | succ k ih =>
      obtain ⟨A,f,p,q⟩ := ih (by omega)
      have g := q 0 (by omega) 1 (by rw [pow_zero,Finset.mem_one])
      rw [map_one,one_mul] at g
      obtain ⟨V,v,d⟩ := bad A f g
      rw [sub_mul,one_mul] at d
      have i := blend_save V A pos (d.trans_le (norm_lt_vec _))
      refine ⟨blend (op V*A) A,?_,?_,?_⟩
      · rw [blend,norm_smul,Real.norm_of_nonneg (by norm_num)]
        have r := (norm_add_le (op V*A) A).trans (add_le_add (mul_small (norm_op V) f) f)
        linarith only [r]
      · rw [Nat.cast_succ]
        linarith only [p,i]
      intro j hj W w
      refine blend_step _ _ _ ?_ (q j (by omega) W w)
      rw [← mul_assoc,← map_mul]
      exact q (j+1) (by omega) _ (by rw [pow_succ]; exact mul_mem_mul w v)
  obtain ⟨A,_,p,_⟩ := descend m le_rfl
  linarith only [p,many,sq_nonneg ‖vec A‖]

end Sketch
end BGT.Gap.Power.Rotations
