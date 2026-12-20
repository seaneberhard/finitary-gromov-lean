/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreMidpoint

/-! Finding an almost invariant average while preserving arbitrary midpoint-closed tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_blend_bound (u : ‖A‖ ≤ a) (v : ‖B‖ ≤ a) : ‖blend A B‖ ≤ a := by
  rw [blend,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_add_le A B,u,v]

variable [Nontrivial E]

theorem probe_blend (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (P : (E →L[ℝ] E) → Prop) (closed : ∀ A B, P A → P B → P (blend A B))
    (short : ∀ k ≤ m, ∀ V ∈ C^k, P (op V)) :
    ∃ A : E →L[ℝ] E, P A ∧ ∀ V ∈ C, ‖op V*A-A‖ ≤ δ := by
  by_contra! bad
  have descend (k : ℕ) (le : k ≤ m) : ∃ A : E →L[ℝ] E,
      ‖vec A‖^2 + k*δ^2/4 ≤ finrank ℝ E ∧
      ∀ j : ℕ, j+k ≤ m → ∀ V ∈ C^j, P (op V*A) := by
    induction k with
    | zero =>
      refine ⟨1, by simp [vec_id_sq],?_⟩
      intro j h V v
      rw [mul_one]
      exact short j (by omega) V v
    | succ k ih =>
      obtain ⟨A,p,q⟩ := ih (by omega)
      have g := q 0 (by omega) 1 (by rw [pow_zero,Finset.mem_one])
      rw [map_one,one_mul] at g
      obtain ⟨V,v,d⟩ := bad A g
      have i := blend_save V A pos (d.trans_le (norm_lt_vec _))
      refine ⟨blend (op V*A) A,?_,?_⟩
      · rw [Nat.cast_succ]
        linarith only [p,i]
      intro j hj W w
      rw [show op W * blend (op V*A) A = blend (op (W*V)*A) (op W*A) by
        rw [blend,blend,map_mul,mul_smul_comm,mul_add,mul_assoc]]
      exact closed _ _ (q (j+1) (by omega) _ (by rw [pow_succ]; exact mul_mem_mul w v))
        (q j (by omega) W w)
  obtain ⟨A,p,_⟩ := descend m le_rfl
  linarith only [p,many,sq_nonneg ‖vec A‖]

end Sketch
end BGT.Gap.Power.Rotations
