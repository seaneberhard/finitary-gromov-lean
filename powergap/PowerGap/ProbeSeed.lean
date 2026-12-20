/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeBlend
public import PowerGap.WeightedWords

/-! Controlling the action of the starting average on any nearly fixed operator. -/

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

omit [FiniteDimensional ℝ E] in
theorem probe_word_move (fixed : ∀ V ∈ C, ‖op V*B-B‖ ≤ ε) (U : Rot E) (h : U ∈ C^l) :
    ‖op U*B-B‖ ≤ l*ε := by
  induction l generalizing U with
  | zero =>
    rw [pow_zero,Finset.mem_one] at h
    rw [h,map_one,one_mul,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  | succ l ih =>
    rw [pow_succ'] at h
    obtain ⟨V,v,W,w,rfl⟩ := mem_mul.mp h
    rw [map_mul,mul_assoc,Nat.cast_succ,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (op V*B) _).trans
      (add_le_add (by rw [← mul_sub,op_left]; exact ih W w) (fixed V v))

variable [Nontrivial E]

theorem probe_seed (C : Finset (Rot E)) (pos : 0 ≤ δ)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ (∀ V ∈ C, ‖op V*A-A‖ ≤ δ) ∧
      ∀ (B : E →L[ℝ] E) (ε : ℝ), 0 ≤ ε → (∀ V ∈ C, ‖op V*B-B‖ ≤ ε) →
        ‖A*B-B‖ ≤ m*ε := by
  let P := fun A : E →L[ℝ] E => ‖A‖ ≤ 1 ∧ ∀ (B : E →L[ℝ] E) (ε : ℝ),
    0 ≤ ε → (∀ V ∈ C, ‖op V*B-B‖ ≤ ε) → ‖A*B-B‖ ≤ m*ε
  have closed : ∀ A B, P A → P B → P (blend A B) := by
    rintro A B ⟨a,p⟩ ⟨b,q⟩
    refine ⟨probe_blend_bound a b,?_⟩
    intro W x xp fixed
    rw [show blend A B * W-W = blend (A*W-W) (B*W-W) by
      rw [blend,blend,smul_mul_assoc,add_mul]; module]
    exact probe_blend_bound (p W x xp fixed) (q W x xp fixed)
  have short : ∀ k ≤ m, ∀ V ∈ C^k, P (op V) := by
    intro k le V v
    refine ⟨norm_op _,?_⟩
    intro B x xp fixed
    exact (probe_word_move fixed V v).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) xp)
  obtain ⟨A,⟨p,u⟩,v⟩ := probe_blend pos many P closed short
  exact ⟨A,p,v,u⟩

end Sketch
end BGT.Gap.Power.Rotations
