/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeStep

/-! Repeated contractions giving a short list of model words. -/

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

variable [Nontrivial E]

theorem probe_list (one : 1 ∈ C) (pos : 0 ≤ δ) (mp : 1 ≤ m)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (bound : ‖A‖ ≤ 2)
    (init : ∀ B : E →L[ℝ] E, (∀ V ∈ C, ‖op V*B-B‖ ≤ δ) → ‖A*B‖ ≤ a)
    (ap : 0 ≤ a) (j : ℕ) :
    ∃ s ⊆ C^(m^j), s.card ≤ j ∧ ∃ F : E →L[ℝ] E,
      ‖F‖ ≤ 2 ∧ ‖vec F‖^2 ≤ (3/4:ℝ)^j*‖vec A‖^2 + (finrank ℝ E)*(a+j*δ)^2 ∧
      (∀ B : E →L[ℝ] E, (∀ V ∈ C^(m^j), ‖op V*B-B‖ ≤ δ) → ‖F*B‖ ≤ a+j*δ) ∧
      ∀ (x : E) (ε : ℝ), 0 ≤ ε → (∀ V ∈ s, ‖op V x-x‖ ≤ ε) → ‖F x-A x‖ ≤ j*ε := by
  induction j with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,A,bound,?_,?_,?_⟩
    · simp only [pow_zero,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · simpa only [pow_zero,pow_one,Nat.cast_zero,zero_mul,add_zero] using init
    · intro x ε ep f
      simp
  | succ j ih =>
    obtain ⟨s,sub,card,F,p,z,h,k⟩ := ih
    obtain ⟨l,le,V,v,y⟩ := probe_save F _ pos many h
    have inc : C^(m^j) ⊆ C^(m^(j+1)) :=
      pow_subset_pow_right one (Nat.pow_le_pow_right mp (by omega))
    have vv : V ∈ C^(m^(j+1)) := by
      rw [pow_succ,pow_mul]
      exact pow_subset_pow_right (one_mem_pow one) le v
    refine ⟨insert V s,insert_subset vv (sub.trans inc),
      (card_insert_le _ _).trans (by omega),blend F (F*op V),?_,?_,?_,?_⟩
    · exact probe_blend_bound p (by rw [op_right]; exact p)
    · rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,pow_succ' (3/4:ℝ) j,mul_assoc (3/4:ℝ)]
      exact probe_energy (by positivity) (by positivity) z y _ pos
    · intro B f
      have u := probe_step p (f V vv)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_comm _ δ]
      exact (norm_le_norm_sub_add _ (F*B)).trans
        (add_le_add u (h B fun W w => f W (inc w)))
    · intro x ε ep f
      have u := probe_apply p (f V (mem_insert_self _ _))
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (F x) _).trans
        (add_le_add u (k x ε ep fun W w => f W (mem_insert_of_mem w)))

end Sketch
end BGT.Gap.Power.Rotations
