/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeList

/-! Simultaneous tests for all vectors with an explicit length bound. -/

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
theorem probe_fixed (e : ‖op V*A-A‖ ≤ δ) (z : ‖F‖ ≤ a)
    (f : ‖F x-(1-A : E →L[ℝ] E) x‖ ≤ ε) :
    ‖op V x-x‖ ≤ (2*a+δ)*‖x‖+2*ε := by
  have c := (F.le_opNorm x).trans (mul_le_mul_of_nonneg_right z (norm_nonneg _))
  have g : ‖x-A x‖ ≤ ε+a*‖x‖ := by
    rw [norm_sub_rev] at f
    exact (norm_le_norm_sub_add ((1-A : E →L[ℝ] E) x) (F x)).trans (add_le_add f c)
  have r := ((op V*A-A).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  rw [sub_apply,mul_apply_eq_comp] at r
  have u : ‖op V x-op V (A x)‖ ≤ ε+a*‖x‖ := by
    rw [← map_sub,op_apply,LinearIsometryEquiv.norm_map]
    exact g
  have h := norm_sub_le_norm_sub_add_norm_sub (op V x) (op V (A x)) x
  have w := norm_sub_le_norm_sub_add_norm_sub (op V (A x)) (A x) x
  rw [norm_sub_rev (A x)] at w
  linarith only [u,g,r,h,w]

variable [Nontrivial E]

theorem probe_detect {μ : ℝ} (one : 1 ∈ C) (pos : 0 ≤ δ) (mp : 1 ≤ m)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (pp : 0 ≤ μ) (more : 4*(finrank ℝ E : ℝ) < l*μ^2)
    (ap : 0 ≤ a) (en : (3/4:ℝ)^j*((finrank ℝ E:ℝ)*2^2) +
       (finrank ℝ E)*(l*δ+j*δ)^2 ≤ a^2) :
    ∃ s ⊆ C^(m^j), s.card ≤ j ∧ ∀ (x : E) (ε : ℝ), 0 ≤ ε →
      (∀ V ∈ s, ‖op V x-x‖ ≤ ε) → ∀ V ∈ C, ‖op V x-x‖ ≤ (2*a+μ)*‖x‖ + 2*(j*ε) := by
  obtain ⟨A,p,q,g⟩ := probe_seed C pp more
  have z : ‖(1-A : E →L[ℝ] E)‖ ≤ 2 := by
    have b := norm_sub_le (1 : E →L[ℝ] E) A
    rw [norm_one] at b
    linarith only [p,b]
  have init (B : E →L[ℝ] E) (h : ∀ V ∈ C, ‖op V*B-B‖ ≤ δ) :
      ‖(1-A)*B‖ ≤ l*δ := by
    rw [sub_mul,one_mul,norm_sub_rev]
    exact g B _ pos h
  obtain ⟨s,sub,card,F,_,v,_,fit⟩ := probe_list one pos mp many z init (by positivity) j
  have b := (vec_bound (1-A)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) z 2) (by positivity))
  have f := (norm_lt_vec F).trans (le_of_sq_le_sq (v.trans (le_trans
    (add_le_add_left (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (3/4:ℝ)^j)) _) en)) ap)
  exact ⟨s,sub,card,fun x ε ep h V u => probe_fixed (q V u) f (fit x ε ep h)⟩

end Sketch
end BGT.Gap.Power.Rotations
