/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdaptiveBudget
public import PowerGap.AdaptiveSquare

/-! Commutators with a dimension dependent error move the trace out of the near-scalar range at polynomial cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem Design.adaptive_advance (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n)
    (start : invPower t 1 ≤ tau (op V)) (deficit : invPower t (e-((Rotations.splitAt e)+10)) ≤ 1-bias J V)
    (k : ℕ) :
    ∃ m, m+4*q ≤ 2^k*(n+4*q) ∧ ∃ W ∈ (relatives s₀ R)^m, invPower t 1 ≤ tau (op W) ∧
      (bias J W ≤ 1/100 ∨ (1+1/200)^k*invPower t (e-((Rotations.splitAt e)+10)) ≤ 1-bias J W) := by
  induction k with
  | zero => exact ⟨n,by simp,V,v,start,Or.inr (by simpa using deficit)⟩
  | succ k ih =>
    obtain ⟨m,c,W,w,b,h⟩ := ih
    by_cases a : bias J W ≤ 1/100
    · exact ⟨m,c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ _))),W,w,b,Or.inl a⟩
    have s := h.resolve_left a
    have g : invPower t (e-((Rotations.splitAt e)+10)) ≤ 1-bias J W :=
      (le_mul_of_one_le_left (invPower_pos big _).le (one_le_pow₀ (by norm_num))).trans s
    obtain ⟨Z,z,kz,up⟩ := d.adaptive_square scale p w (not_le.mp a)
    refine ⟨_,length_twice c,Z,z,kz,Or.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left s (by norm_num)).trans
      (adaptive_gain big (le_trans (by decide) scale.lo) g (le_of_not_ge a) up)

theorem Design.adaptive_stop (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n)
    (b : 1/100 < bias J V) (deficit : arcThreshold t e ^ 2 ≤ 1-bias J V) :
    ∃ m, m+4*q ≤ 2^arcSteps t*(2*n+4*q+4*q) ∧ ∃ W ∈ (relatives s₀ R)^m,
      invPower t 1 ≤ tau (op W) ∧ bias J W ≤ 1/100 := by
  have g := (initial_deficit big e).trans deficit
  obtain ⟨Z,z,kz,up⟩ := d.adaptive_square scale p v b
  have hi : invPower t (e-((Rotations.splitAt e)+10)) ≤ 1-bias J Z :=
    (g.trans (le_mul_of_one_le_left ((invPower_pos big _).le.trans g)
      (by norm_num : (1:ℝ) ≤ 1+1/200))).trans
        (adaptive_gain big (le_trans (by decide) scale.lo) g b.le up)
  obtain ⟨m,c,W,w,a,f⟩ := d.adaptive_advance scale p z kz hi (arcSteps t)
  refine ⟨m,c,W,w,a,f.resolve_right ?_⟩
  have y := (invPower_pos big _).trans_le (a.trans (real_le_bias J _))
  have dim := scale.hi
  have splitLo := splitSize_lo t (finrank ℝ E)
  rw [scale.split_eq] at splitLo
  have l := (enough_arc big).trans (mul_le_mul_of_nonneg_left
    (invPower_mono big (by clear * - dim splitLo; omega : e-((Rotations.splitAt e)+10) ≤ 1500000)) (by positivity))
  linarith only [l,y]

end Sketch
end BGT.Gap.Power.Rotations
