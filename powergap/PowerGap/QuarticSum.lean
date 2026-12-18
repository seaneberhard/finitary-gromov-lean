/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DisjointQuartets

/-! A fourth power estimate by splitting the summands, with no expansion of the repeated-index terms. -/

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

theorem quartic_sum_bound (p : PosFamily A θ)
    (tt : 0 ≤ θ) (pd : 0 ≤ δ) (extra : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^4*δ ≤ c^4)
    (distinct : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
      ‖A i * (A j * (A k * A l))‖ ≤ δ) :
    ‖∑ i, A i‖ ≤ 10^8*θ+10*c := by
  classical
  by_contra! h
  obtain ⟨x,one,e⟩ := p.attain h (by positivity)
  let q := ‖∑ i, A i‖
  have qp : 0 ≤ q := norm_nonneg _
  have energy : ∑ i, ‖A i x‖^2 ≤ (q/10000)^2 := by
    refine (p.energy one e).trans ?_
    change 10^8*θ+10*c < q at h
    change θ*q ≤ _
    linarith only [mul_le_mul_of_nonneg_right h.le qp,mul_nonneg extra qp]
  have sum : ∑ i, A i x = q • x := by rw [← sum_apply]; exact e
  obtain ⟨a,b,d,s,ab,ad,bd,as',bs,ds,u,v,w,z⟩ := quarter_action (fun i => A i x)
    (by positivity : 0 ≤ q/10000) energy sum
  rw [← sum_apply] at u v w z
  have l := quarter_product qp one (p.portion a) (p.portion b) (p.portion d) u v w z
  have g := (disjoint_quartets pd ab ad bd as' bs ds distinct).trans fit
  have s : 10*c < q := lt_of_le_of_lt (by linarith only [tt] : 10*c ≤ 10^8*θ+10*c) h
  linarith only [l,g,pow_lt_pow_left₀ s (by positivity) (by decide : (4:ℕ) ≠ 0),pow_nonneg extra 4]

end Sketch
end BGT.Gap.Power.Rotations
