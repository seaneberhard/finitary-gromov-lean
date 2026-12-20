/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairMatching

/-! On a rich separated family one can increase the squared norm of the mean. Each step squares the loss in cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable [Nontrivial E] {G K : ℕ}

theorem bounded_bucket (h : a.Nonempty) (far : Apart a r) (fine : 2*δ ≤ r)
    (p : √(dR E)*δ ≤ ε) (e : ε ≤ 1)
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ) (Z : Rot E)
    (ne : (bucket a g Z).Nonempty) :
    (𝔼 x ∈ bucket a g Z, pairTest a U x) ≤ 10 := by
  have w : (1+meanScore a)^2 ≤ 4 := by
    apply (pow_le_pow_left₀ (by linarith [meanScore_nonneg a])
      (show 1+meanScore a ≤ 2 by linarith only [meanScore_le h]) 2).trans
    norm_num
  have n := meanScore_le (ne.image (Prod.fst : Rot E × Rot E → Rot E))
  exact ((bucket_data far fine p cl Z).2.2 ne).trans (by
    linarith only [w,mul_le_mul_of_nonneg_left n (sq_nonneg (1+meanScore a)),e])

theorem mean_ascent (h : a.Nonempty) (far : Apart a r) (fine : 2*δ ≤ r)
    (p : √(dR E)*δ ≤ ε) (e : ε ≤ 1) (ep : 0 < ε) (start : 10*ε ≤ meanScore a)
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ)
    (into : ∀ x ∈ a ×ˢ a, g x ∈ c) (k : 0 < K)
    (budget : c.card^2 ≤ G*(a ×ˢ a).card) (pay : 10*G/K ≤ 10*ε)
    (mix : tau (squaredMean a * spun (squaredMean a) U) ≤ (meanScore a)^2+ε) :
    ∃ b ⊆ a, b.Nonempty ∧ c.card ≤ K*b.card ∧
      2*meanScore a*(1+meanScore a)-19*ε < (1+meanScore a)^2*meanScore b := by
  let y := 2*meanScore a*(1+meanScore a)-13*ε
  have yp : 0 ≤ y := by unfold y; nlinarith only [ep,start,sq_nonneg (meanScore a)]
  have m : y + 10*G/K < 𝔼 x ∈ a ×ˢ a, pairTest a U x := by
    rw [mean_test h]
    unfold y
    linarith only [pay,mix,ep]
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into k budget yp
    (fun Z _ => bounded_bucket h far fine p e cl Z) m
  obtain ⟨sub,card,ub⟩ := bucket_data far fine p cl Z
  refine ⟨(bucket a g Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp]

end Sketch
end BGT.Gap.Power.Rotations
