/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PackingUpgrade

/-! Reprice the cover at each step while keeping both the word length and the dimension bound fixed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
  {W D : Finset (E ≃ₗᵢ[ℝ] E)} {B : Finset (E →L[ℝ] E)}
  {n H c m p q a b : ℕ}

variable {t r i j l h d : ℕ}

set_option exponentiation.threshold 25000000
def FixedScales (t r d l j : ℕ) : Prop :=
  ∀ i, i < j → ∀ u, AtScale t r i u →
    LimitedPacking (2^(t^(l+j+1))) (t^d) (2^(u^(2*r))) (u^(2*r+4))

theorem fixed_grow (g : CenterCover W (2^(t^h)) B)
    (fine : ((↑(2^(t^h) : ℕ):ℝ)^100)⁻¹ ≤ 1/4000)
    (big : 4 ≤ t) (pos : 0 < r) (width : 2*r+1 ≤ t)
    (many : j ≤ t) (room : l+j+2 ≤ h)
    (dim : finrank ℝ E ≤ t^d) (sep : Packed W)
    (start : 2^(t^(2*r)) ≤ W.card)
    (test : FixedScales t r d l j) (hi : i ≤ j) :
    ∃ u : ℕ, AtScale t r i u ∧ ∃ D ⊆ (symmetric W)^(stageLength t l j i),
      Packed D ∧ 2^(u^(2*r)) ≤ D.card := by
  induction i with
  | zero =>
    refine ⟨t,first_scale _ _,W,?_,sep,start⟩
    rw [stage_start,pow_one]
    exact fun x hx => mem_insert_of_mem (mem_union_left _ hx)
  | succ i ih =>
    obtain ⟨u,a,F,sub,s,k⟩ := ih (by omega)
    obtain ⟨v,b⟩ := find_scale pos width (i+1)
    have q : stageLength t l j i * 2^(t^(l+j+1)) ≤ stageLength t l j (i+1) := by
      unfold stageLength
      rw [← pow_add,Nat.succ_mul]
    have o := q.trans (stage_fits big many room hi)
    have y := (Nat.le_mul_of_pos_left _ (by unfold stageLength; positivity)).trans o
    obtain ⟨V,w,z,f⟩ := g.step fine (by positivity) y o
      dim (test i hi u a) sub s k
    refine ⟨v,b,V,w.trans (pow_subset_pow_right (mem_insert_self _ _) q),z,?_⟩
    exact (Nat.pow_le_pow_right (by decide) (a.next b big)).trans f.le

theorem fixed_upgrade {t r j l h d : ℕ} (big : 4 ≤ t) (pos : 0 < r)
    (width : 2*r+1 ≤ t) (many : j ≤ t) (room : l+j+2 ≤ h)
    (endpt : d < r+j) (test : FixedScales t r d l j) :
    RotationPacking (2^(t^h)) (t^d) (2^(t^(2*r))) := by
  intro E _ _ _ _ W B dim size sep cent cover
  by_contra! start
  have g : CenterCover W (2^(t^h)) B := ⟨cent,cover⟩
  have fine := power_precision (h := h) big
  obtain ⟨u,a,D,sub,z,k⟩ := fixed_grow g fine big pos width many room dim sep start test le_rfl
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (a.last big endpt)).not_ge
    (k.trans ((g.limit fine (stage_fits big many room le_rfl) sub z).trans size))

end Sketch
end BGT.Gap.Power.Rotations
