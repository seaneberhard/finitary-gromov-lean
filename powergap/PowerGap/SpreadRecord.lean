/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadReady
public import PowerGap.SquareRecord
public import PowerGap.StepRecord

/-! A compression record may be used for products that move the exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000


variable [FiniteDimensional ℝ E] {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
  {i h : ℕ} {big : 6000001 ≤ t}

theorem compressed_fibre {L : Type} [Finite L] {U : Finset I} {s : Finset L} {V : L → Rot E}
    (p : Ready big i h U R J K)
    (rank : finrank ℝ P ≤ 4*t^(splitSize t (finrank ℝ E)))
    (many : 2^(finrank ℝ E*t^1535989) < s.card) :
    ∃ D ⊆ s, 2^(finrank ℝ E*t^1535988) < D.card ∧
      ∀ u ∈ D, ∀ w ∈ D, RecordedPair P (V u) (V w) (tower t 3)⁻¹ := by
  let F := fun a => compression P (V a)
  let δ := (tower t 3)⁻¹
  have bound : cost s F δ ≤ 2^(finrank ℝ E*t^1535968) := by
    have u := stable_charge big (Nat.zero_le (t^1535939)) (stable_square big p.rank rank)
    rw [zero_mul,mul_zero,add_zero,sq] at u
    apply le_trans (compression_cost P s V (t^3))
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 3 ≤ 10)) _)) u
  obtain ⟨g,B,c⟩ := realization s F δ
  have u : finrank ℝ E*t^1535968+finrank ℝ E*t^1535988 ≤ finrank ℝ E*t^1535989 := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (power_add (by omega) (by decide) (by decide))
  obtain ⟨D,inc,large,same⟩ := step_partition g
    ((Nat.mul_le_mul_right (2^(finrank ℝ E*t^1535988)) (B.trans bound)).trans_lt (by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) u).trans_lt many))
  refine ⟨D,inc,large,?_⟩
  intro a ha b hb x hx
  by_cases w : a=b
  · subst b
    rw [sub_self,_root_.norm_zero]
    exact mul_nonneg (inv_pos.mpr (tower_pos _ _)).le (norm_nonneg _)
  have e := c _ (inc ha) _ (inc hb) w (same a ha b hb)
  exact ((F a-F b).le_opNorm (⟨x,hx⟩ : P)).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))

theorem spread_fibre (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (many : 2^(finrank ℝ E*t^1535989) < S.card) :
    ∃ A ⊆ S, 2^(finrank ℝ E*t^1535988) < A.card ∧
      ∀ u ∈ A, ∀ w ∈ A, RecordedPair (forbidden J K Q) u w (tower t 3)⁻¹ := by
  obtain ⟨D,a,b,c⟩ := compressed_fibre (V := fun x : S => x.val) (s := S.attach) p
    ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ d.rank)) (by simpa using many)
  refine ⟨D.image Subtype.val,?_,?_,?_⟩
  · intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact w.property
  · rwa [card_image_of_injective _ Subtype.val_injective]
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact c _ hx _ hy

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
