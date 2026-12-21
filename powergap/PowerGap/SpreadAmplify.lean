/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadJump
public import PowerGap.SpreadLength
public import PowerGap.StairPacking
public import PowerGap.CoarseLetters
public import PowerGap.StepRise

/-! Two increases followed by the uniform estimates for the remaining scales. -/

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
theorem spread_amplify {U w : Finset I} {x y z : ℕ} (p : Ready big i h U R J K) (d : Design law Q q t i h U R J K)
    (small : 1200 ≤ x) (large : x ≤ 690301) (eq : y = x-min 185440 ((x-11)/3))
    (zeq : z = max 800 (y-(y-12)/3)) (mix : Mixes law (invPower t (z+z/37+10)))
    (sub : w ⊆ U) (sep : Separated R w (invPower t x))
    (many : 2^(finrank ℝ E*t^1619995) < w.card) (j : ℕ) :
    ∃ f ⊆ (relatives U R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^1619809) < f.card := by
  let := Ready.nontrivial p
  let D := relatives U R
  have one : 1 ∈ D := Ready.has_one p
  have sym : D⁻¹ = D := relatives_inv _ _
  have short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q) := fun _ => atom_word p d
  obtain ⟨u,inc,bound,frozen⟩ := step_record p sub many
    ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ d.rank)) d.stable
  have diff : relatives u R ⊆ D := by
    intro W hw
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨sub (inc ha),sub (inc hb)⟩,rfl⟩
  have apart : Separated R u (invPower t x) :=
    fun a ha b hb => sep a (inc ha) b (inc hb)
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  obtain ⟨a,sa,fa,ca⟩ := amplify_on (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) (by omega)) one sym (by omega : 1 ≤ m) diff short
    (fun _ lo hi => step_rise (d := min 185440 ((x-11)/3)) big (by omega) (by omega) rfl (by omega)
      lo hi p d frozen (by omega)) Subset.rfl apart
    ((pack_cost big finrank_pos (by decide : 1619989+5 ≤ 1619994)).trans_lt bound)
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A := fun z hz =>
    pow_subset_pow_right one (by omega : 2*q ≤ m+m) (short z hz)
  obtain ⟨f,sf,af,cf⟩ := spread_finish p d ha ia v
    (sa.trans (pow_subset_pow_right one (by omega : m ≤ m+m))) (relatives_block sym sa)
    fa ca (by omega) (by omega) zeq mix
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (spread_length big q j)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
