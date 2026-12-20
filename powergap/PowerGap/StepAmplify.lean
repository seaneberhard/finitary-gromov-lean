/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StairPacking
public import PowerGap.CoarseLetters
public import PowerGap.StepRise
public import PowerGap.StepRecord

/-! First increase the separation of letters fixing the exceptional space. Then use uniform mixing. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 600001 ≤ t}
set_option exponentiation.threshold 1500000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem step_amplify {x y : ℕ} (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (small : 1200 ≤ x) (large : x ≤ 59000) (eq : y = x-min 17500 ((x-11)/3))
    (mix : Mixes law (invPower t (y+y/40+10)))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(finrank ℝ E*t^202396) < s.card) (j : ℕ) :
    ∃ f ⊆ (relatives S R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^202210) < f.card := by
  let := Ready.nontrivial p
  let D := relatives S R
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
    (fun _ lo hi => step_rise (d := min 17500 ((x-11)/3)) big (by omega) (by omega) rfl (by omega)
      lo hi p d frozen (by omega)) Subset.rfl apart
    ((pack_cost big finrank_pos (by decide : 202390+5 ≤ 202395)).trans_lt bound)
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
      (by omega : 2*q ≤ m+m) (short _ hz)) ha
  have sep₂ : Separated id a (invPower t y) := fa
  obtain ⟨f,sf,af,cf⟩ := stair_amplify (d := y/40) (j := 35) (k := 202210) big
    (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    finrank_pos ha ia (relatives_block sym sa) v mix Subset.rfl sep₂ ca
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one ((stair_length big q 35).trans
    (orbit_poly big q j (72001+36*36001) (by decide)))

end Sampling
end Sketch
end BGT.Gap.Power.Rotations
