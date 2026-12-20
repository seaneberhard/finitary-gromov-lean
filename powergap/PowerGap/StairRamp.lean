/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StairAmplify

/-! Four geometrically increasing steps before the remaining equal increments. -/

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
variable {t : ℕ} {big : 2400001 ≤ t}
set_option exponentiation.threshold 4800000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
theorem stair_ramp_32 {l x w : ℕ} (big : 2400001 ≤ t)
    (small : 776 ≤ x) (large : x ≤ 140000) (fit : x+(x+31)/32+10 ≤ w)
    (span : x ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t w))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+5*33)) < s.card) :
    ∃ f ⊆ D^(stairLength t q 32), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  let d := (x+31)/32
  let y := x-d
  have eq : x = y+d := by unfold y; omega
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  obtain ⟨a,sa,fa,ca⟩ := amplify (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) span) one sym (by omega : 1 ≤ m) diff short
    (fun _ lo hi => stair_shell big (by omega) (by omega : d ≤ 5900) rfl eq fit lo hi mix q) sub sep
    ((pack_cost big dp (by omega : k+5*32+5 ≤ k+5*33)).trans_lt many)
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
      (by omega : 2*q ≤ m+m) (short _ hz)) ha
  have sep₂ : Separated id a (invPower t y) := fa
  obtain ⟨f,sf,af,cf⟩ := stair_amplify (d := y/36) (j := 31) (k := k) big
    (by omega) (by omega) (by omega) (by omega)
    (by omega : y+y/36+10 ≤ w) (by omega) (by omega) dp
    ha ia (relatives_block sym sa) v mix Subset.rfl sep₂ ca
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (stair_length big q 31)

omit [Finite I] in
theorem stair_ramp_33 {l x w : ℕ} (big : 2400001 ≤ t)
    (small : 789 ≤ x) (large : x ≤ 140000) (fit : x+(x+63)/64+10 ≤ w)
    (span : x ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t w))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+5*34)) < s.card) :
    ∃ f ⊆ D^(stairLength t q 33), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  let d := (x+63)/64
  let y := x-d
  have eq : x = y+d := by unfold y; omega
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  obtain ⟨a,sa,fa,ca⟩ := amplify (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) span) one sym (by omega : 1 ≤ m) diff short
    (fun _ lo hi => stair_shell big (by omega) (by omega : d ≤ 5900) rfl eq fit lo hi mix q) sub sep
    ((pack_cost big dp (by omega : k+5*33+5 ≤ k+5*34)).trans_lt many)
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
      (by omega : 2*q ≤ m+m) (short _ hz)) ha
  have sep₂ : Separated id a (invPower t y) := fa
  obtain ⟨f,sf,af,cf⟩ := stair_ramp_32 (k := k) big
    (by omega) (by omega) (by omega : y+(y+31)/32+10 ≤ w) (by omega) dp
    ha ia (relatives_block sym sa) v mix Subset.rfl sep₂ ca
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (stair_length big q 32)

omit [Finite I] in
theorem stair_ramp_34 {l x w : ℕ} (big : 2400001 ≤ t)
    (small : 796 ≤ x) (large : x ≤ 140000) (fit : x+(x+127)/128+10 ≤ w)
    (span : x ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t w))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+5*35)) < s.card) :
    ∃ f ⊆ D^(stairLength t q 34), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  let d := (x+127)/128
  let y := x-d
  have eq : x = y+d := by unfold y; omega
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  obtain ⟨a,sa,fa,ca⟩ := amplify (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) span) one sym (by omega : 1 ≤ m) diff short
    (fun _ lo hi => stair_shell big (by omega) (by omega : d ≤ 5900) rfl eq fit lo hi mix q) sub sep
    ((pack_cost big dp (by omega : k+5*34+5 ≤ k+5*35)).trans_lt many)
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
      (by omega : 2*q ≤ m+m) (short _ hz)) ha
  have sep₂ : Separated id a (invPower t y) := fa
  obtain ⟨f,sf,af,cf⟩ := stair_ramp_33 (k := k) big
    (by omega) (by omega) (by omega : y+(y+63)/64+10 ≤ w) (by omega) dp
    ha ia (relatives_block sym sa) v mix Subset.rfl sep₂ ca
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (stair_length big q 33)

omit [Finite I] in
theorem stair_ramp {l x w : ℕ} (big : 2400001 ≤ t)
    (small : 800 ≤ x) (large : x ≤ 140000) (fit : x+(x+255)/256+10 ≤ w)
    (span : x ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t w))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+5*36)) < s.card) :
    ∃ f ⊆ D^(stairLength t q 35), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  let d := (x+255)/256
  let y := x-d
  have eq : x = y+d := by unfold y; omega
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  obtain ⟨a,sa,fa,ca⟩ := amplify (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) span) one sym (by omega : 1 ≤ m) diff short
    (fun _ lo hi => stair_shell big (by omega) (by omega : d ≤ 5900) rfl eq fit lo hi mix q) sub sep
    ((pack_cost big dp (by omega : k+5*35+5 ≤ k+5*36)).trans_lt many)
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
      (by omega : 2*q ≤ m+m) (short _ hz)) ha
  have sep₂ : Separated id a (invPower t y) := fa
  obtain ⟨f,sf,af,cf⟩ := stair_ramp_34 (k := k) big
    (by omega) (by omega) (by omega : y+(y+127)/128+10 ≤ w) (by omega) dp
    ha ia (relatives_block sym sa) v mix Subset.rfl sep₂ ca
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (stair_length big q 34)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
