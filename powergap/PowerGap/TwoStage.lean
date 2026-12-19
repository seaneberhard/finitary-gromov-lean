/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WideWords

/-! Two applications of the packing lemma, with a common bound on the mean of the conjugation action. -/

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
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
theorem block_amplify {l : ℕ} (big : 600001 ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t 43780))
    (sub : s ⊆ S) (sep : Separated R s (invPower t 32440))
    (many : 2^(l*t^(k+10)) < s.card) (j : ℕ) :
    ∃ f ⊆ D^(orbitLength t q j), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  have tp : 0 < t := by omega
  have u := amplify (invPower_pos big 21890) (invPower_pos big 32440)
    (scale_span big (by decide) (by omega)) one sym (by omega : 1 ≤ m) diff short
    (fun _ lo hi => wide_shell big lo hi mix q) sub sep
    ((pack_cost big dp (by omega : k+5+5 ≤ k+10)).trans_lt many)
  obtain ⟨a,sa,fa,ca⟩ := u
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
      (by omega : 2*q ≤ m+m) (short _ hz)) ha
  have y : Separated id a (invPower t 21890) := fa
  have w := amplify (invPower_pos big 100) (invPower_pos big 21890)
    (scale_span big (by decide) (by omega)) ha ia (pow_pos tp 43781 : 1 ≤ t^43781)
    (relatives_block sym sa) v (fun _ lo hi => regular_shell big le_rfl lo hi mix)
    Subset.rfl y ((pack_cost big dp (le_refl (k+5))).trans_lt ca)
  obtain ⟨f,sf,af,cf⟩ := w
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (block_length big q j)

omit [Finite I] in
theorem direct_amplify {l : ℕ} (big : 600001 ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t 32000))
    (sub : s ⊆ S) (sep : Separated R s (invPower t 16000))
    (many : 2^(l*t^(k+5)) < s.card) (j : ℕ) :
    ∃ f ⊆ D^(orbitLength t q j), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  have tp : 0 < t := by omega
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
      (by omega : 2*q ≤ m+m) (short _ hz)) ha
  have rel : relatives S R ⊆ A := by
    refine diff.trans ?_
    simpa only [pow_one] using pow_subset_pow_right one (by omega : 1 ≤ m+m)
  have w := amplify (invPower_pos big 100) (invPower_pos big 16000)
    (scale_span big (by decide) (by omega)) ha ia (pow_pos tp 43781 : 1 ≤ t^43781)
    rel v (fun _ lo hi => regular_shell big (by decide : 16000 ≤ 21890) lo hi mix)
    sub sep ((pack_cost big dp (le_refl (k+5))).trans_lt many)
  obtain ⟨f,sf,af,cf⟩ := w
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one (block_length big q j)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
