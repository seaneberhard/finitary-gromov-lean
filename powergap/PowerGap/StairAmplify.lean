/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StairLength

/-! Repeat the fixed decrement, doubling the word block at each change of alphabet. -/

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
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
theorem stair_amplify {l x w d : ℕ} (big : 6000001 ≤ t)
    (small : 20 ≤ d) (large : d ≤ 59000) (start : j*d+5*d ≤ x)
    (stop : x ≤ j*d+5*d+39) (fit : x+d+10 ≤ w) (last : 11*d+80 ≤ w)
    (span : x ≤ t) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t w))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+5*(j+1))) < s.card) :
    ∃ f ⊆ D^(stairLength t q j), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  induction j generalizing I R S D s q x with
  | zero =>
    rw [Nat.zero_mul] at stop
    exact amplify (invPower_pos big 100) (invPower_pos big x)
      (scale_span big (by decide) span) one sym (stair_le big _ _) diff short
      (fun _ lo hi => stair_terminal big (by omega) lo hi
        (mixes_relax big mix (by omega)) q) sub sep
      ((pack_cost big dp (le_refl (k+5))).trans_lt many)
  | succ j ih =>
    rw [Nat.succ_mul] at start stop
    let y := x-d
    have eq : x = y+d := by unfold y; omega
    let m := coarseBlock t q
    have lm : 2*q+1 ≤ m := block_short big q
    obtain ⟨a,sa,fa,ca⟩ := amplify (invPower_pos big y) (invPower_pos big x)
      (scale_span big (by omega) span) one sym (by omega : 1 ≤ m) diff short
      (fun _ lo hi => stair_shell big (by omega) large rfl eq fit lo hi mix q) sub sep
      ((pack_cost big dp (by omega : k+5*(j+1)+5 ≤ k+5*(j+1+1))).trans_lt many)
    let A := D^(m+m)
    have ha : 1 ∈ A := one_mem_pow one
    have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
    have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
      intro z hz
      rw [show 2*1=1+1 by decide,pow_add,pow_one]
      simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
        (by omega : 2*q ≤ m+m) (short _ hz)) ha
    have sep₂ : Separated id a (invPower t y) := fa
    obtain ⟨f,sf,af,cf⟩ := ih (x := y) (by omega) (by omega) (by omega) (by omega)
      ha ia (relatives_block sym sa) v Subset.rfl sep₂ ca
    refine ⟨f,sf.trans ?_,af,cf⟩
    unfold A
    rw [← pow_mul]
    exact pow_subset_pow_right one (stair_length big q j)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
