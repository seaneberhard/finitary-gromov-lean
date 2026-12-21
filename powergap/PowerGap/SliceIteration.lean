/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceExclusion

/-! A finite doubling argument chooses a conjugate with large relative displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

variable [Nontrivial E] {N : ℕ}

theorem slice_iteration (p : PulseData μ t Q J K b) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (central : ∀ i, ∀ U ∈ S^i, Commute J (op U))
    (cap : SmallPacking (S^(16*N)) k m δ)
    (valid : ∀ a ≥ ζ, ∃ ε q, SliceRoom E Q J K t n k m h a b ε δ q)
    (len : L+4*j+2 ≤ N) (yn : Y ∈ S^L) (bound : ‖offset Y‖ ≤ h)
    (l : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (lo : ζ ≤ ‖offLine J K (offset Y) x‖)
    (rise : h < 2^j*‖offLine J K (offset Y) x‖) : False := by
  induction j generalizing L Y x with
  | zero =>
    rw [pow_zero,one_mul] at rise
    exact rise.not_ge ((offLine_norm _ _ _ u).trans bound)
  | succ j ih =>
    let a := ‖offLine J K (offset Y) x‖
    obtain ⟨ε,q,g⟩ := valid a lo
    refine g.excludes p one sym ?_ short yn (by omega : L+2 ≤ N) cap l u rfl
    intro V v
    have vo : V⁻¹*Y*V ∈ S^(L+4) := by
      have i := mul_mem_mul (mul_mem_mul (word_inv sym v) yn) v
      rw [← pow_add,← pow_add,show 2+L+2 = L+4 by omega] at i
      exact i
    have b₁ : ‖offset (V⁻¹*Y*V)‖ ≤ h := by
      rw [offset,shift_back]
      exact (back_bound _ _).trans bound
    have test : GoodColumns J K Q (offset (V⁻¹*Y*V)) (2*a) := by
      intro y m v₁
      by_contra! bad
      have i : a ≤ 2*a := by unfold a; linarith only [norm_nonneg (offLine J K (offset Y) x)]
      refine ih (by omega : L+4+4*j+2 ≤ N) vo b₁ m v₁ (lo.trans (i.trans bad.le)) ?_
      rw [pow_succ,mul_assoc] at rise
      exact rise.trans_le (mul_le_mul_of_nonneg_left bad.le (by positivity))
    have dim := p.dim
    rw [show 26*a = 13*(2*a) by ring]
    exact test.fit_rotation p.scalar (by unfold a; positivity) (by omega) b₁ (central _ _ vo)

end Sketch
end BGT.Gap.Power.Rotations
