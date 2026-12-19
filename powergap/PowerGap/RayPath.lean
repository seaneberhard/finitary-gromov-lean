/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RaySeed
public import PowerGap.AscentCost

/-! Repeat the projected step until the desired threshold, using the same set of centers at every step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 1200000

variable {A : Type} [Finite A] [DecidableEq (Rot E)] {i h q : ℕ} {big : 600001 ≤ t}
    {S : Finset A} {R : A → Rot E}

variable {a b c : Finset (Rot E)} {j k n e b₀ r ℓ : ℕ}

theorem ray_start_cost (big : 600001 ≤ t) (fit : b₀+b₀+3 ≤ 208500) :
    10^6 * invPower t 208500 ≤ invPower t (b₀+b₀+1) := by
  rw [show (10:ℝ)^6 = 1000*1000 by norm_num,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (invPower_gain big
    (by omega : b₀+b₀+2 < 208500) (by norm_num)) (by norm_num : (0:ℝ) ≤ 1000)).trans
      (invPower_gain big (by omega) (by norm_num))

theorem ray_path (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (o : LargeOrbit (relatives S R) t q j b c)
    (price : c.card ≤ 2^k*b.card) (lo : 3 ≤ ℓ)
    (small : exceptionalRatio P ≤ invPower t (b₀+4))
    (fit : b₀+b₀+3 ≤ 208500) (seed : invPower t (b₀+b₀+1) ≤ rayScore P b) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧
      (invPower t ℓ ≤ rayScore P f ∨
       (1999/1000)^n*invPower t (b₀+b₀+1) ≤ rayScore P f) := by
  induction n with
  | zero =>
    exact ⟨b,Subset.rfl,o.nonempty (Ready.has_one p),price,.inr (by simpa using seed)⟩
  | succ w ih =>
    obtain ⟨a,r,ne,z,g⟩ := ih
    by_cases hit : invPower t ℓ ≤ rayScore P a
    · have y : 2^charges t k w ≤ (2:ℕ)^charges t k (w+1) := by
        rw [charges]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨a,r,ne,z.trans (Nat.mul_le_mul_right _ y),.inl hit⟩
    have f := g.resolve_left hit
    have start := (le_mul_of_one_le_left (invPower_pos big _).le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1999/1000) (n := w))).trans f
    obtain ⟨g,q,v,card,score⟩ := Design.ray_step p d eq o r ne z
      ((ray_start_cost big fit).trans start) (ray_slack big lo small start (lt_of_not_ge hit))
    refine ⟨g,q.trans r,v,card,.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left f (by norm_num)).trans score

theorem ray_finish (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (o : LargeOrbit (relatives S R) t q j b c)
    (price : c.card ≤ 2^k*b.card) (lo : 3 ≤ ℓ)
    (small : exceptionalRatio P ≤ invPower t (b₀+4))
    (fit : b₀+b₀+3 ≤ 208500) (hi : ∀ V ∈ b, invPower t b₀ ≤ tau (op V))
    (len : b₀+b₀+1 ≤ r+ℓ) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k (rounds t r)*f.card ∧
      invPower t ℓ ≤ meanScore f := by
  let := Ready.nontrivial p
  have seed := ray_start big (o.nonempty (Ready.has_one p)) hi small
  obtain ⟨f,z,u,v,y⟩ := ray_path (n := rounds t r) p d eq o price lo small fit seed
  refine ⟨f,z,u,v,le_trans ?_ (ray_score_le P f)⟩
  rcases y with y|y
  · exact y
  refine le_trans ?_ (le_trans (mul_le_mul (rounds_growth t r).le (invPower_mono big len)
    (invPower_pos big _).le (by positivity)) y)
  rw [invPower,invPower,← power_mul t r ℓ,mul_inv,← mul_assoc,mul_inv_cancel₀
    (power_pos big _).ne',one_mul]

end Sketch
end BGT.Gap.Power.Rotations
