/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcStep
public import PowerGap.RayPath

/-! Grow the projected mean from either sign of the trace, using coarse labels. -/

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
  {U V W X Y Z : Rot E} {x y z : E} {law : Law E} {t : ℕ}
  {a b c D : Finset (Rot E)} {M T : E →L[ℝ] E} {δ ε l u r v : ℝ}

set_option exponentiation.threshold 25000000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

omit [DecidableEq (Rot E)] in
theorem arc_seed [Nontrivial E] (P : Submodule ℝ E) (h : a.Nonempty)
    (s : u ≤ |tau (rotMean a)|) :
    u ≤ ‖frame (rayMean P a)‖ + exceptionalRatio P := by
  have j := inner_estimate (frame (rayMean P a)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  have f := (proj_thin P _ (small_rotMean h)).trans
    (show dR P * (dR E)⁻¹ ≤ exceptionalRatio P from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (inv_nonneg.mpr (dR_nonneg _)))
  rw [rayMean,show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,
    mul_sub,mul_one,map_sub] at j
  rw [rayMean,show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,
    mul_sub,mul_one]
  refine s.trans (abs_le.mpr ?_)
  constructor <;> linarith only [abs_le.mp j,abs_le.mp f]

omit [DecidableEq (Rot E)] in
theorem arc_start [Nontrivial E] {b : ℕ} (big : 6000001 ≤ t)
    (h : a.Nonempty) (s : invPower t b ≤ |tau (rotMean a)|)
    (small : exceptionalRatio P ≤ invPower t (b+4)) :
    invPower t (b+b+1) ≤ rayScore P a := by
  have p := arc_seed P h s
  have f := small.trans (invPower_mono big (by omega : b+1 ≤ b+4))
  have k := invPower_gain (c := 2) big (by omega : b < b+1) (by norm_num)
  have l : invPower t b ≤ 2*‖frame (rayMean P a)‖ := by linarith only [p,f,k]
  have z := pow_le_pow_left₀ (invPower_pos big b).le l 2
  rw [sq,invPower_mul,mul_pow] at z
  have g := invPower_gain (c := 4) big (by omega : b+b < b+b+1) (by norm_num)
  unfold rayScore
  linarith only [z,g]

variable {e b₀ r ℓ : ℕ}

theorem arc_path (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (o : ArcOrbit (relatives S R) t q j P b c)
    (price : c.card ≤ 2^k*b.card) (lo : 3 ≤ ℓ)
    (small : exceptionalRatio P ≤ invPower t (b₀+4))
    (fit : b₀+b₀+3 ≤ 1576799) (seed : invPower t (b₀+b₀+1) ≤ rayScore P b) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧
      (invPower t ℓ ≤ rayScore P f ∨
       (15999/8000)^n*invPower t (b₀+b₀+1) ≤ rayScore P f) := by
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
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 15999/8000) (n := w))).trans f
    obtain ⟨g,q,v,card,score⟩ := Design.arc_step p d eq o r ne z
      ((ray_start_cost big fit).trans start) (ray_slack big lo small start (lt_of_not_ge hit))
    refine ⟨g,q.trans r,v,card,.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left f (by norm_num)).trans score

theorem arc_finish (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (o : ArcOrbit (relatives S R) t q j P b c)
    (price : c.card ≤ 2^k*b.card) (lo : 3 ≤ ℓ)
    (small : exceptionalRatio P ≤ invPower t (b₀+4))
    (fit : b₀+b₀+3 ≤ 1576799) (hi : invPower t b₀ ≤ |tau (rotMean b)|)
    (len : b₀+b₀+1 ≤ r+ℓ) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k (rounds t r)*f.card ∧
      invPower t ℓ ≤ meanScore f := by
  let := Ready.nontrivial p
  have seed := arc_start big (o.nonempty (Ready.has_one p)) hi small
  obtain ⟨f,z,u,v,y⟩ := arc_path (n := rounds t r) p d eq o price lo small fit seed
  refine ⟨f,z,u,v,le_trans ?_ (ray_score_le P f)⟩
  rcases y with y|y
  · exact y
  refine le_trans ?_ (le_trans (mul_le_mul (rounds_growth t r).le (invPower_mono big len)
    (invPower_pos big _).le (by positivity)) y)
  rw [invPower,invPower,← power_mul t r ℓ,mul_inv,← mul_assoc,mul_inv_cancel₀
    (power_pos big _).ne',one_mul]

end Sketch
end BGT.Gap.Power.Rotations
