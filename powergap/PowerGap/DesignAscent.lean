/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AscentPrecision
public import PowerGap.ScoreOdds
public import PowerGap.ScoreCeiling

/-! One quantitative step on a separated subfamily using the same conjugation law and the same net in every round. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 600001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem Design.ascend_at (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {r₀ : ℕ} (low : 1 ≤ r₀) (top : r₀ ≤ 199200)
    (prec : 64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t r₀)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card) (start : 10*invPower t r₀ ≤ meanScore a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      2*meanScore a*(1+meanScore a)-19*invPower t r₀ <
        (1+meanScore a)^2*meanScore f := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,m⟩ := Design.middle p d ne
  obtain ⟨g,into,cl⟩ := orbit_round big (Ready.has_one p) (relatives_inv _ _) o hu sub
  have ep := invPower_pos big r₀
  have h' : invPower t r₀ ≤ 1 :=
    (invPower_tiny big low).trans (by norm_num)
  have b' : c.card^2 ≤ 2^(2*k)*(a ×ˢ a).card := by
    rw [card_product, two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq c.card).le.trans (Nat.mul_le_mul size size)
  exact mean_ascent ne (fun _ hx _ hy l => o.apart _ (sub hx) _ (sub hy) l)
    (last_room big (t^32)) ((score_resolution big (t^32) p.dim).trans (invPower_mono big top)) h' ep start cl into
    (by positivity) b'
    ((ascent_pay big k).trans (mul_le_mul_of_nonneg_left (invPower_mono big top) (by norm_num)))
    (m.trans (add_le_add_right prec _))

theorem Design.accurate (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K) :
    64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t 2000 := by
  have dim : power t 215200 ≤ dR E := by
    refine (power_mono big (by decide : 215200 ≤ 215398)).trans ?_
    unfold power dR; exact_mod_cast p.rank
  have rank : dR Q ≤ power t 199200 := by
    refine le_trans ?_ (power_mono big (by decide : 199100 ≤ 199200))
    unfold power dR; exact_mod_cast d.rank
  exact score_precision big dim rank

theorem Design.ascend (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card) (start : 10*invPower t 2000 ≤ meanScore a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      2*meanScore a*(1+meanScore a)-19*invPower t 2000 <
        (1+meanScore a)^2*meanScore f :=
  Design.ascend_at p d (by decide) (by decide) (Design.accurate p d) o sub ne size start

end Sketch
end BGT.Gap.Power.Rotations
