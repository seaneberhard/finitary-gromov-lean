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

theorem Design.ascend (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card) (start : 10*invPower t 80000 ≤ meanScore a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      2*meanScore a*(1+meanScore a)-19*invPower t 80000 <
        (1+meanScore a)^2*meanScore f := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,m⟩ := Design.middle p d ne
  obtain ⟨g,into,cl⟩ := orbit_round big (Ready.has_one p) (relatives_inv _ _) o hu sub
  have ep := invPower_pos big 80000
  have dim : power t 260000 ≤ dR E := by
    refine (power_mono big (by decide : 260000 ≤ 287498)).trans ?_
    unfold power dR; exact_mod_cast p.rank
  have rank : dR Q ≤ power t 170000 := by
    refine le_trans ?_ (power_mono big (by decide : 126000 ≤ 170000))
    unfold power dR; exact_mod_cast d.rank
  have h' : invPower t 80000 ≤ 1 :=
    (invPower_tiny big (by decide)).trans (by norm_num)
  have b' : c.card^2 ≤ 2^(2*k)*(a ×ˢ a).card := by
    rw [card_product, two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq c.card).le.trans (Nat.mul_le_mul size size)
  exact mean_ascent ne (fun _ hx _ hy l => o.apart _ (sub hx) _ (sub hy) l)
    (last_room big j) (score_resolution big j p.dim) h' ep start cl into
    (by positivity) b' (ascent_pay big k) (m.trans (add_le_add_right (score_precision big dim rank) _))

end Sketch
end BGT.Gap.Power.Rotations
