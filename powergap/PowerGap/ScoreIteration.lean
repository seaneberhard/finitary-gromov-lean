/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DesignAscent
public import PowerGap.AscentCost
public import PowerGap.CoarseCeiling

/-! Iteration inside a fixed separated orbit. The ambient net, dimension, word length and resolution never change. -/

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

theorem score_path_at (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {r₀ : ℕ} (low' : 1 ≤ r₀) (top : r₀ ≤ 150000)
    (prec : 64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t r₀)
    (o : LargeOrbit (relatives S R) t q j b c) (seed : u ≤ meanScore b)
    (positive : 10*invPower t r₀ ≤ u) (ep : 0 < ε) (tiny : ε ≤ invPower t 100)
    (gap : 4*resolution t (j+1) ≤ ε) (price : c.card ≤ 2^k*b.card)
    (budget : ∀ w ≤ n, charges t k w+1 ≤ finrank ℝ E*t^236210)
    (vp : 0 ≤ v) (low : v ≤ ε^2/32) (slack : 40000*invPower t r₀ ≤ u*v) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧ u ≤ meanScore f ∧
      ((1999/1000)^n*u)*(1-meanScore f) ≤ meanScore f := by
  induction n with
  | zero =>
    have up := (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (invPower_pos big r₀).le).trans positive
    refine ⟨b,Subset.rfl,o.nonempty (Ready.has_one p),price,seed,?_⟩
    rw [pow_zero,one_mul]
    exact (mul_le_of_le_one_right up (sub_le_self _ (meanScore_nonneg _))).trans seed
  | succ n ih =>
    obtain ⟨a,r,h,z,y,g⟩ := ih (fun w e => budget w (by omega))
    have ce := Sampling.coarse_ceiling p d o r h ep tiny (last_room big j) gap z (budget n (by omega))
    obtain ⟨f,s,m,l,w⟩ := Design.ascend_at p d low' top prec o r h z (positive.trans y)
    have gain := score_odds (meanScore_nonneg a) (low.trans_lt ce) (meanScore_le m)
      (invPower_pos big _).le y vp slack w g
    refine ⟨f,s.trans r,m,l,gain.1,?_⟩
    rw [pow_succ' (1999/1000:ℝ),mul_assoc _ _ u]
    exact gain.2

theorem score_path (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (seed : u ≤ meanScore b)
    (positive : 10*invPower t 84000 ≤ u) (ep : 0 < ε) (tiny : ε ≤ invPower t 100)
    (gap : 4*resolution t (j+1) ≤ ε) (price : c.card ≤ 2^k*b.card)
    (budget : ∀ w ≤ n, charges t k w+1 ≤ finrank ℝ E*t^236210)
    (vp : 0 ≤ v) (low : v ≤ ε^2/32) (slack : 40000*invPower t 84000 ≤ u*v) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧ u ≤ meanScore f ∧
      ((1999/1000)^n*u)*(1-meanScore f) ≤ meanScore f :=
  score_path_at p d (by decide) (by decide) (Design.accurate p d) o seed positive ep tiny gap
    price budget vp low slack

theorem score_limit (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (seed : u ≤ meanScore b)
    (positive : 10*invPower t 84000 ≤ u) (ep : 0 < ε) (tiny : ε ≤ invPower t 100)
    (gap : 4*resolution t (j+1) ≤ ε) (price : c.card ≤ 2^k*b.card)
    (budget : ∀ w ≤ n, charges t k w+1 ≤ finrank ℝ E*t^236210)
    (vp : 0 ≤ v) (low : v ≤ ε^2/32) (slack : 40000*invPower t 84000 ≤ u*v) :
    (1999/1000)^n*(u*v) ≤ 1 := by
  obtain ⟨a,r,h,z,_,g⟩ := score_path p d o seed positive ep tiny gap price budget vp low slack
  have ce := Sampling.coarse_ceiling p d o r h ep tiny (last_room big j) gap z (budget n le_rfl)
  have up := (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (invPower_pos big 84000).le).trans positive
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (low.trans ce.le) (by positivity)).trans (g.trans (meanScore_le h))

end Sketch
end BGT.Gap.Power.Rotations
