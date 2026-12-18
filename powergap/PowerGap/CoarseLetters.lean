/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ShellCost
public import PowerGap.AlphabetSpread
public import PowerGap.AscentPrecision

/-! A packing at inverse hundredth power resolution, with the same leading exponent in the logarithm of its cardinality. -/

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

theorem all_scales (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (low : invPower t 20000 ≤ ρ) (high : ρ < invPower t 100) (j : ℕ) :
    Feasible law q (orbitLength t q j) ρ (invPower t 100) := by
  have dim : power t 254000 ≤ dR E := by
    refine (power_mono big (by decide : 254000 ≤ 260598)).trans ?_
    unfold power dR; exact_mod_cast p.rank
  have rank : dR Q ≤ power t 170000 := by
    refine le_trans ?_ (power_mono big (by decide : 146500 ≤ 170000))
    unfold power dR; exact_mod_cast d.rank
  have prec := score_precision big dim rank
  have a := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have b := pow_le_pow_left₀ (sq_nonneg _) a 2
  rw [sq (invPower _ _),invPower_mul,sq (invPower _ _),invPower_mul] at b
  obtain ⟨n,h,y,z⟩ := choose_steps ((invPower_pos big _).trans_le low)
    (invPower_pos big 100) (scale_small big) high
  exact ⟨mixes_of_design p d (prec.trans b),n,h,y,z,steps_fit big low y q j⟩

theorem coarse_letters (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (j : ℕ) :
    ∃ f ⊆ (relatives S R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^260588) < f.card := by
  let := Ready.nontrivial p
  have u : 2*(invPower t 20000)^2 ≤ invPower t 39410 := by
    rw [sq,invPower_mul]
    exact invPower_gain big (by decide) (by norm_num)
  obtain ⟨s,ss,large,far⟩ := Ready.letter_packing p (invPower_pos big _) u
  have l : 1 ≤ orbitLength t q j :=
    (show 1 ≤ q+1 by omega).trans (by simpa using orbit_poly big q j 0 (by decide))
  exact amplify (invPower_pos big _) (invPower_pos big _) (scale_span big)
    (Ready.has_one p) (relatives_inv _ _) l Subset.rfl (fun _ => atom_word p d)
    (fun _ a b => all_scales p d a b j) ss far
    ((pack_cost big finrank_pos (by decide : 260588+5 ≤ 260596)).trans_lt large)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
