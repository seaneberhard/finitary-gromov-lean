/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FirstAscent
public import PowerGap.HigherWord
public import PowerGap.RestartLength
public import PowerGap.SecondAscent

/-! Only the new short word passes from the first interval to the second. Both orbit counts use the same coarse packing principle with independently chosen resolutions. -/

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

theorem two_ascents (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w : ℕ} (lo : 4 ≤ w) (hi : w < 56740) (fee : 578404 ≤ 278398+243267+w) : False := by
  obtain ⟨W,m,e⟩ := d.biased p
  have r : W ∈ (relatives S R)^orbitLength t q 0 :=
    pow_subset_pow_right (Ready.has_one p) (orbit_poly big q 0 _ (by decide)) m
  have l := windows_fit big hi
  have a : 0+t^w ≤ t^56740 := by omega
  obtain ⟨j,_,early,b,c,o,_⟩ := d.in_window p fee a r e
  rw [zero_add] at early
  have start := first_ascent p d o
  obtain ⟨V,v,high,tail⟩ := d.higher_word p start
  have good : BiasedWord t (t^56800) J V :=
    ⟨(invPower_mono big (by decide)).trans high,tail⟩
  have z := pow_subset_pow_right (Ready.has_one p) (restart_length big q lo early) v
  obtain ⟨k,_,_,u,y,g,tr⟩ := d.in_window p fee l z good
  exact exclude_orbit p d g (fun _ e => high.trans (tr _ e))

end Sketch
end BGT.Gap.Power.Rotations
