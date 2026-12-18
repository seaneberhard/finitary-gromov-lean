/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FirstAscent
public import PowerGap.HigherWord
public import PowerGap.RestartLength
public import PowerGap.SecondAscent

/-! Pass one word to the next interval, with a strictly better trace bound. Finish by induction on its trace exponent. -/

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

theorem successive_ascents (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w : ℕ} (lo : 4 ≤ w) (fee : 560604 ≤ 260598+201267+w)
    (e : ℕ) (top : e ≤ 39450) (z : ℕ) (room : z+(2*e+1)*t^w ≤ t^98740)
    {W : Rot E} (mem : W ∈ (relatives S R)^orbitLength t q z)
    (bias : invPower t e ≤ tau (op W)) (tail : ShortTail (t^98800) J W) : False := by
  induction e generalizing W z with
  | zero =>
    have start : BiasedWord t (t^98800) J W :=
      ⟨(invPower_mono big top).trans bias,tail⟩
    obtain ⟨j,_,_,b,c,o,h⟩ := d.in_window p fee (by simpa using room) mem start
    exact exclude_orbit p d o (fun _ v => bias.trans (h _ v)) (by decide)
  | succ e ih =>
    have start : BiasedWord t (t^98800) J W :=
      ⟨(invPower_mono big top).trans bias,tail⟩
    have room' : (z+2*t^w)+(2*e+1)*t^w ≤ t^98740 := by
      rw [show 2*(e+1)+1 = 2+(2*e+1) by omega,add_mul,← add_assoc] at room
      exact room
    have spare : z+t^w ≤ t^98740 := by omega
    obtain ⟨j,_,early,b,c,o,h⟩ := d.in_window p fee spare mem start
    have tr (X : Rot E) (m : X ∈ b) := bias.trans (h X m)
    by_cases last : (e+1)+(e+1)+201 ≤ 59186
    · exact exclude_orbit p d o tr last
    let ℓ := (e+1)+(e+1)-(59186+2)
    have enough : ℓ+8 < 20380 := by unfold ℓ; omega
    have better : ℓ+4+(ℓ+4) < e := by unfold ℓ; omega
    have good := first_ascent p d o top tr enough (by unfold ℓ; omega)
    obtain ⟨V,v,m,k⟩ := d.higher_word (by omega : 3000 < e) (by omega) better p good
    have a := pow_subset_pow_right (Ready.has_one p) (restart_length big q lo early) v
    exact ih (by omega) (z+2*t^w) room' a m k

theorem two_ascents (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w : ℕ} (lo : 4 ≤ w) (hi : w < 98740) (fee : 560604 ≤ 260598+201267+w) : False := by
  obtain ⟨W,m,bias,tail⟩ := d.biased p
  have h : W ∈ (relatives S R)^orbitLength t q 0 :=
    pow_subset_pow_right (Ready.has_one p) (orbit_poly big q 0 _ (by decide)) m
  exact successive_ascents p d lo fee 39450 le_rfl 0 (windows_fit big hi) h bias tail

end Sketch
end BGT.Gap.Power.Rotations
