/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AtWindow
public import PowerGap.OpeningAscent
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

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem terminal_ascent (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w z b₀ : ℕ} (fee : 4512405 ≤ 2235000+1511845+w)
    (small : b₀ ≤ 50) (room : z+t^w ≤ t^766579)
    {W : Rot E} (mem : W ∈ (relatives S R)^orbitLength t q z)
    (bias : invPower t b₀ ≤ tau (op W)) (tail : Disc.AtLevel t (powerLength t (finrank ℝ E)) W) : False := by
  have start : BiasedWord t (powerLength t (finrank ℝ E)) J W :=
    ⟨(invPower_mono big (small.trans (by decide))).trans bias,tail⟩
  obtain ⟨j,_,_,b,c,o,price,h⟩ := d.in_window p fee room mem start
  exact exclude_orbit p d o price (fun _ v => bias.trans (h _ v)) (by omega)

theorem successive_ascents {e : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w : ℕ} (lo : 766578 ≤ w) (fee : 4512405 ≤ 2235000+1511845+w)
    (b₀ : ℕ) (top : b₀ ≤ 623116) (band : ((Rotations.splitAt e)+10)+b₀ ≤ e) (high : b₀ ≤ openStart e)
    (z : ℕ) (room : z+(2*b₀+1)*t^w ≤ t^766579)
    {W : Rot E} (mem : W ∈ (relatives S R)^orbitLength t q z)
    (bias : invPower t b₀ ≤ tau (op W)) (tail : Disc.AtLevel t (powerLength t (finrank ℝ E)) W) : False := by
  induction b₀ generalizing W z with
  | zero =>
    exact terminal_ascent p d fee (by decide) (by simpa using room) mem bias tail
  | succ b₀ ih =>
    have room' : (z+2*t^w)+(2*b₀+1)*t^w ≤ t^766579 := by
      rw [show 2*(b₀+1)+1 = 2+(2*b₀+1) by omega,add_mul,← add_assoc] at room
      exact room
    have spare : z+t^w ≤ t^766579 := by omega
    by_cases last : b₀+1 ≤ 50
    · exact terminal_ascent p d fee last spare mem bias tail
    have start : BiasedWord t (powerLength t (finrank ℝ E)) J W := ⟨(invPower_mono big (top.trans (by decide))).trans bias,tail⟩
    obtain ⟨V,v,m,k⟩ := d.observed_gap_step scale p (by omega : 50 < b₀+1) top band high
      (by unfold gapIndex; omega) (by omega)
      (by
        have bound := (gap_sharp high).trans (min_le_left _ _)
        clear * - bound lo
        unfold gapCharge
        omega)
      (spare.trans (Nat.pow_le_pow_right (by omega) (by decide))) mem start bias
    exact ih (by omega) (by omega) (by omega) (z+2*t^w) room' v m k

theorem two_ascents (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w : ℕ} (lo : 766578 ≤ w) (hi : w < 766579) (fee : 4512405 ≤ 2235000+1511845+w) : False := by
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨W,m,bias,tail⟩ := d.after_opening scale p
  exact successive_ascents scale p d (by omega) fee (openStart e) (openStart_range e).1
    ((openStart_range e).2 scale.lo) le_rfl _
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 2*openStart e+1 ≤ 2*623116+1 by
      have := openStart_range e; omega)) _).trans (opening_windows_fit big (by omega) hi))
    m bias tail

end Sketch
end BGT.Gap.Power.Rotations
