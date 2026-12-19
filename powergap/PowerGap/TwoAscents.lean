/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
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

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 600001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem terminal_ascent (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w z b₀ : ℕ} (fee : 535204 ≤ 235198+227000+w)
    (small : b₀ ≤ 3000) (room : z+t^w ≤ t^87390)
    {W : Rot E} (mem : W ∈ (relatives S R)^orbitLength t q z)
    (bias : invPower t b₀ ≤ tau (op W)) (tail : ShortTail (t^(powerLength t (finrank ℝ E))) J W) : False := by
  have start : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W :=
    ⟨(invPower_mono big (small.trans (by decide))).trans bias,tail⟩
  obtain ⟨j,_,_,b,c,o,price,h⟩ := d.in_window p fee room mem start
  exact exclude_orbit p d o price (fun _ v => bias.trans (h _ v)) (by omega)

theorem successive_ascents {e : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w : ℕ} (lo : 87102 ≤ w) (fee : 535204 ≤ 235198+227000+w)
    (b₀ : ℕ) (top : b₀ ≤ 43550) (z : ℕ) (room : z+(2*b₀+1)*t^w ≤ t^87390)
    {W : Rot E} (mem : W ∈ (relatives S R)^orbitLength t q z)
    (bias : invPower t b₀ ≤ tau (op W)) (tail : ShortTail (t^(powerLength t (finrank ℝ E))) J W) : False := by
  induction b₀ generalizing W z with
  | zero =>
    exact terminal_ascent p d fee (by decide) (by simpa using room) mem bias tail
  | succ b₀ ih =>
    have room' : (z+2*t^w)+(2*b₀+1)*t^w ≤ t^87390 := by
      rw [show 2*(b₀+1)+1 = 2+(2*b₀+1) by omega,add_mul,← add_assoc] at room
      exact room
    have spare : z+t^w ≤ t^87390 := by omega
    by_cases last : b₀+1 ≤ 3000
    · exact terminal_ascent p d fee last spare mem bias tail
    have start : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W := ⟨(invPower_mono big (top.trans (by decide))).trans bias,tail⟩
    obtain ⟨V,v,m,k⟩ := d.gap_step scale p (by omega : 3000 < b₀+1) top (by omega)
      (by unfold gapIndex; omega) lo (by omega) spare mem start bias
    exact ih (by omega) (z+2*t^w) room' v m k

theorem two_ascents (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {w : ℕ} (lo : 87150 ≤ w) (hi : w < 87390) (fee : 535204 ≤ 235198+227000+w) : False := by
  obtain ⟨e,scale⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  obtain ⟨W,m,bias,tail⟩ := d.after_opening p
  exact successive_ascents scale p d (by omega) fee 43550 le_rfl _ (opening_windows_fit big lo hi)
    m bias tail

end Sketch
end BGT.Gap.Power.Rotations
