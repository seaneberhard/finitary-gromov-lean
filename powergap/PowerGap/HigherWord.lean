/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrbitRestart

/-! Use the new relative word to get a sparse centralizer once more. The output trace is now bounded below by the square of the improved threshold, up to a rounding factor. -/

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

set_option exponentiation.threshold 21000000
open scoped commutatorElement

theorem Design.higher_word {ℓ e : ℕ} (low : 3000 < e) (top : e ≤ 67090) (fit : ℓ+4+(ℓ+4) < e) (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (start : HigherStart t ℓ J ((relatives S R)^(6*orbitLength t q j))) :
    ∃ W ∈ (relatives S R)^(t^20100001*orbitLength t q j),
      invPower t e ≤ tau (op W) ∧ ShortTail (t^(powerLength t (finrank ℝ E))) J W := by
  have sqr := d.can_square p
  have one := Ready.has_one p
  have le : q+1 ≤ orbitLength t q j := by
    simpa only [pow_zero,one_mul] using orbit_poly big q j 0 (by decide)
  rcases start with ⟨V,v,b,g⟩|⟨V,v,b,g⟩
  · rw [← pow_mul] at v
    obtain ⟨Z,z,e⟩ := sqr _ v
    have hi : invPower t 67000 ≤ 1-bias J Z :=
      (g.trans (le_mul_of_one_le_left ((invPower_pos big _).le.trans g)
        (by norm_num : (1:ℝ) ≤ 1+1/200))).trans (deficit_grows big g b.le e.upper)
    obtain ⟨m,c,T,u,lo,small⟩ := CanSquare.stop big sqr z ⟨last_bias big b.le e.real,hi⟩
    obtain ⟨U,w,r⟩ := sqr _ u
    obtain ⟨W,a,f,tail⟩ := d.can_mix p _ _ u w small (r.second small)
    have l := length_twice (length_twice c)
    have lim : 2^(biasSteps t+2)*(2*(6*orbitLength t q j*2)+4*q+4*q) ≤
        t^20100001*orbitLength t q j := by
      rw [pow_add,mul_assoc,show 20100001=20100000+1 by decide,pow_succ t 20100000,
        mul_assoc (t^20100000)]
      apply Nat.mul_le_mul (steps_length big)
      refine le_trans ?_ (Nat.mul_le_mul_right _ (show 128 ≤ t by omega))
      omega
    have k := l.trans lim
    exact ⟨W,pow_subset_pow_right one (by omega) a,real_third big lo small r f
      (by omega) top,tail⟩
  obtain ⟨W,w,con⟩ := sqr _ v
  have l : 2*(6*orbitLength t q j)+4*q ≤ t^20100001*orbitLength t q j :=
    le_trans (by omega : 2*(6*orbitLength t q j)+4*q ≤ 16*orbitLength t q j)
      (Nat.mul_le_mul_right _ (le_trans (by omega : 16 ≤ t) (Nat.le_self_pow (by decide) _)))
  have u : invPower t (ℓ+4) ≤ bias J V := b.trans (Complex.abs_re_le_norm (ctau J (op V)))
  exact ⟨W,pow_subset_pow_right one l w,
    (keep_bias big u fit top).trans con.real,con.tail g⟩

end Sketch
end BGT.Gap.Power.Rotations
