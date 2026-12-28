/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetCard
public import PowerGap.FourierPadPack
public import PowerGap.DivisorScale

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 960000

set_option exponentiation.threshold 20000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey

theorem middle_divisors (base : divisorBase ≤ t) (hp : 0 < r) (hi : r ≤ t^355000) :
    (divisors r).card ≤ t^200 := by
  have big := divisorBase_start.trans base
  have u : divisors r ⊆ r.divisors := fun _ w =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp w).2,hp.ne'⟩
  refine (card_le_card u).trans ?_
  have x : 2^primeCutoff ≤ t :=
    (Nat.le_add_left _ 6000001).trans (divisorBase_eq.ge.trans base)
  have c : 2^(48840*primeCutoff) ≤ t^48840 := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left x _
  apply le_of_pow_le_pow_left₀ (by decide : (4070:ℕ) ≠ 0) (Nat.zero_le _)
  refine (divisor_degree hp.ne').trans ((Nat.mul_le_mul c hi).trans ?_)
  rw [←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

structure MiddleBlocks (d t k : ℕ) : Prop where
  small : k*t^177000 ≤ d
  large : d ≤ k*t^177001
  pos : 0 < k

theorem middle_blocks (big : 6000001 ≤ t) (low : t^177000 ≤ d) :
    MiddleBlocks d t (d/t^177000) := by
  have tp : 0 < t := by omega
  have a := pow_pos tp 177000
  have s : 1 ≤ d/t^177000 := (Nat.le_div_iff_mul_le a).mpr (by rwa [one_mul])
  refine ⟨Nat.div_mul_le_self _ _,?_,s⟩
  have p : d/t^177000+1 ≤ (d/t^177000)*t :=
    le_trans (by omega : d/t^177000+1 ≤ d/t^177000*2) (Nat.mul_le_mul_left _ (by omega))
  have h := (Nat.lt_mul_div_succ d a).le.trans (Nat.mul_le_mul_left _ p)
  rw [mul_left_comm,←pow_succ] at h
  exact h

structure MiddleSizes (d t k h : ℕ) : Prop where
  card : MiddleBlocks d t k
  low : t^500000 ≤ k
  top : k ≤ t^3000001
  small : h*t^180000 ≤ k
  large : k ≤ h*t^180001
  pos : 0 < h

theorem middle_sizes (big : 6000001 ≤ t) (low : t^1000000 ≤ d) (top : d ≤ t^3000001) :
    ∃ k h, MiddleSizes d t k h := by
  have tp : 0 < t := by omega
  let k := d / t^177000
  have u : t^177000 ≤ d := (Nat.pow_le_pow_right tp (by decide)).trans low
  have a : t^500000 ≤ k := by
    apply (Nat.le_div_iff_mul_le (pow_pos tp _)).mpr
    rw [←pow_add]
    exact (Nat.pow_le_pow_right tp (by decide)).trans low
  let h := k / t^180000
  have l := pow_pos tp 180000
  have p : 1 ≤ h := (Nat.le_div_iff_mul_le l).mpr (by
    rw [one_mul]; exact (Nat.pow_le_pow_right tp (by decide)).trans a)
  refine ⟨k,h,middle_blocks big u,a,(Nat.div_le_self _ _).trans top,Nat.div_mul_le_self _ _,?_,p⟩
  have q : h+1 ≤ h*t := le_trans (by omega : h+1 ≤ h*2) (Nat.mul_le_mul_left _ (by omega))
  have w := (Nat.lt_mul_div_succ k l).le.trans (Nat.mul_le_mul_left _ q)
  rw [mul_left_comm,←pow_succ] at w
  exact w

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
