/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadAmplify

/-! A second mark on products separates near coincidences without assuming invariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000


variable [FiniteDimensional ℝ E] {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
  {i h : ℕ} {big : 6000001 ≤ t}
theorem spread_mix_room {e x y z : ℕ} (l : 1512395 ≤ e) (u : e ≤ 3000001)
    (a : x = max 1200 ((e-1512395)/2+10))
    (b : y = x-min 208000 ((x-11)/3))
    (c : z = max 800 (y-(y-12)/3)) :
    Rotations.splitAt e+2+((z+z/37+10)+(z+z/37+10)) < e := by
  have v : x ≤ 744100 := by omega
  have g : (z+z/37+10)+(z+z/37+10) ≤ max 1800 x := by
    clear l u a
    omega
  clear b c v
  apply lt_of_le_of_lt (Nat.add_le_add_left g _)
  have high : Rotations.splitAt e ≤ 1511949+(e-1512399)/2 := by
    rw [Rotations.splitAt_eq]
    refine max_le (by omega) (min_le_of_right_le (min_le_of_left_le ?_))
    exact max_le (by omega) (min_le_right _ _)
  have low : Rotations.splitAt e + 2046 ≤ e := by
    rw [Rotations.splitAt_eq]
    apply Nat.add_le_of_le_sub (by omega)
    exact max_le (by omega) (min_le_of_left_le (by omega))
  omega

theorem spread_letters (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (j : ℕ) :
    ∃ f ⊆ (relatives s R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^1512209) < f.card := by
  let := Ready.nontrivial p
  obtain ⟨e,sc⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  let x := max 1200 ((e-1512395)/2+10)
  have l := sc.lo
  have h := sc.hi
  have low : 1200 ≤ x := by unfold x; omega
  have high : x ≤ 744100 := by unfold x; omega
  have u : 2*(invPower t x)^2 ≤ invPower t (e+1-1512389) := by
    rw [sq,invPower_mul]
    exact invPower_gain big (by unfold x; omega) (by norm_num)
  obtain ⟨u,ss,large,far⟩ := Ready.scaled_packing (u := e+1-1512389)
    (sc.upto.trans (Nat.pow_le_pow_right (by omega) (by omega))) p (invPower_pos big _) u
  exact spread_amplify p d low (by omega) rfl rfl
    (all_scales p d sc.lower (by rw [sc.split_eq]; exact spread_mix_room l h rfl rfl rfl)) ss far large j


end Sampling

end Sketch
end BGT.Gap.Power.Rotations
