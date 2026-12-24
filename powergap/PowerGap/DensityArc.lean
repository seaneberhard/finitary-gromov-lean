/- Telescoping at the observed mesh size, 22 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DensityJump
public import PowerGap.ArcWindow
public import PowerGap.StairLetters

/-! The allowed charge is proportional to a packing available at
the chosen length. The comparison does not lose the ratio of the
original dimension bound to the dimension of the selected block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]


def WindowReserve (D : Finset (Rot E)) (t q j s : ℕ) :=
  ∃ f ⊆ D^(orbitLength t q j), Apart f (invPower t 100) ∧
    2^(finrank ℝ E*t^(1512209+s)) < f.card

theorem Design.observed_window (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : 1512209+3 ≤ k+m)
    (low : 54 ≤ k) (wp : 1 ≤ m) (z : ℕ) (room : z+t^m ≤ t^766580)
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ s, WindowReserve (relatives S R) t q j s ∧
    ∃ a c : Finset (Rot E), Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^(k+s))*a.card := by
  let := Ready.nontrivial p
  let sizes (j x : ℕ) := ∃ a, Mesh J ((relatives S R)^orbitLength t q j) a ∧ a.card = x
  have cap : ∀ j ≤ z+t^m, ∀ c, sizes j c → c ≤ 2^(finrank ℝ E*t^5000000) := by
    rintro j hj c ⟨a,h,rfl⟩
    have cut := d.terminal_crude (k:=5000001) (m:=0) p scale (by omega) (hj.trans room) h
    rw [pow_zero,mul_one] at cut
    exact cut
  obtain ⟨s,_,r,lo,up,left,right⟩ := mesh_price_index big wp fee sizes cap
  have sub : gapSpan t q (r+t^(m-1)) ≤ gapSpan t q (z+t^m) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (length_mono t q up))
  obtain ⟨j,rj,top,a,c,ha,hc,y⟩ := d.telescope_mesh (k:=k+s) (m:=m-1) p scale
    (by omega) r (fun B v => right B.card ⟨B,v,rfl⟩)
    (b.subset (pow_subset_pow_right (Ready.has_one p) sub))
  refine ⟨j,lo.trans rj,top.trans_le up,s,?_,a,c,ha,hc,y⟩
  rcases left with x|⟨_,⟨f,hf,rfl⟩,price⟩
  · subst s
    exact Sampling.stair_letters p d j
  · refine ⟨f,hf.subset.trans (pow_subset_pow_right (Ready.has_one p)
        (length_mono t q rj)),?_,price⟩
    intro U u V v uv
    exact ((invPower_tiny big (by decide : 1 ≤ 100)).trans (by norm_num : (1:ℝ)/6000001 ≤ 1)).trans_lt (hf.apart U u V v uv)

end Sketch
end BGT.Gap.Power.Rotations
