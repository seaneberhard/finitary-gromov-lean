/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceScale

/-! A uniform choice of tolerances for all larger transverse displacements. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

structure SliceLimit (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (t n k m : ℕ) (h ζ b δ : ℝ) : Prop where
  pos : 0 ≤ h
  low : 32 ≤ b
  dim : 4*dR E ≤ b^2
  size : (↑(k*m):ℝ) ≤ b
  limit : h*b^4 ≤ 1
  test : 0 < ζ
  plane : 4*finrank ℝ Q+8+8*n ≤ finrank ℝ E
  slots : 2*(k+2*finrank ℝ (forbidden J K Q)*finrank ℝ E) ≤ n^2
  gram : 8*(dR E)^6*(tower t 766684)⁻¹*b^2 ≤ ζ^4
  moment : dR E^8*(tower t 766684)⁻¹*b^4 ≤ ζ^4
  tolerance : 0 ≤ δ
  resolution : 2*δ*b^2 ≤ ζ^2

theorem SliceLimit.valid (s : SliceLimit E Q J K t n k m h ζ b δ)
    (a : ℝ) (p : ζ ≤ a) : ∃ ε q, SliceRoom E Q J K t n k m h a b ε δ q := by
  have u := s.pos
  have i : 0 < b := lt_of_lt_of_le (by norm_num) s.low
  have j := s.test.trans_le p
  have g := pow_le_pow_left₀ s.test.le p 4
  refine ⟨a^2/b^2,a^2/b,?_,j,slice_precision u s.low s.limit _,?_,?_,
    s.plane,s.slots,?_,s.tolerance,
    slice_digit_room u s.low s.limit (by positivity) s.size
      (s.resolution.trans (pow_le_pow_left₀ s.test.le p 2)),
    slice_entry_cost (dR_nonneg E) i s.dim _⟩
  · have b₁ : 4 ≤ b^4 := (by norm_num : (4:ℝ) ≤ 32^4).trans
      (pow_le_pow_left₀ (by norm_num) s.low 4)
    linarith only [s.limit,mul_le_mul_of_nonneg_left b₁ u]
  · field_simp; exact le_rfl
  · rw [div_pow,le_div_iff₀ (by positivity : 0 < b^2),← pow_mul,show (2:ℕ)*2=4 by decide]
    exact s.gram.trans g
  rw [div_pow,le_div_iff₀ (by positivity : 0 < (b^2)^2),← pow_mul,← pow_mul,
    show (2:ℕ)*2=4 by decide]
  exact s.moment.trans g

end Sketch
end BGT.Gap.Power.Rotations
