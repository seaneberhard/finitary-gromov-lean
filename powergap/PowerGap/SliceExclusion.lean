/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceConflict

/-! An off-line column cannot dominate all its conjugates when the packing estimate is strong enough. -/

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

variable [DecidableEq (Rot E)] {S : Finset (Rot E)} {μ : Law E}
  {n k j m L t : ℕ} {b q ε δ ζ : ℝ}

variable [Nontrivial E]

theorem SliceRoom.excludes (a : SliceRoom E Q J K t n k m h ζ b ε δ q)
    (p : PulseData μ t Q J K b) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (f : ConjugateFit S J K Q Y h (26*ζ)) (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (yn : Y ∈ S^L) {N : ℕ} (len : L+2 ≤ N) (cap : SmallPacking (S^(16*N)) k m δ)
    (l : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (eq : ‖offLine J K (offset Y) x‖ = ζ) : False := by
  obtain ⟨_,g⟩ := f.base one
  have z := a.positive
  have h₀ : 0 < h := z.trans_le (eq.symm.le.trans ((offLine_norm _ _ _ u).trans g.bound))
  have r : 0 < q := lt_of_lt_of_le (by positivity) a.precision
  have y := relative_fourth p.scalar l u g (a.small.trans (by norm_num)) (f.orbit one short)
    (by positivity) a.precision (by rw [eq]; linarith only [z])
    p.moment p.order p.dim a.gram
    (fun i hi j hj => a.pair p one sym f short yn len cap (short i hi) (short j hj))
  rw [eq] at y
  have b₁ := p.base
  have k₁ := pow_le_pow_left₀ (show 0 ≤ b*q from mul_nonneg (by linarith only [b₁]) r.le)
    a.price 2
  rw [mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide] at k₁
  have k₂ := mul_lt_mul_of_pos_right p.large (pow_pos r 2)
  have z₀ : 0 ≤ (finrank ℝ E:ℝ)*(((finrank ℝ E:ℝ)^2+1)^4)*q^2 := by positivity
  linarith only [k₁,k₂,y,z₀]

end Sketch
end BGT.Gap.Power.Rotations
