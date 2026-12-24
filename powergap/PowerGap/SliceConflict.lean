/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceConjugates

/-! Quantitative hypotheses ensuring that the binary product test applies to a detected direction. -/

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

structure SliceRoom (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (t n k m : ℕ) (h ζ b ε δ q : ℝ) : Prop where
  small : h ≤ 1/4
  positive : 0 < ζ
  precision : 18*h*(26*ζ)^2 ≤ q
  price : b*q ≤ ζ^2
  gram : 8*(dR E)^6*(tower t 766684)⁻¹ ≤ q^2
  plane : 4*finrank ℝ Q+8+8*n ≤ finrank ℝ E
  slots : 2*(k+2*finrank ℝ (forbidden J K Q)*finrank ℝ E) ≤ n^2
  moment : dR E^8*(tower t 766684)⁻¹ ≤ ε^2
  tolerance : 0 ≤ δ
  digits : δ+2*((k*m:ℕ)*(4*h*(26*ζ)))^2 ≤ ε
  entry : √(dR E)*(2*ε) ≤ q

variable [Nontrivial E]

theorem SliceRoom.pair (a : SliceRoom E Q J K t n k m h ζ b ε δ q)
    (p : PulseData μ t Q J K b) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (f : ConjugateFit S J K Q Y h (26*ζ)) (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (yn : Y ∈ S^L) {N : ℕ} (len : L+2 ≤ N) (cap : SmallPacking (S^(16*N)) k m δ) (u : U ∈ S) (v : V ∈ S) :
    OnPairs J K Q (offset (pulse Y U V)) q := by
  obtain ⟨_,g⟩ := f.base one
  have h₁ := (norm_nonneg _).trans g.bound
  have z := a.positive
  have norm := (pulse_bounds g.bound U V).1
  have ep := (le_trans (add_nonneg a.tolerance
    (mul_nonneg (by norm_num) (sq_nonneg _))) a.digits)
  have fee := a.slots
  have w := relative_slice_rigidity (P := (forbidden J K Q)ᗮ)
    (U := pulse Y U V) p.moment p.order p.scalar a.plane
    (by rwa [orthogonal_orthogonal]) a.moment ep (one_mem_pow one) cap a.tolerance
    (fun r hr => pulse_short one sym yn len u v (short r hr))
    (fun r hr => f.small p.scalar u v (short r hr))
    (norm.trans (by nlinarith only [h₁,a.small])) (by positivity) a.digits
  exact fun x y d => (w x y d).trans a.entry

end Sketch
end BGT.Gap.Power.Rotations
