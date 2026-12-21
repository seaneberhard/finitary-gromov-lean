/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceLimit
public import PowerGap.SliceIteration

/-! A uniform scalar estimate on a fixed large subspace for all short rotations close to the identity. -/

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

variable [Nontrivial E] {N : ℕ}

theorem PulseData.relative_control (p : PulseData μ t Q J K b)
    (a : SliceLimit E Q J K t n k m h ζ b δ) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (central : ∀ i, ∀ U ∈ S^i, Commute J (op U))
    (cap : SmallPacking (S^(16*N)) k m δ)
    (len : L+4*j+2 ≤ N) (rise : h < 2^j*ζ) (yn : Y ∈ S^L) (bound : ‖offset Y‖ ≤ h) :
    GoodColumns J K Q (offset Y) ζ := by
  intro x f u
  by_contra! bad
  exact slice_iteration p one sym short central cap a.valid len yn bound f u bad.le
    (rise.trans_le (mul_le_mul_of_nonneg_left bad.le (by positivity)))

theorem PulseData.relative_fit (p : PulseData μ t Q J K b)
    (a : SliceLimit E Q J K t n k m h ζ b δ) (one : 1 ∈ S) (sym : S⁻¹ = S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S)
    (central : ∀ i, ∀ U ∈ S^i, Commute J (op U))
    (cap : SmallPacking (S^(16*N)) k m δ)
    (len : L+4*j+2 ≤ N) (rise : h < 2^j*ζ) (yn : Y ∈ S^L) (bound : ‖offset Y‖ ≤ h) :
    ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J Y u h (13*ζ) := by
  have f := p.relative_control a one sym short central cap len rise yn bound
  have g := p.dim
  exact f.fit_rotation p.scalar a.test.le (by omega) bound (central _ _ yn)

end Sketch
end BGT.Gap.Power.Rotations
