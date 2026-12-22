/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StairAmplify

/-! Five intermediate scales suffice when the error exponent exceeds eleven fifths of the input separation exponent by twenty. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
theorem short_amplify {l x : ℕ} (big : 6000001 ≤ t) (small : 800 ≤ x)
    (large : x ≤ 590000) (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (mix : Mixes law (invPower t (x+x/40+10)))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+180)) < s.card) (j : ℕ) :
    ∃ f ⊆ D^(orbitLength t q j), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  obtain ⟨f,sf,af,cf⟩ := stair_amplify (d := x/40) (j := 35) (k := k) big
    (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    dp one sym diff short mix sub sep many
  exact ⟨f,sf.trans (pow_subset_pow_right one (orbit_poly big q j
    (742001+35*421001) (by decide))),af,cf⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
