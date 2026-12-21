/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceRigidity
public import PowerGap.SliceFourth

/-! Two extra conjugating letters suffice to control every sampled commutator and its conjugates. -/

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

def ConjugateFit (S : Finset (Rot E)) (J K : E →L[ℝ] E) (Q : Submodule ℝ E)
    (Y : Rot E) (h w : ℝ) : Prop :=
  ∀ V ∈ S^2, ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J (V⁻¹*Y*V) u h w

omit [FiniteDimensional ℝ E] in
theorem ConjugateFit.base (f : ConjugateFit S J K Q Y h w) (one : 1 ∈ S) :
    ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J Y u h w := by
  simpa only [inv_one,one_mul,mul_one] using f 1 (one_mem_pow one)

omit [FiniteDimensional ℝ E] in
theorem ConjugateFit.orbit (f : ConjugateFit S J K Q Y h w) (one : 1 ∈ S)
    (short : ∀ r ∈ μ.atoms, r.2 ∈ S) : SliceOrbit J K Q μ Y h w := by
  intro r hr
  apply f
  rw [sq]
  simpa using mul_mem_mul (short r hr) one

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem pulse_conjugate (Y U V Z : Rot E) :
    Z⁻¹*pulse Y U V*Z = pulse Y (U*Z) (V*Z) := by
  unfold pulse
  group

theorem ConjugateFit.small (f : ConjugateFit S J K Q Y h w)
    (s : ScalarList J K) (u : U ∈ S) (v : V ∈ S) {Z : Rot E} (z : Z ∈ S) :
    SliceNorm (forbidden J K Q)ᗮ (offset (Z⁻¹*pulse Y U V*Z)) (4*h*w) := by
  rw [pulse_conjugate]
  obtain ⟨_,a⟩ := f (U*Z) (by rw [sq]; exact mul_mem_mul u z)
  obtain ⟨_,c⟩ := f (V*Z) (by rw [sq]; exact mul_mem_mul v z)
  exact (a.commutator s c).2

omit [FiniteDimensional ℝ E] in
theorem pulse_short (one : 1 ∈ S) (sym : S⁻¹ = S) (yn : Y ∈ S^n) {N : ℕ} (len : n+2 ≤ N)
    (u : U ∈ S) (v : V ∈ S) {Z : Rot E} (z : Z ∈ S) :
    Z⁻¹*pulse Y U V*Z ∈ S^(16*N) := by
  rw [pulse_conjugate]
  have yy : Y ∈ S^N := pow_subset_pow_right one (by omega : n ≤ N) yn
  have g {W : Rot E} (a : W ∈ S) : W*Z ∈ S^N := by
    have x : W*Z ∈ S^2 := by rw [sq]; exact mul_mem_mul a z
    exact pow_subset_pow_right one (by omega : 2 ≤ N) x
  exact pulse_word one sym yy (g u) (g v)

end Sketch
end BGT.Gap.Power.Rotations
