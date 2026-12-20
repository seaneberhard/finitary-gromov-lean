/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningWord
public import PowerGap.CheapScreen
public import PowerGap.FixedImages

/-! The square filter bounds a thin family near an almost fixed subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 25000000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}
variable [Nontrivial E]

open TensorProduct Submodule

theorem SafeFamily.fixed_count {b₀ : ℕ} (_vl : openIndex e + 2 ≤ b₀) (vh : b₀ ≤ 550016) (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : NoStart t e D J) (thin : ThinFamily S R J)
    {Y : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {P : Submodule ℝ (E ⊗[ℝ] E)}
    (cut : ‖Y*Pᗮ.starProjection‖ ≤ 1/2) (rank : finrank ℝ P ≤ finrank ℝ E*t^(openDim e+317-2*b₀))
    (moved : ∀ i ∈ S, ‖Y (point (R i))-point (R i)‖ ≤ invPower t (openIndex e+2)) :
    S.card ≤ 2^(finrank ℝ E*t^((openPrice e b₀-10)+4)) := by
  obtain ⟨Q,r,v,unit,h⟩ := fixed_images (v := fun i => point (R i)) cut
    (fun _ _ => point_unit _) (gap_tiny big (openIndex e)) moved
  have r₁ := openIndex_range e
  have r₂ : 1902149 ≤ openDim e ∧ openDim e ≤ 3000001 := by unfold openDim; omega
  have r₃ : openDim e+849-1899999 ≤ 3*openIndex e+2 := by unfold openIndex; omega
  generalize hj : openPrice e b₀-10 = j₀
  unfold openPrice at hj
  refine p.cheap_count (i := openIndex e) big scale s b thin (by omega)
    (by omega) (by omega) (by omega)
    (r.trans (rank.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega : 0 < t) (le_max_right j₀ (openDim e+317-2*b₀))))))
    (le_max_left j₀ _) (by omega) (by omega) v unit ?_
  intro x hx y hy
  have w := h x hx y hy
  rw [point,point,frame_pair] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations
