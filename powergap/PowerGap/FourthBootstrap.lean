/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NoiseSquare

/-! If the squared correlation at any parameter is bounded by the correlation at its square, a finite constant in a fourth-order estimate improves to one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b r s : ℝ} {G H J : F → E}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem self_square_bound {S : Set ℝ} (bound : BddAbove S)
    (step : ∀ x ∈ S, ∃ y ∈ S, x^2 ≤ y) (h : r ∈ S) : r ≤ 1 := by
  have u (x) (hx : x ∈ S) : x^2 ≤ sSup S := by
    obtain ⟨y,hy,b⟩ := step x hx
    exact b.trans (le_csSup bound hy)
  have l : sSup S ≤ √(sSup S) :=
    csSup_le ⟨r,h⟩ (fun z hz => Real.le_sqrt_of_sq_le (u z hz))
  have p := (sq_nonneg _).trans (u r h)
  have m := pow_le_pow_left₀ p l 2
  rw [Real.sq_sqrt p] at m
  exact (le_csSup bound h).trans (by nlinarith only [m])

theorem next_noise (u : r^2+a^2 = 1) :
    (r^2)^2+√(1-(r^2)^2)^2 = 1 := by
  have w : r^2 ≤ 1 := by linarith only [u,sq_nonneg a]
  rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (sq_nonneg _) w)),add_sub_cancel]

theorem fourth_bootstrap {K : ℝ → ℝ → ℝ} {C : ℝ}
    (raw : ∀ r a, r^2+a^2 = 1 → 0 ≤ a → |K r a| ≤ C*r^4)
    (square : ∀ r a b, r^2+a^2 = 1 → (r^2)^2+b^2 = 1 → (K r a)^2 ≤ K (r^2) b)
    (u : r^2+a^2 = 1) (p : 0 ≤ a) : |K r a| ≤ r^4 := by
  let S : Set ℝ := {x | ∃ r a, r^2+a^2 = 1 ∧ 0 ≤ a ∧ x = |K r a|/r^4}
  have bound : BddAbove S := by
    refine ⟨max C 0,?_⟩
    rintro _ ⟨z,b,w,l,rfl⟩
    by_cases t : z = 0
    · simp [t]
    exact ((div_le_iff₀ (by positivity : 0 < z^4)).mpr (raw z b w l)).trans (le_max_left _ _)
  have step : ∀ x ∈ S, ∃ y ∈ S, x^2 ≤ y := by
    rintro _ ⟨z,b,w,_,rfl⟩
    let d := √(1-(z^2)^2)
    have v : (z^2)^2+d^2 = 1 := next_noise w
    refine ⟨_,⟨z^2,d,v,sqrt_nonneg _,rfl⟩,?_⟩
    rw [div_pow,sq_abs,← pow_mul,← pow_mul,show 4*2 = 8 by decide]
    exact div_le_div_of_nonneg_right ((square z b d w v).trans (le_abs_self _)) (by positivity)
  by_cases l : r = 0
  · simpa [l] using raw r a u p
  have w := self_square_bound bound step (show |K r a|/r^4 ∈ S from ⟨r,a,u,p,rfl⟩)
  exact (div_le_one (by positivity : 0 < r^4)).mp w

end Sketch
end BGT.Gap.Power.Rotations
