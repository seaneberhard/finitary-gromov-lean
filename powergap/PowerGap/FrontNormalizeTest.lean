/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalize

/-! The normalized tensor has small proper cuts and a weakly flat first marginal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}


variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}


theorem normalized_tensor {d : ℕ} (big : 120000000 ≤ t) (high : t^53999000 < d)
    (h : TripleFlat z (3/(d:ℝ))) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀))
    (m : a^2 ≤ (d:ℝ)*power t 18400000) (en : a^2 * ∑ x, ‖u x‖^2 = 1) :
    power t 31500000 * ‖mat (raw (fun x => a • u x))‖ ≤ 1/8 ∧
    ∀ o : Finset Ω, o.card = 1 ∨ o.card = 2 →
      purity (splitSet o D₀) (fun x => a • u x) ≤ invPower t 31499699 := by
  have e := normalization_cut big high m
  obtain ⟨l,q⟩ := normalization_margin big
  refine ⟨?_,?_⟩
  · have f := ((h.first_bound w eq).scale a).op (by positivity)
    exact (mul_le_mul_of_nonneg_left (f.trans e) (power_pos (by omega) _).le).trans l
  intro o ho
  rw [scale_purity]
  refine (mul_le_mul_of_nonneg_left (h.cuts w eq o ho) (sq_nonneg _)).trans ?_
  rw [show (a^2)^2*((3/(d:ℝ))^2*∑ x, ‖u x‖^2) =
      a^2*(3/(d:ℝ))^2 * (a^2*∑ x, ‖u x‖^2) by ring,en,mul_one]
  exact e.trans q

end Front
end BGT.Gap.Power.Rotations
