/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhPairPurity

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Selection and the two-slot bound in a single statement with only the scalar data as input. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

variable [Finite I]

theorem FieldData.pair_projection (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    ∃ u P C i, Shrink s u (2^(t^97592800)) ∧
      Selected t k (t^71542700) s B J K η i u P ∧ RetainedX t k i u B J K η P C ∧
      finrank ℝ C ≤ finrank ℝ P + t^44355000 ∧
      Fixed (relatives u B) id P.starProjection (η*(tower t 26268770)^(k+1)) ∧
      Fixed (relatives u B) id C.starProjection (η*(tower t 26268770)^(k+1)) ∧
      ∀ S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E), Covariance S →
      Fixed (relatives u B) (fun U => congrIsometry U U) S
        (pairScale t * (η*(tower t 26268770)^k)) →
      (∀ y, PairHarmonic J K (S y)) →
      (∀ y, Pᗮ.starProjection * mat (S y) = mat (S y)) →
      ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤ (power t 44354699)⁻¹ := by
  obtain ⟨i,u,P,d⟩ := z.rank_choice k (t^71542700)
  obtain ⟨C,a,w⟩ := d.enlarge z le_rfl stop
  obtain ⟨lo,hi⟩ := rank_range (k:=k) z.big z.room.2.1.le d.step.le
  have e := (rank_range (k:=k) z.big z.room.2.1.le (Nat.succ_le_of_lt d.step)).2
  refine ⟨u,P,C,i,d.keep z.room.1 le_rfl d.same,d,a,w,
      fun _ h => (d.fixed _ h).trans hi,fun _ h => (a.fixed _ h).trans e,?_⟩
  intro S c fix h s₀
  exact d.pair_purity z stop a c (fun _ hv => (fix _ hv).trans
    (mul_le_mul_of_nonneg_left lo (tower_pos t 100).le)) h s₀

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
