/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCascade

/-! Applying the decomposition to the original separated labels. -/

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

open Submodule
variable [Finite I] {r h i z g : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0}

omit [Finite I] [FiniteDimensional ℝ E] in
theorem Closed.raise (v : Closed s B q r h δ) (e : δ ≤ η) :
    Closed s B q r h η := by
  obtain ⟨t,k,m,Z,f,num,close,small⟩ := v
  exact ⟨t,k,m,Z,f,num,fun i hi => (close i hi).trans e,small⟩

theorem dichotomy (ne : s.Nonempty) (lower : r ≤ finrank ℝ E)
    (upper : finrank ℝ E ≤ n) (cap : ∀ i, i*r < n → a.δ i ≤ σ) :
    Success a q h s B ∨ Closed s B q r h (2*σ) := by
  by_cases ok : Success a q h s B
  · exact .inl ok
  right
  have u : Obstruction a s B 0 s B := by
    refine ⟨Subset.rfl,ne,lower,by simpa using upper,LinearIsometry.id,LinearIsometry.id,?_⟩
    intro i hi v
    change ‖B i v - B i v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg a.initial (norm_nonneg _)
  exact (cascade ok cap (le_refl _) u).raise (by linarith only [a.initial])

omit [Finite I] in
theorem keep_many {b f : ℕ} (many : 2^b ≤ s.card)
    (loss : Shrink s t (2^f)) (fits : j+f ≤ b) : 2^j ≤ t.card := by
  have bound := (Nat.pow_le_pow_right (by decide : 0 < 2) fits).trans
    (many.trans loss.2.2)
  rw [add_comm,pow_add] at bound
  exact Nat.le_of_mul_le_mul_left bound (by positivity)

end Front
end BGT.Gap.Power.Rotations
