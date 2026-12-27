/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTileComplement

/-! Coordinates for three input slots in the sampling test. -/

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


structure ThreeIndex (i j k : Ω) : Prop where
  ab : i ≠ j
  ac : i ≠ k
  bc : j ≠ k
  all : ∀ l : Ω, l = i ∨ l = j ∨ l = k

variable {i₀ j₀ k₀ : Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem ThreeIndex.swap (w : ThreeIndex i₀ j₀ k₀) : ThreeIndex j₀ i₀ k₀ :=
  ⟨Ne.symm w.ab,w.bc,w.ac,fun l => by have := w.all l;tauto⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem ThreeIndex.last (w : ThreeIndex i₀ j₀ k₀) : ThreeIndex k₀ i₀ j₀ :=
  ⟨Ne.symm w.ac,Ne.symm w.bc,w.ab,fun l => by have := w.all l;tauto⟩

def ThreeIndex.coords (w : ThreeIndex i₀ j₀ k₀) (D₀ : Type) :
    (Ω → D₀) ≃ D₀ × D₀ × D₀ where
  toFun x := (x i₀,x j₀,x k₀)
  invFun v l := if l = i₀ then v.1 else if l = j₀ then v.2.1 else v.2.2
  left_inv x := by
    funext l
    rcases w.all l with h|h|h <;> rw [h] <;>
      simp [Ne.symm w.ab,Ne.symm w.ac,Ne.symm w.bc]
  right_inv v := by simp [Ne.symm w.ab,Ne.symm w.ac,Ne.symm w.bc]

omit [Fintype Ω] [Fintype D₀] in
theorem ThreeIndex.coop (w : ThreeIndex i₀ j₀ k₀) (D₀ : Type) :
    Cooperates {i₀} (w.coords D₀) := by
  intro x y
  apply (w.coords D₀).injective
  rw [Equiv.apply_symm_apply]
  change (exchange {i₀} x y i₀,exchange {i₀} x y j₀,exchange {i₀} x y k₀) =
    (y i₀,x j₀,x k₀)
  simp [exchange,Ne.symm w.ab,Ne.symm w.ac]

end Front
end BGT.Gap.Power.Rotations
