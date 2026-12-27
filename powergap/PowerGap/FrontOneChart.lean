/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNoFourth

/-! An explicit coordinate chart on the complement of one input. -/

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


open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}


abbrev lone (w : Ω) : ↥({w} : Finset Ω) := ⟨w,by simp⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem lone_eq (j : ↥({tag} : Finset Ω)) : j = lone tag :=
  Subtype.ext (mem_singleton.mp j.property)

def singleCoord (w : Ω) (D₀ : Type) : (↥({w} : Finset Ω) → D₀) ≃ D₀ where
  toFun f := f (lone w)
  invFun d _ := d
  left_inv f := by funext j;exact congrArg f (lone_eq j).symm
  right_inv _ := rfl

def loneChart (w : Ω) (D₀ : Type) : (Ω → D₀) ≃ D₀ × (Vacant {w} → D₀) :=
  (splitSet {w} D₀).trans (Equiv.prodCongr (singleCoord w D₀) (Equiv.refl _))

omit [Fintype Ω] [Fintype D₀] in
theorem lone_chart (f : ↥({tag} : Finset Ω) → D₀) (g : Vacant {tag} → D₀) :
    loneChart tag D₀ ((splitSet {tag} D₀).symm (f,g)) = (f (lone tag),g) := by
  simp only [loneChart,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def Listed (tag : Ω) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (L : (Vacant {tag} → D₀) ≃ A₀) (z : A₀ → E ⊗[ℝ] E) : Prop :=
  ∀ f, u f = mat (z (L ((loneChart tag D₀ f).2))) (b₀ (loneChart tag D₀ f).1)


end Front
end BGT.Gap.Power.Rotations
