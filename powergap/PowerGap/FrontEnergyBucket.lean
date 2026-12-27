/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyRound

/-! A rounded product is indexed by the net for the normal range. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped BigOperators
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}


theorem forecast_bucket (far : HSSeparated A₁ σ) (fine : 2*δ ≤ σ)
    (p : δ ≤ ε)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹) - op (g₁ x*R₀)‖ ≤ δ) (Z : Rot E) :
    (bucket A₁ g₁ Z).image Prod.fst ⊆ A₁ ∧
    ((bucket A₁ g₁ Z).image Prod.fst).card = (bucket A₁ g₁ Z).card ∧
    ((bucket A₁ g₁ Z).Nonempty → (𝔼 x ∈ bucket A₁ g₁ Z, forecast P A₁ R₀ x) ≤
      (1+level P A₁)^2*level P ((bucket A₁ g₁ Z).image Prod.fst) + 6*ε) := by
  have sub : bucket A₁ g₁ Z ⊆ A₁ ×ˢ A₁ := filter_subset _ _
  have z : ∀ x ∈ bucket A₁ g₁ Z, ‖op (x.1*R₀*x.2⁻¹) - op (Z*R₀)‖ ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact cl x (sub e)
  have inj := round_injective (a:=A₁) (r:=σ) far fine R₀ (Z*R₀) sub
    (fun x hx => (separation_le _ _).trans (z x hx))
  have e : (bucket A₁ g₁ Z).image Prod.fst ⊆ A₁ := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have ep := (norm_nonneg _).trans ((z x w).trans p)
  exact predict_fibre ⟨x.1,(mem_product.mp (sub w)).1⟩ ep ⟨x,w⟩ inj
    (fun i y => (z i y).trans p)

end Front
end BGT.Gap.Power.Rotations
