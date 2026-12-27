/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyBucket

/-! Keeping a large fibre at a controlled cost in the projected energy. -/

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


theorem forecast_large (h : A₁.Nonempty) (far : HSSeparated A₁ σ)
    (fine : 2*δ ≤ σ) (p : δ ≤ ε) (e : ε ≤ 1)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (g₁ x*R₀)‖ ≤ δ) (Z : Rot E)
    (ne : (bucket A₁ g₁ Z).Nonempty) :
    (𝔼 x ∈ bucket A₁ g₁ Z, forecast P A₁ R₀ x) ≤ 10 := by
  have w : (1+level P A₁)^2 ≤ 4 := by
    apply (pow_le_pow_left₀ (by linarith [level_nn P A₁])
      (show 1+level P A₁ ≤ 2 by linarith only [level_le P h]) 2).trans
    norm_num
  have r := level_le P (ne.image (Prod.fst : Rot E × Rot E → Rot E))
  exact ((forecast_bucket (P:=P) far fine p cl Z).2.2 ne).trans (by
    linarith only [w,mul_le_mul_of_nonneg_left r (sq_nonneg (1+level P A₁)),e])

theorem forecast_gain {G W : ℕ} (h : A₁.Nonempty) (far : HSSeparated A₁ σ)
    (fine : 2*δ ≤ σ) (p : δ ≤ ε) (e : ε ≤ 1) (ep : 0 < ε)
    (start : 10*ε ≤ level P A₁)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (g₁ x*R₀)‖ ≤ δ)
    (into : ∀ x ∈ A₁ ×ˢ A₁, g₁ x ∈ A₂)
    (pos : 0 < W) (budget : A₂.card^2 ≤ G*(A₁ ×ˢ A₁).card) (pay : 10*G/W ≤ 10*ε)
    (mix : 2*level P A₁*(1+level P A₁)-ε ≤ 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ R₀ x) :
    ∃ C ⊆ A₁, C.Nonempty ∧ A₂.card ≤ W*C.card ∧
      2*level P A₁*(1+level P A₁)-19*ε < (1+level P A₁)^2*level P C := by
  let y := 2*level P A₁*(1+level P A₁)-13*ε
  have yp : 0 ≤ y := by unfold y; nlinarith only [ep,start,sq_nonneg (level P A₁)]
  have m : y+10*G/W < 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ R₀ x := by
    unfold y
    linarith only [pay,mix,ep]
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into pos budget yp
    (fun Z _ => forecast_large h far fine p e cl Z) m
  obtain ⟨sub,card,ub⟩ := forecast_bucket (P:=P) far fine p cl Z
  refine ⟨(bucket A₁ g₁ Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp]

end Front
end BGT.Gap.Power.Rotations
