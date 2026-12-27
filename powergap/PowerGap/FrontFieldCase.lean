/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldSelect

/-! The same explicit scalar obstruction at ratio 15/7 from the preliminary estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}


theorem Remains.scalar (a : Remains t w) : FieldCase t := by
  obtain ⟨F,f₁,f₂,f₃,f₄,G,W,E,e₁,e₂,e₃,s,B,L,R,δ,ρ,st⟩ := a
  obtain ⟨h,E',g₁,g₂,g₃,v,D,M,N,J,K,cut⟩ := st.scalar
  classical
  exact ⟨duration_p t w 18,↥G,inferInstance,E',g₁,g₂,g₃,inferInstance,
    v,D,J,K,st.frames.track h,Chosen.residual cut⟩

theorem next_field (old : Earlier H) (prior : Prior Q 1506598 4506600)
    (big : 120000000 ≤ t) (limit : 2^(2^64) ≤ t) (f₁ : H ≤ t) (f₂ : Q ≤ t)
    (bad : ¬ Goal15 t) : FieldCase t :=
  (next_15 old prior big limit f₁ f₂ bad).scalar


end Front
end BGT.Gap.Power.Rotations
