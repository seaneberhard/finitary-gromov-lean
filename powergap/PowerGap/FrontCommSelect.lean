/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCommPrice

/-! A single atom attains the target trace and the required projection estimates. -/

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


open scoped commutatorElement

theorem comm_atom [Nontrivial E] (big : 120000000 ≤ t) (lo : k ≤ 5750000)
    (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ (tower t 10000)⁻¹)
    (x : invPower t k ≤ |tau (P.starProjection*op X)|)
    {F : Rot E → ℝ} (p : ∀ U, 0 ≤ F U) (a : (symLaw μ).mean F ≤ (power t 12500000)⁻¹) :
    ∃ i ∈ (symLaw μ).atoms, F i.2 ≤ 1 ∧
      invPower t (k+k+100000) ≤ |tau (P.starProjection*op ⁅X,i.2⁆)| := by
  have v := comm_gain big lo (x.trans (comm_center h X)) (comm_square h X) a
  let f := fun U : Rot E => tau (P.starProjection*op ⁅X,U⁆)
  obtain ⟨i,u,b⟩ := max_mark (symLaw μ) (fun V => f V-F V)
  have d : (symLaw μ).mean (fun V => f V-F V) = (symLaw μ).mean f-(symLaw μ).mean F := by
    simp only [Law.mean,smul_sub,sum_sub_distrib]
  rw [d] at b
  have r := v.trans b
  have e : f i.2 ≤ 1 := (le_abs_self _).trans (by
    simpa only [strength,pow_one] using (strength_unit P ⁅X,i.2⁆ 1).2)
  have y := invPower_pos (by omega : 6000001 ≤ t) (k+k+100000)
  exact ⟨i,u,by linarith only [y,e,r],(r.trans (sub_le_self _ (p _))).trans (le_abs_self _)⟩

end Front
end BGT.Gap.Power.Rotations
