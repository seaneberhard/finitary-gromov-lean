/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTraceBoost

/-! The conjugate count supplies the input to the ascent with no other price. -/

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


def Amplify (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H j w : ℕ) : Prop :=
  ∀ X ∈ normalRange D T q (heightN t 200000*n), LightAt X t j →
    ∀ k ≤ 40000000, invPower t k ≤ |tau (P.starProjection*op X)| → Boost D T P t n q H k w

theorem Platform.amplify [Nontrivial E]
    (v : Platform D T t n (reachField η (tower t 22830000)) Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w e)
    (pay : CountAt D T η t j b₀) :
    Amplify D T P t n (reachField η (tower t 22830000)) (Nat.log 2 A₁.card) j w := by
  intro X x l k lo h
  have a := v.1
  have z := a.span.trans (height_le big (by decide : 21000002 ≤ 22700000))
  have r := Nat.mul_le_mul_right n (height_le big (by decide : 200000 ≤ 1000000))
  have u : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X l (range_normal one x big (r.trans z)) A₁
    (fun _ b => range_normal one (a.small.sub b) big (u.trans z)) a.small.sep
  exact v.boost big g one sym rate x lo h sub sep p

end Front
end BGT.Gap.Power.Rotations
