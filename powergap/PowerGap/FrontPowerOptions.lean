/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerLight

/-! The alternatives after power balancing on the chosen summand. -/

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


open Sketch.Spectrum

def PowerOptions (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q l k : ℕ) : Prop :=
  ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), invPower t k ≤ |tau (P.starProjection*op Y)| ∧
    (LightAt Y t 13200000 ∨ (invPower t 6600000 ≤ |tau (P.starProjection*op Y)| ∧
      LightAt Y t 11500000) ∨ (invPower t 5750000 ≤ |tau (P.starProjection*op Y)| ∧
        bias J Y ≤ 1/100 ∧ bias J (Y^2) ≤ 1/100))

theorem Signal.balance [Nontrivial E] (w : Signal D T J P t n q l k)
    (h : HighLaw D T J t n q) (s : ScalarList J K) (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (g : ProbeSpace t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (high : t^53999000 < finrank ℝ E) (lo : 3 ≤ l) (hi : l ≤ 140000) :
    PowerOptions D T J P t n q l k := by
  obtain ⟨X,x,r,a⟩ := w
  have p : 0 < orderTime t := pow_pos (pow_pos (by omega : 0 < t) _) _
  have c {r : ℕ} (le : r ≤ orderTime t) := h.step s big one x lo hi le
  rcases power_choice big base r (c (r:=1) p) P with small|⟨i,b⟩
  · refine ⟨X,range_le one (Nat.mul_le_mul_right n (height_le big (by omega : l ≤ l+1))) x,
      a,Or.inl ?_⟩
    have f := shifted_light big g v.trace high (by decide : 13200000 ≤ 53999000) small
    rwa [pow_one] at f
  obtain ⟨d,e,f,m⟩ := b.strengths big r
  rw [strength,pow_one] at d
  have ip : i ≤ orderTime t := b.2.1
  refine ⟨X^i,power_inside big one x lo ip,a.trans d,Or.inr ?_⟩
  rcases le_total (strength P X i) (invPower t 5750000) with y|y
  · exact Or.inl ⟨e,shifted_light big g v.trace high (by decide) (b.sum big base (c ip) y)⟩
  exact Or.inr ⟨y,f,m⟩

end Front
end BGT.Gap.Power.Rotations
