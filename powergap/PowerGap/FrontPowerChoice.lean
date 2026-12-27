/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerStep

/-! A first alternative for the trace sum or a power of high stable quality. -/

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

omit [DecidableEq (Rot E)]


open Sketch.Spectrum

def GoodPower (J : E →L[ℝ] E) (P : Submodule ℝ E) (X : Rot E) (t k : ℕ) :=
  let f := quality (returns J X) (strength P X) (orderCap t)
  0 < k ∧ k ≤ orderTime t ∧ f 1 ≤ f k ∧ ((↑(t^18:ℕ):ℝ))^3 ≤ f k ∧
    ∀ j < orderCap t, f (k*(j+1)) ≤ (↑(t^18:ℕ):ℝ)*f k

omit [FiniteDimensional ℝ E] in
theorem power_base (big : 120000000 ≤ t) (d : divisorBase ≤ t) :
    6000001 ≤ t^18 ∧ divisorBase ≤ t^18 ∧ 0 < orderCap t ∧ orderCap t ≤ (t^18)^757662 :=
  ⟨(le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)),
    d.trans (Nat.le_self_pow (by decide) _),pow_pos (by omega : 0 < t) _,
    (order_small big).trans (Nat.pow_le_pow_right (by positivity : 0 < t^18) (by decide))⟩

theorem power_choice [Nontrivial E] (big : 120000000 ≤ t)
    (base : divisorBase ≤ t) (clear : ¬ Resonance J (t^13200000) X)
    (s : ∀ i ≤ orderCap t*orderCap t, ∀ j < i,
      returns J X (1*i) → returns J X (1*j) → returns J X (1*(i-j))) (P : Submodule ℝ E) :
    (∑ j ∈ range (orderCap t), strength P X (1*(j+1))^2 ≤ (t:ℝ)^5670) ∨
      ∃ k, GoodPower J P X t k := by
  obtain ⟨b,d,p,m⟩ := power_base big base
  by_cases g : ∃ j, 0 < j ∧ j ≤ orderCap t ∧
      (↑(t^18:ℕ):ℝ)^3 ≤ quality (returns J X) (strength P X) (orderCap t) j
  · exact Or.inr (loud_quality b p (order_small big) (strength_unit P X) g)
  push Not at g
  have l := quiet_powers (A:=returns J X) (W:=strength P X) b d p m le_rfl
    (fun j jp jj h => clear ⟨j,mem_Icc.mpr ⟨jp,jj⟩,h⟩) s (fun j a c => (g j a c).le)
  rw [Nat.cast_pow,← pow_mul] at l
  exact Or.inl l

end Front
end BGT.Gap.Power.Rotations
