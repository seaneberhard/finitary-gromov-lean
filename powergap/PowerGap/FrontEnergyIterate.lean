/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergySize

/-! Ascent of the projected score through a prescribed number of rounds. -/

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


theorem projected_rounds [Nontrivial E] (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (law : LawWords μ D (heightN t 700000*n*q))
    (c : TraceFactors μ P ((t:ℝ)^50000)⁻¹ (tower t 20000)⁻¹)
    (w : A₁ ⊆ normalRange D T q (heightN t 300000*n))
    (far : HSSeparated A₁ (1/10^11)) (cost : A₂.card ≤ 2^k*A₁.card)
    (low : invPower t 90000000 ≤ level P A₁) (a₀ : 0 ≤ b) (start : b ≤ level P A₁)
    (room : 2^j*(k+t^4)+2 ≤ H) (size : 2^H ≤ A₂.card) (p : l ≤ j) :
    ∃ C ⊆ A₁, 3 ≤ C.card ∧ A₂.card ≤ 2^charges t k l*C.card ∧
      level P A₁ ≤ level P C ∧ ((15999/8000)^l*b)*(1-level P C) ≤ level P C := by
  induction l with
  | zero =>
    refine ⟨A₁,Subset.rfl,charge_three room p size cost,cost,le_rfl,?_⟩
    rw [pow_zero,one_mul]
    exact (mul_le_of_le_one_right a₀ (sub_le_self _ (level_nn _ _))).trans start
  | succ i ih =>
    obtain ⟨C,u,sz,k₁,l₁,y⟩ := ih (by omega)
    have sep : HSSeparated C (1/10^11) := fun _ x _ z => far _ (u x) _ (u z)
    obtain ⟨F,f,_,k₂,l₂,o⟩ := ascend_projected big g one sym net law c (u.trans w)
      (card_pos.mp (by omega)) sep k₁ (low.trans l₁) (level_gap big sz sep P) y
    rw [← charges] at k₂
    refine ⟨F,f.trans u,charge_three room p size k₂,k₂,l₁.trans l₂,?_⟩
    rw [pow_succ',mul_assoc _ _ b]
    exact o

end Front
end BGT.Gap.Power.Rotations
