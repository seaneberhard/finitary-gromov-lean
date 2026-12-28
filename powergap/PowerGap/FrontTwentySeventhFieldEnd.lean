/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRenewal

/-! The initial choice and all subsequent choices in the same configuration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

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

theorem FieldData.false_of_prior [Finite I] (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (base : divisorBase ≤ t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1153847 4153870) (b : r ≤ t) :
    False := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨T,Q,law,n,P,μ,A,C,m,v,f,sn,d⟩ := z.selection g old a cp b
  have o : 1 ∈ relatives s B := rel_one z.ne
  have r₀ := m.spreads z g v.1.pos v.2.1
  have hi := (m.square z g v.1.pos).high f v.2.1 r₀ o z.big
  have rep := m.renewal z g base cp b v.1.pos sn hi
  exact (d hi rep).forbid hi r₀ z.units v.2.1 z.big g base o z.high

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
