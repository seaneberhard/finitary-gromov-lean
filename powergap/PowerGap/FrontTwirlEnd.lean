/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlPair

/-! Joint choice of a projection, a comparison law and two nested covering nets. -/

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


def Platform (D T : Finset (Rot E)) (t n q : ℕ) (Q P : Submodule ℝ E)
    (μ : Law E) (A C : Finset (Rot E)) : Prop :=
  RangePair D T q t n A C ∧ Shield D t n q Q P ∧
  LawWords μ D (heightN t 700000*n*q) ∧
  TraceFactors μ P ((t:ℝ)^50000)⁻¹ (tower t 20000)⁻¹

theorem FieldDesign.platform (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) :
    ∃ n P μ A C, Platform (relatives s B) T t n (reachField η (tower t 22830000)) Q P μ A C := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨n,A,C,u⟩ := m.pair z g
  let q := reachField η (tower t 22830000)
  obtain ⟨P,v⟩ := m.shield z n q
  obtain ⟨μ,w,h⟩ := side_law z.big z.dim (rel_one z.ne) n q
    (by decide : 60000 ≤ 600000) (by decide : 600000 < 700000)
  have f := Shield.factors (η:=η) v m z u.pos h
  exact ⟨n,P,μ,A,C,u,v,w,f⟩

end Front
end BGT.Gap.Power.Rotations
