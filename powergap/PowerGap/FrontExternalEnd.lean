/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExternalComm

/-! Every return persists on the same large projection. -/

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


theorem Shield.approx [Nontrivial E]
    (w : Shield (relatives s B) t n (reachField η (tower t 22830000)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 22830000)) l)
    (hl : l ≤ heightN t 22690000) (r : 0 < n) (k : heightN t 600000*n ≤ heightN t 22690000)
    (c : LineScalar J K M) (h : ‖frame (op X-M)‖ ≤ 1/10^12) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ P.starProjection*N=N*P.starProjection ∧
      ‖(op X-N)*P.starProjection‖ ≤ (tower t 22600000)⁻¹ := by
  have f : Fixed ((relatives s B)^(heightN t 600000*n*reachField η (tower t 22830000)))
      id (op X) (tower t 22700000)⁻¹ := by
    intro Z y
    exact m.external_comm z x y hl k (c.comm (word_central z.left y) (word_central z.right y)) h
  obtain ⟨N,L,u,v⟩ := w.scalar m z r (norm_op X) (inv_pos.mpr (tower_pos _ _)).le f
  exact ⟨N,L,u,w.central m z L,v.trans (external_price z.big z.dim)⟩

end Front
end BGT.Gap.Power.Rotations
