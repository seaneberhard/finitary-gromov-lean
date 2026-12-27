/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCommSelect

/-! The spectral spreading step on the surviving subspace. -/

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


theorem FieldDesign.spreads (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n)
    (w : Shield (relatives s B) t n (reachField η (tower t 22830000)) Q P) :
    SpreadStep (relatives s B) T J P t n (reachField η (tower t 22830000)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  have c (i : Mark E) (r : i ∈ law.atoms) :
      commError P.starProjection i.2 ≤ (tower t 10000)⁻¹ := by
    have j : 0 < heightN t 500000*n := Nat.mul_pos (height_pos _ _) pn
    exact w.fix i.2 (pow_subset_pow_right o (Nat.le_mul_of_pos_left _ j) (m.atom o r))
  intro l h _ X x b k lo e
  obtain ⟨F,p,y,v⟩ := m.arc g a z.high z.units (word_central z.left (in_range.mp x).1) b
  obtain ⟨i,r,j,f⟩ := comm_atom z.big lo c e p y
  have t₁ := m.diffs o (relatives_inv s B) r
  exact ⟨_,range_comm z.big o (relatives_inv s B) pn h x t₁,v i.2 (word_central z.left t₁) j,f⟩

end Front
end BGT.Gap.Power.Rotations
