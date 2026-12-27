/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSquareRange

/-! The squaring assertion follows from the existing field design. -/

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


theorem FieldDesign.square (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n) :
    SquareStep (relatives s B) T J t n (reachField η (tower t 22830000)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  intro l h _ X x
  have b := m.short_rows a z.high z.units (norm_op X)
    (show ‖adjoint (op X)‖ ≤ 1 by rw [adj_op_inv]; exact norm_op _)
  obtain ⟨w,r,c,_⟩ := one_atom_pair (fun _ => scaledErrors_nonneg a.huge _ _)
    (fun _ => scaledErrors_nonneg a.huge _ _) b b
  have y := m.diffs o (relatives_inv s B) r
  exact ⟨_,range_comm z.big o (relatives_inv s B) pn (by omega) x y,
    square_rows z.units a (word_central z.left (in_range.mp x).1) (word_central z.left y) c⟩

end Front
end BGT.Gap.Power.Rotations
