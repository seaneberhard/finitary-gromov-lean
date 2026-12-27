/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCombine
public import PowerGap.FrontGluing

/-! A terminal family with a list of small summands and nearly constant large summands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {r : ℕ}

def FixedOn (s : Finset I) (B : I → Rot E) :=
  ∀ i ∈ s, ∀ j ∈ s, ‖op (B i)-op (B j)‖ ≤ 1/4000

def Leaves (s : Finset I) (B : I → Rot E) (q r : ℕ) (δ : ℝ) :=
  ∃ (m : Model E) (Z : Rot E) (f : I → m.Letters),
     Fintype.card m.idx*r ≤ finrank ℝ E ∧
     (∀ i ∈ s, ‖op (B i)-op (Z*m.act (f i))‖ ≤ δ) ∧
     ∀ j, finrank ℝ (m.block j).pts ≤ q ∨ FixedOn s (fun i => f i j)

theorem Leaves.stop (size : r ≤ finrank ℝ E) (pos : 0 ≤ δ)
    (stop : finrank ℝ E ≤ q ∨ FixedOn s B) : Leaves s B q r δ := by
  refine ⟨Model.single E,1,fun i _ => B i,?_,?_,?_⟩
  · change Fintype.card Unit * r ≤ _
    rw [Fintype.card_unit,one_mul]
    exact size
  · intro i _
    change ‖op (B i)-op (1 * B i)‖ ≤ _
    rwa [one_mul,sub_self,norm_zero]
  intro j
  exact stop

omit [FiniteDimensional ℝ E] in
theorem Leaves.sub {t : Finset I} (h : Leaves s B q r δ) (ts : t ⊆ s) : Leaves t B q r δ := by
  obtain ⟨m,Z,f,w,a,b⟩ := h
  refine ⟨m,Z,f,w,fun i hi => a i (ts hi),fun j => (b j).imp_right ?_⟩
  exact fun h i hi l hl => h i (ts hi) l (ts hl)

end Front
end BGT.Gap.Power.Rotations
