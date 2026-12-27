/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairChart

/-! The source and the weights have exactly the squared norm of the original tensor. -/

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


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}


variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}


open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}


variable {i j : ↥o}


theorem TwoIndex.source_energy (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ∑ l, ‖h.source b₀ u l‖^2 = ∑ l, ‖u l‖^2 := by
  rw [← (h.chart D₀).symm.sum_comp]
  simp only [Fintype.sum_prod_type,source,pack_norm]
  rw [sum_comm (s:=univ) (f:=fun a : D₀ => fun b : D₀ =>
    ∑ r, ‖u ((h.chart D₀).symm ((a,b),r))‖^2)]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

omit [FiniteDimensional ℝ E] in
theorem columns_energy (o : Finset Ω) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ∑ l, ∑ r, columns o b₀ u l r ^ 2 = ∑ l, ‖u l‖^2 := by
  rw [← (splitSet o D₀).symm.sum_comp]
  simp only [Fintype.sum_prod_type,columns]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => b₀.sum_sq_inner_left _

theorem TwoIndex.mixing (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (en : ∑ l, ‖u l‖^2 ≤ 1) :
    Mixing (h.source b₀ u) (columns o b₀ u) (h.combo b₀ u) :=
  ⟨(h.source_energy b₀ u).le.trans en,(columns_energy o b₀ u).le.trans en,fun _ _ => rfl⟩


end Front
end BGT.Gap.Power.Rotations
