/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwoChart

/-! Flatten the original array along two of its inputs and expand the covariance using its remaining columns. -/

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


def TwoIndex.chart (h : TwoIndex i j) (D₀ : Type) :
    (Ω → D₀) ≃ (D₀ × D₀) × (Vacant o → D₀) :=
  (splitSet o D₀).trans (Equiv.prodCongr (h.coords D₀) (Equiv.refl _))

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.read (h : TwoIndex i j) (x : Ω → D₀) :
    h.chart D₀ x = ((x i,x j),(splitSet o D₀ x).2) := rfl

def TwoIndex.source (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (l : (Vacant o → D₀) × D₀) :=
  pack b₀ fun a => u ((h.chart D₀).symm ((a,l.2),l.1))

def columns (o : Finset Ω) (b₀ : OrthonormalBasis D₀ ℝ E) (u : (Ω → D₀) → E)
    (l : (↥o → D₀) × D₀) (r : Vacant o → D₀) :=
  ⟪u ((splitSet o D₀).symm (l.1,r)),b₀ l.2⟫

def TwoIndex.combo (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (l : ((↥o → D₀) × D₀) × D₀) :=
  ∑ r, columns o b₀ u l.1 r • h.source b₀ u (r,l.2)

theorem TwoIndex.listed (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    Listed (leading i) b₀ (twinRows b₀ o u) (h.rest D₀) (h.combo b₀ u) := by
  intro f
  rw [twinRows,mixedRows_basis,combo,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul,smul_apply,source,pack_at]
  have eq : (h.coords D₀).symm (f (leading i),f (leading j)) =
      fun k => f (leading k) := (h.coords D₀).symm_apply_eq.mpr rfl
  change columns o b₀ u ((fun k => f (.inl (.inr k))),f (.inr ())) r •
      u ((splitSet o D₀).symm ((fun k => f (leading k)),r)) =
    columns o b₀ u ((fun k => f (.inl (.inr k))),f (.inr ())) r •
      u ((splitSet o D₀).symm ((h.coords D₀).symm (f (leading i),f (leading j)),r))
  rw [eq]


end Front
end BGT.Gap.Power.Rotations
