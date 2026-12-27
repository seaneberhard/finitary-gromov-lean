/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontScreenMotion

/-! Two successive one-input projections realize the screen on three slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


open CutGram
variable [DecidableEq Ω]


variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}


omit [DecidableEq (Rot E)] [Nonempty D₀] in
theorem Steady.mask (mov : Steady D b₀ x δ) (en : ∑ l, ‖x l‖^2 ≤ 1)
    (al : Aligned b₀ z₀ C) (fix : Fixed D id C.starProjection ε) (k : Ω) :
    Steady D b₀ (screened z₀ {k} (Cᗮ.starProjection ∘ x)) (δ+4*ε) := by
  intro V hv
  have a := motion_mask al en V k (rowBasis {l // l ≠ k} D₀)
  have d : commError C.starProjection V ≤ ε := fix V hv
  linarith only [a,d,mov V hv]

omit [DecidableEq (Rot E)] [Nonempty D₀] [Fintype Ω] [Fintype D₀] in
theorem two_masks (C : Submodule ℝ E) (z₀ : Finset D₀) (x : (Ω → D₀) → E)
    (a b : Ω) (n : a ≠ b) :
    screened z₀ {a,b} (Cᗮ.starProjection ∘ x) =
      screened z₀ {a} (Cᗮ.starProjection ∘ screened z₀ {b} (Cᗮ.starProjection ∘ x)) := by
  funext f
  simp only [screened,walshMask,prod_insert (show a ∉ ({b} : Finset Ω) by simp [n]),
    prod_singleton,Function.comp_apply,map_smul,mul_smul,
    starProjection_eq_self_iff.mpr (proj_mem Cᗮ (x f))]

omit [DecidableEq (Rot E)] [Nonempty D₀] in
theorem Steady.twice (mov : Steady D b₀ x δ) (en : ∑ l, ‖x l‖^2 ≤ 1)
    (al : Aligned b₀ z₀ C) (fix : Fixed D id C.starProjection ε)
    (size : o.card = 2) (le : δ ≤ ε) (p : 0 ≤ ε) :
    Steady D b₀ (screened z₀ o (Cᗮ.starProjection ∘ x)) (20*ε) := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp size
  rw [two_masks C z₀ x a b n]
  exact ((mov.mask en al fix b).mask ((masked_energy _ _ _ _).trans en) al fix a).relax
    (by linarith only [le,p])


end Front
end BGT.Gap.Power.Rotations
