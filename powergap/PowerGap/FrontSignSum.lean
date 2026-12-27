/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSignSeries

/-! The variance on a compressed tensor only needs pair and triple estimates. -/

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


variable [DecidableEq D₀] [DecidableEq Ω] {z₀ : Finset D₀} {α β a : ℝ}


omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] [DecidableEq Ω] [Fintype Ω] [Fintype D₀] in
theorem screen_norm (z₀ : Finset D₀) (s : Finset Ω) (x : (Ω → D₀) → E) (i : Ω → D₀) :
    ‖screened z₀ s x i‖ ≤ ‖x i‖ := by
  rw [screened,norm_smul,walshMask,norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
  intro j _
  unfold gate
  split <;> simp

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem sign_sum (en : ∑ i, ‖x i‖^2 ≤ 1)
    (ap : 0 ≤ a) (lo : 0 ≤ α) (hi : 0 ≤ β) (fit : (Fintype.card Ω:ℝ)*(2/a) ≤ 1/2)
    (pair : ∀ s : Finset Ω, s.card = 1 → purity (splitSet s D₀) (screened z₀ s x) ≤ α)
    (triple : ∀ s : Finset Ω, s.card = 2 → purity (splitSet s D₀) (screened z₀ s x) ≤ β) :
    signLoss a z₀ x ≤
        (Fintype.card Ω:ℝ)*(2/a)*α + ((Fintype.card Ω:ℝ)*(2/a))^2*β +
         2*((Fintype.card Ω:ℝ)*(2/a))^3 := by
  let f := levelCost (2/a) α β
  have b (s : Finset Ω) (h : s ∈ univ.powerset.erase ∅) :
      (2/a)^s.card * purity (splitSet s D₀) (screened z₀ s x) ≤ f s.card := by
    have u : s.card ≠ 0 := fun hu => (mem_erase.mp h).1 (card_eq_zero.mp hu)
    unfold f levelCost
    rw [ite_eq_right u]
    split
    next e => rw [e,pow_one]; exact mul_le_mul_of_nonneg_left (pair s e) (by positivity)
    split
    next e => rw [e]; exact mul_le_mul_of_nonneg_left (triple s e) (by positivity)
    refine mul_le_of_le_one_right (by positivity) ((purity_le _ _).trans ?_)
    have w := (sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (screen_norm z₀ s x i) 2)).trans en
    exact pow_le_one₀ (sum_nonneg fun i _ => sq_nonneg _) w
  refine (sum_le_sum b).trans ?_
  rw [sum_erase_eq_sub (by simp),card_empty,show f 0 = 0 by simp [f,levelCost],sub_zero,
    sum_powerset_apply_card f,card_univ]
  exact level_series (by positivity) lo hi fit

end Front
end BGT.Gap.Power.Rotations
