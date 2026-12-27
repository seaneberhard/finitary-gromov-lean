/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOneTwin

/-! The partial trace of the squared covariance cannot meet the three marginal bounds. -/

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


omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem twin_support (supp : ∀ j, x j ∈ P) (b₀ : OrthonormalBasis D₀ ℝ E)
    (o : Finset Ω) (f : Twin o → D₀) : twinRows b₀ o x f ∈ P := by
  rw [twinRows,mixedRows_basis]
  exact P.sum_mem fun j _ => P.smul_mem _ (supp _)

theorem Selected.no_listed (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+37 ≤ t)
    (h : TripleFlat z₁ (3/(finrank ℝ E:ℝ))) (eq : Listed tag b₀ x L₀ z₁)
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t 4600000 < ∑ j, ‖x j‖^2)
    (mass : (∑ j, ‖z₁ j‖^2)^4 ≤ (finrank ℝ E:ℝ)*‖raw z₁‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^20 * tightTime t k η i)) : False := by
  rw [eq.energy] at high
  refine d.no_fourth z cap stop h (lone_three tag) eq.twin
    (twin_support support b₀ {tag}) (enough_mass z.big high mass) ?_
  refine (move.twin en {tag}).relax ?_
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have a := z.test_room.1
  have q : 2 ≤ testScale t := by linarith
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ tp
  refine (mul_le_mul_of_nonneg_right q (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)


end Front
end BGT.Gap.Power.Rotations
