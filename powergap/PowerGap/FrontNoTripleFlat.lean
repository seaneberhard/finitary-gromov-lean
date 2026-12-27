/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontChartEnergy

/-! A large three-slot covariance is impossible when its three individual marginals are small. -/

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


variable {i₀ j₀ : ↥o}

theorem Selected.no_triple_flat (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+37 ≤ t)
    (h : TwoIndex i₀ j₀)
    (flat : SliceFlat (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t 4600000 < purity (splitSet o D₀) x)
    (move : Steady (relatives u B) b₀ x (20 * tightTime t k η i)) : False := by
  have mix := h.mixing b₀ en
  have a := twin_norm b₀ o x (rowBasis (Twin o) D₀)
  rw [pack_norm] at a
  have m : ∑ f, ‖twinRows b₀ o x f‖^2 ≤ 1 :=
    a.le.trans ((purity_le _ x).trans (pow_le_one₀ (by positivity) en))
  have l := mix.lower
  rw [← Module.finrank_eq_card_basis b₀.toBasis] at l
  refine d.no_listed z cap stop (mix.slots (by positivity) flat across) (h.listed b₀ x)
    (twin_support support b₀ o) m (high.trans_eq a.symm) l ((move.twin en o).relax ?_)
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have b := z.test_room.1
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((by linarith : 2*20 ≤ testScale t).trans (le_self_pow₀ (by linarith) (by decide))) tp


end Front
end BGT.Gap.Power.Rotations
