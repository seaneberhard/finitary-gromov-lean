/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGateFlat

/-! All three input estimates needed for the large covariance follow from the one-slot estimate. -/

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
theorem masked_energy (C : Submodule ℝ E) (o : Finset Ω) (z₀ : Finset D₀)
    (x : (Ω → D₀) → E) :
    ∑ l, ‖screened z₀ o (Cᗮ.starProjection ∘ x) l‖^2 ≤ ∑ l, ‖x l‖^2 := by
  refine sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [screened,norm_smul,Function.comp_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (Cᗮ.norm_starProjection_apply_le _)
  rw [walshMask,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => by rw [gate];split <;> simp)

omit [Nonempty D₀] in
theorem Selected.projected_slices (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    {i₀ j₀ : ↥o} (h : TwoIndex i₀ j₀) :
    SliceFlat (h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ x)))
      (3/(finrank ℝ E:ℝ)) := by
  have a := (reframe_total (Sketch.splitAt i₀.val D₀) b₀ x).le.trans en
  exact h.project al (d.moving_slots z stop ext a (move.pairs i₀.val))

theorem Selected.screened_bound (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (size : o.card = 2)
    (moving : Steady (relatives u B) b₀ (screened z₀ o (Cᗮ.starProjection ∘ x))
      (20 * tightTime t k η i)) :
    purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) ≤ invPower t 4600000 := by
  obtain ⟨i₀,j₀,h⟩ := choose_pair size
  have step₀ : k+1 ≤ t := by omega
  by_contra! high
  exact d.no_triple_flat z le_rfl stop h (d.projected_slices z step₀ ext al en move h)
    (h.across (d.projected_slices z step₀ ext al en move h.swap))
    (fun j => orthogonal_le ext.le (Cᗮ.smul_mem _ (proj_mem Cᗮ (x j))))
    ((masked_energy C o z₀ x).trans en) high moving


end Front
end BGT.Gap.Power.Rotations
