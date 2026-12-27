/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSlotNorm

/-! A marginal estimate under one common projection chosen independently of the covariance and of its decomposition. -/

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


variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}


theorem Selected.slot (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {H : G →L[ℝ] G} {D₀ : Rot E → Rot G} {j : E → F → G} {h : Ω → G}
    {w g : Ω → (E →L[ℝ] F)}
    (decomp : Decomposes H o h) (link : Factors j h w) (size : ∑ l ∈ o, ‖vec (w l)‖^2 ≤ 1)
    (length : ∀ x y, ‖j x y‖ = ‖x‖*‖y‖)
    (action : ∀ U : Rot E, ∃ V : Rot F, ∀ x y, j (U x) (V y) = D₀ U (j x y))
    (fix : Fixed (relatives u B) D₀ H ε)
    (fee : (finrank ℝ F:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (sub : q₀ ⊆ o)
    (le : ∀ l ∈ q₀, ∀ x, ‖g l x‖ ≤ ‖w l (Cᗮ.starProjection x)‖) :
    (finrank ℝ E:ℝ)*‖slotCov q₀ g‖ ≤ 3 := by
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  have r : Fixed (relatives u B) id (slotCov o w) ((testScale t)^4*rankTime t k η i) := by
    intro U hu
    obtain ⟨V,act⟩ := action U
    exact (decomp.slot_fixed link length U V _ act (fix U hu)).trans fee
  exact (le_div_iff₀' pos).mp (slot_dominate (by positivity) sub
    (d.one_slot z cap stop ext (slot_cov size) r) le)


end Front
end BGT.Gap.Power.Rotations
