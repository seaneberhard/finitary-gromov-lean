/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCompressedPacket

/-! The spectral cut used for a covariance, retaining the positive lower bound on the selected eigenvalues. -/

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


variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}


-- Refine PowerGap.SpectralPeak.cut_top with a lower endpoint, so its range lies in that of W.
omit [FiniteDimensional ℝ E] in
theorem cut_positive (gp : 0 < g) (p : 0 < θ) (pay : 1 ≤ n*θ)
    (nn : ∀ i, 0 ≤ w₀ i) (trace : ∑ i, w₀ i ≤ 1) :
    ∃ u : Finset ι, u.card ≤ n ∧ Separated u w₀ g ∧ (∀ i ∈ u, θ < w₀ i) ∧
      ∀ i ∉ u, w₀ i ≤ θ+(Fintype.card ι:ℝ)*g := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => w₀ i-θ) gp
  let u : Finset ι := {i | θ+x < w₀ i}
  have low (i) (hi : i ∉ u) : w₀ i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ w₀ i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  refine ⟨u,?_,?_,fun i hi => by linarith [high i hi],fun i hi => (low _ hi).trans (by linarith)⟩
  · have c : u.card*θ ≤ n*θ := by
      calc
        _ = ∑ _ ∈ u, θ := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ u, w₀ i := sum_le_sum fun i hi => by linarith [high _ hi]
        _ ≤ ∑ i, w₀ i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)
        _ ≤ _ := trace.trans pay
    exact_mod_cast (le_of_mul_le_mul_right c p)
  intro i hi j hj
  exact le_trans (by linarith [high i hi,low j hj] : g ≤ w₀ i-w₀ j) (le_abs_self _)


end Front
end BGT.Gap.Power.Rotations
