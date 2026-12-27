/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNoSample

/-! A lower trace outside small spaces forces a lower spectral edge by rigidity. -/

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


def Spread (r : ℕ) (W : E →L[ℝ] E) : Prop :=
  ∀ f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E, ∀ u : Finset (Fin (finrank ℝ E)),
    u.card ≤ r → 1/8 ≤ ∑ i ∈ uᶜ, ⟪W (f i),f i⟫

variable {g θ τ : ℝ}

theorem Spread.lower (h : Spread r W) (c : Covariance W)
    (hard : Rigid s (fun i => op (B i)) r τ)
    (fix : Fixed s B W ε) (p : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (small : (finrank ℝ E:ℝ)*(θ+(finrank ℝ E:ℝ)*g) < 1/8)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ Pᗮ < r ∧ ∀ x ∈ P, θ*‖x‖^2 ≤ ⟪W x,x⟫ := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,_⟩ := diag_data c d
  obtain ⟨u,_,sep,hi,lo⟩ := cut_positive gp p pay nn tr
  refine ⟨axis f u,?_,fun _ hx => high_quad d (fun i hi' => (hi i hi').le) hx⟩
  have stable : Fixed s B (axis f u).starProjection τ := by
    intro i hi'
    have j := d.cut (X:=op (B i)) sep gp (fix i hi')
    rw [Fintype.card_fin] at j
    exact j.trans fit
  rcases hard (axis f u) stable with a|b
  · rw [axis_rank] at a
    rw [Fintype.card_fin] at lo
    have z := h f u a.le
    simp only [diag_entry d] at z
    have e := z.trans (sum_le_sum (fun i hi' => lo i (mem_compl.mp hi')))
    rw [sum_const,nsmul_eq_mul] at e
    have k := card_le_univ uᶜ
    rw [Fintype.card_fin] at k
    exact False.elim (small.not_ge (e.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr k) (by positivity))))
  exact b

end Front
end BGT.Gap.Power.Rotations
