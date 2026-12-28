/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetTopDouble

/-! The simultaneous selector with uniform weighted bound. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Traces

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Seam (mass mass_nonneg)
open MvPolynomial

variable {k N : ℕ}

open Growth.ScalarGrid.Perturb (Inputs Fits ratio)
variable {P : MvPolynomial (Pair k) ℂ} {z : Fin N → ℂ} {A L J : ℕ} {ε : ℝ}

theorem weighted_selector (v : Inputs N k A L J ε) (h : k+1 ≤ N) :
    ∃ f : Expression, f.eval (1 : Fin N → ℂ) = 1 ∧
      f.factors ≤ k+1 ∧ f.degree ≤ 264978*(k*L) ∧
      f.weight N ≤ Real.exp (8300*(↑(k*L):ℝ)) * 2^(2*(k+1)) ∧
      ∀ {s : ℕ} {a : Fin N → ℂ} {p : ℝ}, A < s → s ≤ L → 0 ≤ p → p ≤ 1/4 →
        Fits s a ε p → (∀ i, 1/2 ≤ ‖a i‖) ∧
        ‖f.eval a‖ ≤ Real.exp (140789*(↑(k*L):ℝ)) * (4*p)^(J+1) := by
  obtain ⟨P,e,d,m,small⟩ := v.scalar_selector
  obtain ⟨f,r,w,y,u⟩ := weighted_average h P
  refine ⟨f,(r _).trans (averaged_one h e),w,by omega,
    u.trans (mul_le_mul_of_nonneg_right m (by positivity)),?_⟩
  intro s a p free sl lo hi fit
  obtain ⟨nz,est⟩ := small free sl lo hi fit
  rw [r]
  exact ⟨nz,averaged_bound h est⟩

end Growth.ScalarGrid.Traces

end
