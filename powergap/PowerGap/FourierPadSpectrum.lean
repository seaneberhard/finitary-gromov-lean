/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadSelect
public import PowerGap.GridJetSeriesFlat

@[expose] public noncomputable section
namespace Growth.FourierPad

open Finset
open scoped ComplexConjugate

variable {s N i j r : ℕ} {ζ : ℂ} {D : Finset ℕ} {δ : ℝ} {f : Fin N → ℂ}

open Growth.ScalarGrid.Traces Growth.ScalarGrid.Compression Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Perturb (Inputs)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 850000

variable {n k A L J : ℕ} {ε : ℝ}

theorem padded_weighted_selector (v : Inputs (N+N) k A L J ε) (h : k+1 ≤ N) :
    ∃ f : Expression, f.eval (1 : Fin N → ℂ) = 1 ∧
      f.factors ≤ k+1 ∧ f.degree ≤ 264978*(k*L) ∧
      f.weight N ≤ Real.exp (8300*(↑(k*L):ℝ)) * 2^(2*(k+1)) ∧
      ∀ {s : ℕ} {a : Fin N → ℂ} {p : ℝ}, A < s → s ≤ L → 0 ≤ p → p ≤ 1/4 →
        Growth.FourierPad.Fits s a ε p → (∀ i, 1/2 ≤ ‖a i‖) ∧
        ‖f.eval a‖ ≤ Real.exp (140789*(↑(k*L):ℝ)) * (4*p)^(J+1) := by
  obtain ⟨P,e,d,m,small⟩ := selector v
  obtain ⟨f,r,w,y,u⟩ := weighted_average h P
  refine ⟨f,(r _).trans (averaged_one h e),w,by omega,
    u.trans (mul_le_mul_of_nonneg_right m (by positivity)),?_⟩
  intro s a p free sl lo hi fit
  obtain ⟨nz,est⟩ := small free sl lo hi fit
  rw [r]
  exact ⟨nz,averaged_bound h est⟩

def Tests (V : Mat n) (s : ℕ) (ε p : ℝ) : Prop :=
  (∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ‖V^s - ξ • (1 : Mat n)‖ ≤ p) ∧
  Sparse s n (fun j => ‖tr n (V^j)‖ + n*(j*p)) ε

theorem padded_spectral_tests {V Y : Mat n} {s : ℕ} {ε p : ℝ}
    (c : ‖V‖ ≤ 1) (e : Y * V = 1) (h : Growth.FourierPad.Tests V s ε p) :
    ∃ z : Fin n → ℂ, Spectrum V Y z ∧ Growth.FourierPad.Fits s z ε p := by
  obtain ⟨z,hz,t⟩ := schur e
  obtain ⟨ξ,hξ,b⟩ := h.1
  refine ⟨z,hz,?_,⟨ξ,hξ,fun i => (t s ξ i).trans b⟩,?_⟩
  · intro i
    have a := t 1 0 i
    simp only [pow_one,sub_zero,zero_smul] at a
    exact a.trans c
  have r (j : ℕ) : tr n (V^j) = ∑ i, z i ^ j := by
    simpa [powerSum,term] using hz (j,0)
  simpa only [r] using h.2

end Growth.FourierPad
end
