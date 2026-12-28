/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeriesExtend

/-! A uniform ordinary polynomial on contractions using only scalar and trace tests. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

open Growth.ScalarGrid.Perturb (Inputs)

variable {k A L J : ℕ} {ε : ℝ}

def price (N k L : ℕ) :=
  Real.exp (140789*(↑(k*L):ℝ)) + bound N k L

theorem adjoint_polynomial (v : Inputs N k A L J ε) (h : k+1 ≤ N) :
    ∃ P : MvPolynomial (Cells N) ℂ, P.totalDegree ≤ 264978*(k*L)+2*J ∧
      eval (inputs 1 1) P = 1 ∧
      (∀ V : Mat N, ‖V‖ ≤ 1 → ‖eval (inputs V (star V)) P‖ ≤ 2^J * bound N k L) ∧
      ∀ (V : Mat N) (s : ℕ) (p : ℝ), ‖V‖ ≤ 1 → A < s → s ≤ L →
        0 ≤ p → p ≤ 1/4 → ScalarTests V s ε p →
        ‖eval (inputs V (star V)) P‖ ≤ price N k L * (4*p)^(J+1) := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨P,d,i,g,r⟩ := finite_polynomial v h
  refine ⟨P,d,i,fun V c => g V (star V) c ((norm_star V).trans_le c) (residual_bound V c),?_⟩
  intro V s p c lo hi pn pu hs
  obtain ⟨ξ,a,b⟩ := hs.1
  have w := adjoint_defect c (show 0 < s by omega) a b (by linarith only [pu])
  have u : 2*p ≤ 1/2 := by linarith only [pu]
  obtain ⟨Y,e⟩ := inverse_of_close (w.trans_lt (by linarith only [u]))
  obtain ⟨z,m,q⟩ := spectral_tests c e hs
  have t := fun δ : ℝ => r V (star V) Y s z p δ c ((norm_star V).trans_le c)
    e m lo hi pn pu q
  unfold price
  rw [add_mul]
  by_cases pp : 0 < p
  · have f := t (2*p) (by positivity) u w
    rwa [smallValue,show 2*(2*p) = 4*p by ring] at f
  have eq := le_antisymm (le_of_not_gt pp) pn
  rw [show (4*p)^(J+1) = 0 by simp [eq],mul_zero,mul_zero,add_zero]
  apply close_endpoint (K := bound N k L) (j := J) (by unfold bound; positivity)
  intro δ dp db
  have f := t δ dp db (w.trans (by rw [eq,mul_zero]; exact dp.le))
  simpa [smallValue,eq] using f

end Growth.ScalarGrid.Compression

end
