/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadComplete
public import PowerGap.GridJetTopRound

@[expose] public noncomputable section
namespace Growth.FourierPad

open Finset
open scoped ComplexConjugate

variable {s N i j r : ℕ} {ζ : ℂ} {D : Finset ℕ} {δ : ℝ} {f : Fin N → ℂ}

open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Perturb (Inputs ratio rounded_list unit_lower common_division)
open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.Multiscale
open MvPolynomial
variable {k A L J : ℕ} {ε : ℝ}

/-- Exceptionally large moment estimates are charged to the sum of errors. -/
def Sparse (s N : ℕ) (t : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ (D : Finset ℕ) (δ : ℝ), (∀ i ∈ D, 0 < i ∧ i < s) ∧
    0 ≤ δ ∧ δ + 2*s ≤ ε ∧ (∑ j ∈ D, t j) ≤ (N:ℝ) ∧
    (∀ j : ℕ, 0 < j → j < s → 2*j ≠ s → j ∉ D → t j ≤ δ)

theorem pad (sp : 0 < s) (hs : ∀ i, f i^s = 1) {t : ℕ → ℝ}
    (ht : ∀ j, ‖moment f j‖ ≤ t j) (q : Sparse s N t ε) :
    ∃ g : Fin N → ℂ, Controlled s (Fin.append f g) ε := by
  obtain ⟨D,δ,z,dp,de,b,h⟩ := q
  obtain ⟨g,r,y⟩ := correction sp hs z ((sum_le_sum (fun i _ => ht i)).trans b) dp
    (fun j jp js half jn => (ht j).trans (h j jp js half jn))
  refine ⟨g,sp,?_,le_trans (by positivity) de,?_⟩
  · intro i
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i
    · rw [Fin.append_left,hs]
    rw [Fin.append_right,r]
  intro j jp js half
  change ‖moment (Fin.append f g) j‖ ≤ ε
  rw [join]
  exact (y j jp js half).trans de

def Fits (s : ℕ) (a : Fin N → ℂ) (ε p : ℝ) : Prop :=
  (∀ i, ‖a i‖ ≤ 1) ∧ (∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ i, ‖a i^s-ξ‖ ≤ p) ∧
    Sparse s N (fun j => ‖∑ i, a i^j‖ + N*(j*p)) ε

theorem selector (v : Inputs (N+N) k A L J ε) :
    ∃ P : MvPolynomial (Pair k) ℂ,
      eval (twin (1 : Fin k → ℂ)) P = 1 ∧
      P.totalDegree ≤ 132489*(k*L) ∧ mass P ≤ Real.exp (8300*(↑(k*L):ℝ)) ∧
      ∀ {s : ℕ} {a : Fin N → ℂ} {p : ℝ}, A < s → s ≤ L → 0 ≤ p → p ≤ 1/4 →
        Fits s a ε p → (∀ i, 1/2 ≤ ‖a i‖) ∧
        ∀ (j : Fin N) (φ : Fin k ↪ Fin N),
        ‖eval (twin (ratio a j φ)) P‖ ≤ Real.exp (140789*(↑(k*L):ℝ)) * (4*p)^(J+1) := by
  obtain ⟨P,e,d,m,small⟩ := v.pointwise
  refine ⟨P,e,d,m,?_⟩
  rintro s a p free sl lo hi ⟨size,⟨ξ,u,h⟩,t⟩
  have sp := v.ap.trans free
  obtain ⟨w,b,g,root,close,errors⟩ := rounded_list sp u size h
  obtain ⟨z,c⟩ := pad sp root errors t
  constructor
  · intro i
    have l := unit_lower (close i) (Complex.norm_eq_one_of_pow_eq_one (root i) sp.ne') hi
    rwa [norm_div,g,div_one] at l
  intro j φ
  have nz : w ≠ 0 := norm_ne_zero_iff.mp (by rw [g]; norm_num)
  let combined := Fin.append (fun i => a i/w) z
  have hx : ∀ i, ‖combined i - Fin.append b z i‖ ≤ p := by
    intro i
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i
    · simpa only [combined,Fin.append_left] using close x
    simpa only [combined,Fin.append_right,sub_self,norm_zero] using lo
  let ψ : Fin k ↪ Fin (N+N) := φ.trans (Fin.castAddEmb N)
  have r : ratio combined (Fin.castAdd N j) ψ = ratio a j φ := by
    rw [← common_division nz a j φ]
    funext i
    simp only [ratio,combined,ψ,Function.Embedding.trans_apply,Fin.castAddEmb_apply,
      Fin.append_left]
  have y := small c free sl lo hi hx (Fin.castAdd N j) ψ
  rwa [r] at y

end Growth.FourierPad
end
