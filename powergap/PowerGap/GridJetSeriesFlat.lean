/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeriesWeighted

/-! Dimension-free estimates for the finite matrix polynomial. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N d e J : ℕ}

open Growth.ScalarGrid.Perturb (Inputs Fits)
open Growth.ScalarGrid.Traces (weighted_selector)

variable {k A L : ℕ} {ε : ℝ}

def flatBound (k L : ℕ) :=
  (Real.exp (8300*(↑(k*L):ℝ)) * 2^(2*(k+1))) * 2^(264978*(k*L))

def flatSmall (k L J : ℕ) (p δ : ℝ) :=
  Real.exp (140789*(↑(k*L):ℝ)) * (4*p)^(J+1) + flatBound k L * (2*δ)^(J+1)

theorem flat_polynomial (v : Inputs N k A L J ε) (h : k+1 ≤ N) :
    ∃ P : MvPolynomial (Cells N) ℂ, P.totalDegree ≤ 264978*(k*L)+2*J ∧
      eval (inputs 1 1) P = 1 ∧
      (∀ V W : Mat N, ‖V‖ ≤ 1 → ‖W‖ ≤ 1 → ‖1-V*W‖ ≤ 1 →
        ‖eval (inputs V W) P‖ ≤ 2^J * flatBound k L) ∧
      ∀ (V W Y : Mat N) (s : ℕ) (z : Fin N → ℂ) (p δ : ℝ),
        ‖V‖ ≤ 1 → ‖W‖ ≤ 1 → Y*V = 1 → Spectrum V Y z →
        A < s → s ≤ L → 0 ≤ p → p ≤ 1/4 → Fits s z ε p →
        0 < δ → δ ≤ 1/2 → ‖1-V*W‖ ≤ δ →
        ‖eval (inputs V W) P‖ ≤ flatSmall k L J p δ := by
  have np : 0 < N := by omega
  let : NeZero N := ⟨np.ne'⟩
  have u : (1:ℝ) ≤ N := by exact_mod_cast np
  obtain ⟨f,one,_,d,c,sm⟩ := weighted_selector v h
  obtain ⟨P,de,ev⟩ := approximation_polynomial N J f
  have price : weighted N f ≤ flatBound k L := by
    apply (weighted_mono u f d).trans
    exact mul_le_mul_of_nonneg_right c (by positivity)
  refine ⟨P,de.trans (Nat.add_le_add_right d _),?_,?_,?_⟩
  · rw [ev,identity np,one]
  · intro V W a b w
    rw [ev]
    exact (weighted_general J f u a b w tr_le).trans (mul_le_mul_of_nonneg_left price (by positivity))
  intro V W Y s z p δ a b iy eq free sl lo hi fit dp du q
  have e := weighted_near J f u a b iy dp du q tr_le
  rw [eq.eval,norm_sub_rev] at e
  rw [ev,flatSmall]
  apply le_trans (b := ‖f.eval z‖ + ‖approximate J (tr N) V W f - f.eval z‖)
  · exact (sub_le_iff_le_add'.mp (norm_sub_norm_le _ _))
  exact add_le_add (sm free sl lo hi fit).2 (e.trans
    (mul_le_mul_of_nonneg_right price (by positivity)))

end Growth.ScalarGrid.Compression

end

/-! Uniform estimates for the average at the adjoint. -/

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

def flatPrice (k L : ℕ) :=
  Real.exp (140789*(↑(k*L):ℝ)) + flatBound k L

theorem flat_adjoint (v : Inputs N k A L J ε) (h : k+1 ≤ N) :
    ∃ P : MvPolynomial (Cells N) ℂ, P.totalDegree ≤ 264978*(k*L)+2*J ∧
      eval (inputs 1 1) P = 1 ∧
      (∀ V : Mat N, ‖V‖ ≤ 1 → ‖eval (inputs V (star V)) P‖ ≤ 2^J * flatBound k L) ∧
      ∀ (V : Mat N) (s : ℕ) (p : ℝ), ‖V‖ ≤ 1 → A < s → s ≤ L →
        0 ≤ p → p ≤ 1/4 → ScalarTests V s ε p →
        ‖eval (inputs V (star V)) P‖ ≤ flatPrice k L * (4*p)^(J+1) := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨P,d,i,g,r⟩ := flat_polynomial v h
  refine ⟨P,d,i,fun V c => g V (star V) c ((norm_star V).trans_le c) (residual_bound V c),?_⟩
  intro V s p c lo hi pn pu hs
  obtain ⟨ξ,a,b⟩ := hs.1
  have w := adjoint_defect c (show 0 < s by omega) a b (by linarith only [pu])
  have u : 2*p ≤ 1/2 := by linarith only [pu]
  obtain ⟨Y,e⟩ := inverse_of_close (w.trans_lt (by linarith only [u]))
  obtain ⟨z,m,q⟩ := spectral_tests c e hs
  have t := fun δ : ℝ => r V (star V) Y s z p δ c ((norm_star V).trans_le c)
    e m lo hi pn pu q
  unfold flatPrice
  rw [add_mul]
  by_cases pp : 0 < p
  · have f := t (2*p) (by positivity) u w
    rwa [flatSmall,show 2*(2*p) = 4*p by ring] at f
  have eq := le_antisymm (le_of_not_gt pp) pn
  rw [show (4*p)^(J+1) = 0 by simp [eq],mul_zero,mul_zero,add_zero]
  apply close_endpoint (K := flatBound k L) (j := J) (by unfold flatBound; positivity)
  intro δ dp db
  have f := t δ dp db (w.trans (by rw [eq,mul_zero]; exact dp.le))
  simpa [flatSmall,eq] using f

end Growth.ScalarGrid.Compression

end

/-! Bounds independent of the ambient matrix dimension. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Compression

open Growth.ScalarGrid.Truncation
open Growth.ScalarGrid.Traces (Slot Expression charge)
open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {N n : ℕ}

open Growth.ScalarGrid.Perturb (Inputs)
open Growth.ScalarGrid.Multiscale (base_exp)

variable {k A L J : ℕ} {ε : ℝ}

theorem flat_cost (kp : 4 ≤ k) (lp : 0 < L) :
    flatBound k L ≤ Real.exp (273281*(↑(k*L):ℝ)) := by
  have kl : k ≤ k*L := Nat.le_mul_of_pos_right k lp
  have w : (↑(2*(k+1):ℕ):ℝ) ≤ 3*(↑(k*L):ℝ) := by
    exact_mod_cast (show 2*(k+1) ≤ 3*(k*L) by omega)
  have a (i : ℕ) : (2:ℝ)^i ≤ Real.exp (i*1) :=
    base_exp (by norm_num) (by norm_num) _
  have b := mul_le_mul_of_nonneg_left (a (2*(k+1))) (Real.exp_pos (8300*(↑(k*L):ℝ))).le
  unfold flatBound
  apply (mul_le_mul b (a (264978*(k*L))) (by positivity) (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Nat.cast_mul (264978 : ℕ)]
  norm_num at w ⊢
  linarith only [w]

def ceilingCost (k L : ℕ) : ℝ := Real.exp (273282*(↑(k*L):ℝ))

theorem ceiling_cost (v : Inputs N k A L J ε) :
    264978*(k*L)+2*J ≤ 264980*(k*L) ∧
    2^J * flatBound k L ≤ ceilingCost k L ∧ flatPrice k L ≤ ceilingCost k L := by
  have kl : k ≤ k*L := Nat.le_mul_of_pos_right k v.lp
  have j := v.sufficient.jet_le v.ap v.big
  have a : (J:ℝ) ≤ ↑(k*L) := by exact_mod_cast (show J ≤ k*L by omega)
  have b : (1:ℝ) ≤ ↑(k*L) := by exact_mod_cast (show 1 ≤ k*L by have := v.big; omega)
  have s := flat_cost v.kp v.lp
  have q : 0 ≤ flatBound k L := by unfold flatBound; positivity
  unfold ceilingCost
  refine ⟨by omega,?_,?_⟩
  · have w := base_exp (x := 2) (y := 1) (by norm_num) (by norm_num) J
    apply (mul_le_mul w s q (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [a]
  unfold flatPrice
  have h : Real.exp (140789*(↑(k*L):ℝ)) ≤ Real.exp (273281*(↑(k*L):ℝ)) := by
    rw [Real.exp_le_exp]; linarith only [b]
  apply (add_le_add h s).trans
  rw [← two_mul]
  have e : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [b]

end Growth.ScalarGrid.Compression

end

/-! One polynomial for every approximate scalar return with dimension-free bounds. -/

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

theorem uniform_polynomial (v : Inputs N k A L J ε) (h : k+1 ≤ N) :
    ∃ P : MvPolynomial (Cells N) ℂ, P.totalDegree ≤ 264980*(k*L) ∧
      eval (inputs 1 1) P = 1 ∧
      (∀ V : Mat N, ‖V‖ ≤ 1 → ‖eval (inputs V (star V)) P‖ ≤ ceilingCost k L) ∧
      ∀ (V : Mat N) (s : ℕ) (p : ℝ), ‖V‖ ≤ 1 → A < s → s ≤ L →
        0 ≤ p → p ≤ 1/4 → ScalarTests V s ε p →
        ‖eval (inputs V (star V)) P‖ ≤ ceilingCost k L * (4*p)^(J+1) := by
  obtain ⟨P,d,i,g,t⟩ := flat_adjoint v h
  obtain ⟨a,b,r⟩ := ceiling_cost v
  refine ⟨P,d.trans a,i,fun V c => (g V c).trans b,?_⟩
  intro V s p c lo hi pn pu hs
  exact (t V s p c lo hi pn pu hs).trans
    (mul_le_mul_of_nonneg_right r (by positivity))

end Growth.ScalarGrid.Compression

end
