/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetTopPerturb
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Rounding to roots of unity by averaging one geometric sum on the grid. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Perturb
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Multiscale

open Growth.ScalarGrid.Farey (geom)
variable {s : ℕ} {w : ℂ}

theorem root_sum (sp : 0 < s) (h : IsPrimitiveRoot w s) (z : ℂ) :
    ∑ i ∈ range s, geom s (z*w^i) = (s:ℂ) := by
  unfold geom
  rw [sum_comm,sum_eq_single 0]
  · simp
  · intro j hj nz
    simp_rw [mul_pow,pow_right_comm w _ j,← mul_sum]
    have e := h.pow_ne_one_of_pos_of_lt nz (mem_range.mp hj)
    rw [geom_sum_eq e,pow_right_comm w j s,h.pow_eq_one,one_pow,sub_self,zero_div,mul_zero]
  · intro bad
    exact (bad (mem_range.mpr sp)).elim

theorem round_root (sp : 0 < s) (z : ℂ) : ∃ b : ℂ, b^s = 1 ∧ ‖z-b‖ ≤ ‖z^s-1‖ := by
  let w := Complex.exp (2*Real.pi*Complex.I/s)
  have h : IsPrimitiveRoot w s := Complex.isPrimitiveRoot_exp s sp.ne'
  have e : (∑ _i ∈ range s, (1:ℝ)) ≤ ∑ i ∈ range s, ‖geom s (z*w^i)‖ := by
    apply le_trans _ (norm_sum_le _ _)
    rw [root_sum sp h,Complex.norm_natCast,sum_const,card_range,nsmul_eq_mul,mul_one]
  obtain ⟨i,_,u⟩ := exists_le_of_sum_le ⟨0,mem_range.mpr sp⟩ e
  have wp : (w^i)^s = 1 := by rw [pow_right_comm,h.pow_eq_one,one_pow]
  have a := Complex.norm_eq_one_of_pow_eq_one wp sp.ne'
  have nz : w^i ≠ 0 := norm_ne_zero_iff.mp (by rw [a]; norm_num)
  refine ⟨(w^i)⁻¹,by rw [inv_pow,wp,inv_one],?_⟩
  have t : ‖z-(w^i)⁻¹‖ = ‖z*w^i-1‖ := by
    rw [← mul_one ‖z-(w^i)⁻¹‖,← a,← norm_mul,sub_mul,inv_mul_cancel₀ nz]
  rw [t]
  apply (le_mul_of_one_le_left (norm_nonneg _) u).trans
  rw [← norm_mul,geom,geom_sum_mul,mul_pow,wp,mul_one]

end Growth.ScalarGrid.Perturb

end

/-! Rotating away a common scalar and controlling all powers before a return. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Perturb
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Multiscale

variable {s N : ℕ} {z w ξ : ℂ} {a : Fin N → ℂ} {p : ℝ}

theorem scalar_root (sp : 0 < s) (u : ‖ξ‖ = 1) :
    ∃ w : ℂ, w^s = ξ ∧ ‖w‖ = 1 := by
  have nz : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [u];norm_num)
  have sc : (s:ℂ) ≠ 0 := by exact_mod_cast sp.ne'
  let w := Complex.exp (Complex.log ξ / s)
  have e : w^s = ξ := by
    rw [show w = Complex.exp (Complex.log ξ / s) from rfl,← Complex.exp_nat_mul,
      mul_div_cancel₀ _ sc,Complex.exp_log nz]
  refine ⟨w,e,?_⟩
  have t : ‖w‖^s = (1:ℝ)^s := by rw [← norm_pow,e,u,one_pow]
  exact (pow_left_strictMonoOn₀ sp.ne').injOn (norm_nonneg _) zero_le_one t

theorem power_change (a : ‖z‖ = 1) (b : ‖w‖ ≤ 1) (e : ‖z-w‖ ≤ p)
    (j : ℕ) : ‖z^j-w^j‖ ≤ j*p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ,show z^j*z-w^j*w=z^j*(z-w)+(z^j-w^j)*w by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,a,one_pow,one_mul,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) b).trans ih) e

theorem rounded_list (sp : 0 < s) (u : ‖ξ‖ = 1) (c : ∀ i, ‖a i‖ ≤ 1)
    (h : ∀ i, ‖a i^s-ξ‖ ≤ p) :
    ∃ (w : ℂ) (b : Fin N → ℂ), ‖w‖ = 1 ∧
      (∀ i, b i^s = 1) ∧ (∀ i, ‖a i/w-b i‖ ≤ p) ∧
      (∀ j : ℕ, ‖∑ i, b i^j‖ ≤ ‖∑ i, a i^j‖ + N*(j*p)) := by
  obtain ⟨w,e,g⟩ := scalar_root sp u
  have nz : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [u];norm_num)
  choose b root d using fun i => round_root sp (a i/w)
  have close : ∀ i, ‖a i/w-b i‖ ≤ p := by
    intro i
    apply (d i).trans
    rw [div_pow,e,div_sub_one nz,norm_div,u,div_one]
    exact h i
  refine ⟨w,b,g,root,close,fun j => ?_⟩
  have bound : ‖(∑ i, b i^j) - ∑ i, (a i/w)^j‖ ≤ N*(j*p) := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum (g := fun _ => (j:ℝ)*p) ?_).trans ?_
    · intro i _
      apply power_change (Complex.norm_eq_one_of_pow_eq_one (root i) sp.ne')
      · rw [norm_div,g,div_one]
        exact c i
      rw [norm_sub_rev]
      exact close i
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have y := (norm_sub_norm_le _ _).trans bound
  simp only [div_pow,← sum_div,norm_div,norm_pow,g,one_pow,div_one] at y
  linarith only [y]

end Growth.ScalarGrid.Perturb

end

/-! A simultaneous test for the eigenvalue lists at all admissible approximate scalar returns. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Perturb
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Multiscale

variable {k N A L J : ℕ} {ε : ℝ}

def Fits (s : ℕ) (a : Fin N → ℂ) (ε p : ℝ) : Prop :=
  (∀ i, ‖a i‖ ≤ 1) ∧ (∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ i, ‖a i^s-ξ‖ ≤ p) ∧
    (∀ j : ℕ, 0 < j → j < s → 2*j ≠ s → ‖∑ i, a i^j‖ + N*(j*p) ≤ ε)

theorem common_division {w : ℂ} (nw : w ≠ 0) (a : Fin N → ℂ) (j : Fin N)
    (φ : Fin k ↪ Fin N) : ratio (fun i => a i/w) j φ = ratio a j φ := by
  funext i
  exact div_div_div_cancel_right₀ nw (a (φ i)) (a j)

theorem Inputs.scalar_selector (v : Inputs N k A L J ε) :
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
  have c : Controlled s b ε := ⟨sp,root,v.positive,fun j jp js half =>
    (errors j).trans (t j jp js half)⟩
  constructor
  · intro i
    have l := unit_lower (close i) (c.unit i) hi
    rwa [norm_div,g,div_one] at l
  · intro j φ
    have nz : w ≠ 0 := norm_ne_zero_iff.mp (by rw [g]; norm_num)
    have y := small (a := fun i => a i/w) c free sl lo hi close j φ
    rwa [common_division nz] at y

end Growth.ScalarGrid.Perturb

end
