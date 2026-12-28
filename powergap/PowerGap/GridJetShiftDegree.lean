/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverTop
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! Vanishing below a given total degree and its behaviour under multiplication. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def wt (d : σ →₀ ℕ) : ℕ := d.sum fun _ n => n

theorem wt_add (a b : σ →₀ ℕ) : wt (a+b) = wt a + wt b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem wt_zero : wt (0 : σ →₀ ℕ) = 0 := by simp [wt]

theorem wt_eq_zero {d : σ →₀ ℕ} (h : wt d = 0) : d = 0 := by
  ext i
  by_cases hi : i ∈ d.support
  · have le : d i ≤ wt d :=
      single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.eq_zero_of_le_zero (le.trans h.le)
  · exact Finsupp.notMem_support_iff.mp hi

def Vanish (n : ℕ) (P : Poly) : Prop := ∀ d : σ →₀ ℕ, wt d < n → P.coeff d = 0

variable {a b n : ℕ} {P Q : MvPolynomial σ ℂ}

theorem order_zero (P : Poly) : Vanish 0 P := fun _ h => (Nat.not_lt_zero _ h).elim

theorem Vanish.add (h : Vanish n P) (k : Vanish n Q) : Vanish n (P+Q) := by
  intro d hd
  change P.coeff d + Q.coeff d = 0
  rw [h d hd,k d hd,add_zero]

theorem Vanish.mul (h : Vanish a P) (k : Vanish b Q) : Vanish (a+b) (P*Q) := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_mul]
  apply sum_eq_zero
  intro e he
  have x : wt e.1 + wt e.2 = wt d := by rw [← wt_add,Finset.mem_antidiagonal.mp he]
  rcases lt_or_ge (wt e.1) a with lo|hi
  · rw [h e.1 lo,zero_mul]
  · rw [k e.2 (by omega),mul_zero]

theorem Vanish.left (h : Vanish a P) (Q : Poly) : Vanish a (Q*P) := by
  simpa only [zero_add] using (order_zero Q).mul h

theorem Vanish.right (h : Vanish a P) (Q : Poly) : Vanish a (P*Q) :=
  h.mul (order_zero Q)

theorem zero_const (h : constantCoeff P = 0) : Vanish 1 P := by
  intro d hd
  rw [wt_eq_zero (by omega : wt d = 0),← constantCoeff_eq,h]

end Growth.ScalarGrid.TaylorJet

end

/-! Powers of the vanishing ideal kill the corresponding scaled Taylor coefficients. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

theorem constant_zoom (z : σ → ℂ) (t : ℝ) (P : Poly) :
    constantCoeff (zoom z t P) = eval z P := by
  have e : constantCoeff.comp (zoom z t) = eval z := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,zoom_C,constantCoeff_C,eval_C]
    · intro i
      rw [RingHom.comp_apply,zoom_X,map_add,map_mul,constantCoeff_X,mul_zero,
        add_zero,constantCoeff_C,eval_X]
  exact DFunLike.congr_fun e P

def high (z : σ → ℂ) (t : ℝ) (n : ℕ) : Ideal Poly where
  carrier := {P | Vanish n (zoom z t P)}
  zero_mem' := by
    change Vanish n (zoom z t 0)
    rw [map_zero]
    exact fun _ _ => rfl
  add_mem' := by
    intro P Q h k
    change Vanish n (zoom z t (P+Q))
    rw [map_add]
    exact Vanish.add h k
  smul_mem' := by
    intro P Q h
    change Vanish n (zoom z t (P*Q))
    rw [map_mul]
    exact Vanish.left h _

theorem vanish_at (z : σ → ℂ) (t : ℝ) (n : ℕ) : (atPoint z)^n ≤ high z t n := by
  induction n with
  | zero =>
    intro P _
    exact order_zero _
  | succ n ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro P hp Q hq
    have a : Vanish n (zoom z t P) := ih hp
    have b : Vanish 1 (zoom z t Q) := zero_const (by rw [constant_zoom]; exact mem_at.mp hq)
    change Vanish (n+1) (zoom z t (P*Q))
    rw [map_mul]
    exact a.mul b

theorem ideal_vanish {P : Poly} {z : σ → ℂ} {n : ℕ} (h : P ∈ (atPoint z)^n)
    (t : ℝ) : Vanish n (zoom z t P) := vanish_at z t n h

end Growth.ScalarGrid.TaylorJet

end

/-! Total-degree truncation as a contractive linear map. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def keep (J : ℕ) (P : Poly) : Poly :=
  ∑ d ∈ P.support with wt d ≤ J, monomial d (P.coeff d)

theorem keep_coeff (J : ℕ) (P : Poly) (d : σ →₀ ℕ) :
    (keep J P).coeff d = if wt d ≤ J then P.coeff d else 0 := by
  classical
  rw [keep,MvPolynomial.coeff_sum]
  simp_rw [coeff_monomial]
  simp only [Finset.sum_ite_eq',mem_filter,mem_support_iff]
  by_cases z : P.coeff d = 0 <;> simp [z]

theorem keep_degree (J : ℕ) (P : Poly) : (keep J P).totalDegree ≤ J := by
  apply Finset.sup_le
  intro d hd
  change wt d ≤ J
  by_contra h
  have e := mem_support_iff.mp hd
  rw [keep_coeff] at e
  exact e (by simp [h])

theorem keep_mass (J : ℕ) (P : Poly) : mass (keep J P) ≤ mass P := by
  unfold keep
  apply (mass_sum _ _).trans
  simp_rw [mass_monomial]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)

def cut (J : ℕ) : Poly →ₗ[ℂ] Poly where
  toFun := keep J
  map_add' := by
    intro P Q
    apply MvPolynomial.ext
    intro d
    change (keep J (P+Q)).coeff d = (keep J P).coeff d + (keep J Q).coeff d
    rw [keep_coeff,keep_coeff,keep_coeff]
    split
    · rfl
    · exact (zero_add _).symm
  map_smul' := by
    intro a P
    apply MvPolynomial.ext
    intro d
    change (keep J (a • P)).coeff d = (a • keep J P).coeff d
    rw [keep_coeff,MvPolynomial.coeff_smul,MvPolynomial.coeff_smul,keep_coeff]
    split
    · rfl
    · exact (smul_zero _).symm

theorem cut_coe (J : ℕ) (P : Poly) : cut J P = keep J P := rfl

variable {J : ℕ} {P Q : MvPolynomial σ ℂ}

theorem cut_fix (h : P.totalDegree ≤ J) : cut J P = P := by
  apply MvPolynomial.ext
  intro d
  rw [cut_coe,keep_coeff]
  split
  · rfl
  · rename_i no
    exact (coeff_eq_zero_of_totalDegree_lt (h.trans_lt (lt_of_not_ge no))).symm

theorem cut_vanish (h : Vanish (J+1) P) : cut J P = 0 := by
  apply MvPolynomial.ext
  intro d
  rw [cut_coe,keep_coeff]
  split
  · rename_i hle
    exact h d (Nat.lt_succ_of_le hle)
  · rfl

theorem cut_eq (h : Vanish (J+1) (P-Q)) : cut J P = cut J Q :=
  sub_eq_zero.mp (by rw [← map_sub]; exact cut_vanish h)

theorem difference (J : ℕ) (P : Poly) : Vanish (J+1) (P-cut J P) := by
  intro d hd
  change P.coeff d - (cut J P).coeff d = 0
  rw [cut_coe,keep_coeff,ite_eq_left (Nat.le_of_lt_succ hd),sub_self]

end Growth.ScalarGrid.TaylorJet

end

/-! Pointwise jets take values in the finite-dimensional space of bounded-degree polynomials. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

abbrev Block (σ : Type) (J : ℕ) := ↥(restrictTotalDegree σ ℂ J)

def substLin (v : σ → Poly) : Poly →ₗ[ℂ] Poly where
  toFun := eval₂Hom C v
  map_add' := map_add _
  map_smul' := by
    intro a P
    change eval₂Hom C v (a • P) = a • eval₂Hom C v P
    rw [smul_eq_C_mul,smul_eq_C_mul,map_mul,eval₂Hom_C]

def shorten (J : ℕ) : Poly →ₗ[ℂ] Block σ J :=
  (cut J).codRestrict _ (fun p => (mem_restrictTotalDegree _ _ _).mpr (keep_degree J p))

def jet (J : ℕ) (z : σ → ℂ) (t : ℝ) : Poly →ₗ[ℂ] Block σ J :=
  (shorten J).comp (substLin (fun i => C (z i) + C (t:ℂ)*X i))

theorem degree {J : ℕ} (q : Block σ J) : q.val.totalDegree ≤ J :=
  (mem_restrictTotalDegree _ _ _).mp q.property

theorem jet_val (J : ℕ) (z : σ → ℂ) (t : ℝ) (P : Poly) :
    (jet J z t P).val = cut J (zoom z t P) := rfl

theorem jet_mass (J : ℕ) (z : σ → ℂ) (t : ℝ) (P : Poly) :
    mass (jet J z t P).val ≤ mass (zoom z t P) := keep_mass _ _

theorem mass_eq_zero {P : Poly} (h : mass P = 0) : P = 0 := by
  apply MvPolynomial.ext
  intro m
  change P.coeff m = 0
  by_contra bad
  have hi : m ∈ P.support := mem_support_iff.mpr bad
  have n : ‖P.coeff m‖ ≤ mass P := single_le_sum (f := fun j => ‖P.coeff j‖)
    (fun _ _ => norm_nonneg _) hi
  exact (norm_pos_iff.mpr bad).not_ge (n.trans h.le)

variable {J : ℕ} {P Q : MvPolynomial σ ℂ} {z : σ → ℂ}

theorem ideal_jet (h : P-Q ∈ (atPoint z)^(J+1)) (t : ℝ) : jet J z t P = jet J z t Q := by
  have a := ideal_vanish h t
  rw [map_sub] at a
  exact Subtype.ext (cut_eq a)

theorem ideal_mul_jet (h : P-Q ∈ (atPoint z)^(J+1)) (t : ℝ) (Y : Poly) :
    jet J z t (P*Y) = jet J z t (Q*Y) :=
  ideal_jet (by rw [← sub_mul]; exact Ideal.mul_mem_right _ _ h) t

theorem multiply_cut (J : ℕ) (P Q : Poly) : cut J (P*cut J Q) = cut J (P*Q) := by
  symm
  apply cut_eq
  rw [← mul_sub]
  exact (difference J Q).left P

theorem multiply_cut' (J : ℕ) (P Q : Poly) : cut J (cut J P*Q) = cut J (P*Q) := by
  rw [mul_comm,multiply_cut,mul_comm]

end Growth.ScalarGrid.TaylorJet

end

/-! The scaled inverse translation preserves degree and has controlled cost. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def translate (w : σ → ℂ) (t : ℝ) (i : σ) : Poly :=
  C (t:ℂ)⁻¹ * (X i-C (w i))

def back (w : σ → ℂ) (t : ℝ) : Poly →+* Poly := eval₂Hom C (translate w t)

theorem back_lin (w : σ → ℂ) (t : ℝ) (P : Poly) :
    substLin (translate w t) P = back w t P := rfl

variable {t : ℝ} {w : σ → ℂ}

theorem back_inverse (p : 0 < t) (w : σ → ℂ) (P : Poly) : zoom w t (back w t P) = P := by
  have h : (zoom w t).comp (back w t) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,back,eval₂Hom_C,zoom_C,RingHom.id_apply]
    · intro i
      have nz : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
      rw [RingHom.comp_apply,back,eval₂Hom_X',translate,map_mul,zoom_C,map_sub,zoom_X,
        zoom_C,add_sub_cancel_left,← mul_assoc,← map_mul,inv_mul_cancel₀ nz,map_one,
        one_mul,RingHom.id_apply]
  exact DFunLike.congr_fun h P

theorem translate_degree (w : σ → ℂ) (t : ℝ) (i : σ) :
    (translate w t i).totalDegree ≤ 1 := by
  unfold translate
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (degree_sub _ _).trans (by simp)

theorem back_degree (w : σ → ℂ) (t : ℝ) (P : Poly) : (back w t P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [back,map_sum]
  apply degree_sum
  intro d hd
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  change (∏ i ∈ d.support, translate w t i ^ d i).totalDegree ≤ P.totalDegree
  apply (degree_prod _ _).trans
  apply le_trans _ (le_totalDegree hd)
  exact sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (translate_degree _ _ _)).trans (by rw [mul_one]))

theorem translate_mass (u : ∀ i, ‖w i‖ = 1) (p : 0 < t) (i : σ) :
    mass (translate w t i) ≤ 2/t := by
  rw [translate,Row.constant_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mass_sub _ _).trans
  rw [mass_X,mass_C,u]
  norm_num

theorem back_mass (u : ∀ i, ‖w i‖ = 1) (p : 0 < t) (q : t ≤ 1)
    {P : Poly} {J : ℕ} (d : P.totalDegree ≤ J) :
    mass (back w t P) ≤ mass P * (2/t)^J := by
  have l : 1 ≤ 2/t := by rw [le_div_iff₀ p]; linarith
  exact (eval_mass l (translate_mass u p) P).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l d) (mass_nonneg _))

end Growth.ScalarGrid.TaylorJet

end
