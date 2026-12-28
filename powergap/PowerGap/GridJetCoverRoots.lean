/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetBridgeScale
public import Mathlib.Algebra.Polynomial.Roots

/-! At most one root of any given order is close to a given target. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {s L : ℕ} {u v w : ℂ}

theorem sum_bound (s : ℕ) :
    (2:ℝ)*(∑ i ∈ range s, (i:ℝ)) ≤ s*s := by
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← sum_range_reflect (fun i => (i:ℝ)) s]
  rw [← sum_add_distrib]
  apply (sum_le_sum (g := fun _ => (s:ℝ)) ?_).trans
  · rw [sum_const,card_range,nsmul_eq_mul]
  intro j hj
  have := mem_range.mp hj
  exact_mod_cast (by omega : j + (s-1-j) ≤ s)

theorem gap_root (sp : 0 < s) (h : u^s = 1) (n : u ≠ 1) :
    2 ≤ (s:ℝ)*‖u-1‖ := by
  have a : (∑ j ∈ range s, (u^j-1)) = -(s:ℂ) := by
    rw [sum_sub_distrib,geom_sum_eq n s,h,sub_self,zero_div,sum_const,
      card_range,nsmul_one,zero_sub]
  have b := norm_sum_le (range s) (fun j => u^j-1)
  rw [a,norm_neg,Complex.norm_natCast] at b
  have unit := Complex.norm_eq_one_of_pow_eq_one h sp.ne'
  have c := b.trans (sum_le_sum (fun j _ => Farey.telescope u unit j))
  rw [← sum_mul] at c
  have d := mul_le_mul_of_nonneg_right (sum_bound s) (norm_nonneg (u-1))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<s)
  linarith only [c,d]

def close (L : ℕ) (w z : ℂ) := (L:ℝ)*‖z-w‖ < 1

theorem two_close (sp : 0 < s) (sl : s ≤ L) (hu : u^s = 1) (hv : v^s = 1)
    (cu : close L w u) (cv : close L w v) : u = v := by
  by_contra n
  have vu := Complex.norm_eq_one_of_pow_eq_one hv sp.ne'
  have nz : v ≠ 0 := norm_ne_zero_iff.mp (by rw [vu]; norm_num)
  have g := gap_root (u := u/v) sp (by rw [div_pow,hu,hv,div_one]) (fun e => n ((div_eq_one_iff_eq nz).mp e))
  rw [div_sub_one nz,norm_div,vu,div_one] at g
  have le : (s:ℝ) ≤ L := by exact_mod_cast sl
  have d := mul_le_mul le (norm_sub_le_norm_sub_add_norm_sub u w v)
    (norm_nonneg _) (Nat.cast_nonneg _)
  rw [norm_sub_rev w v] at d
  unfold close at cu cv
  linarith only [cu,cv,g,d]

end Growth.ScalarGrid.Row

end

/-! Estimates for the coefficient norm of a translated geometric average. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {M : ℕ} {t : ℝ} {u : ℂ} {V : MvPolynomial σ ℂ}

theorem constant_mul (a : ℂ) (P : Poly) : mass (C a * P) = ‖a‖ * mass P := by
  apply le_antisymm
  · exact (mass_mul _ _).trans (by rw [mass_C])
  by_cases e : a = 0
  · simp [e,mass_zero]
  have h := mass_mul (C (a⁻¹)) (C a * P)
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ e,map_one,one_mul,mass_C,norm_inv] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr e)).mp h

theorem box_identity (M : ℕ) (P : Poly) :
    (P-1)*box M P = recip M * (P^M-1) := by
  rw [box,mul_left_comm,mul_geom_sum]

theorem geometric_cost (small : (M:ℝ)*t ≤ 1/2) (h : mass V ≤ 1+t) :
    mass (V^M) ≤ 2 := by
  have a : 1+t ≤ Real.exp t := by rw [add_comm]; exact Real.add_one_le_exp _
  have b : (1:ℝ)/2 ≤ Real.log 2 := by
    simpa only [show (1:ℝ)+1=2 by norm_num] using log_lower (x := (1:ℝ)) zero_le_one le_rfl
  apply (mass_pow _ _).trans
  apply (pow_le_pow_left₀ (mass_nonneg _) (h.trans a) _).trans
  rw [← Real.exp_nat_mul]
  exact (Real.exp_le_exp.mpr (small.trans b)).trans (Real.exp_log (by norm_num)).le

theorem box_shift (z : σ → ℂ) (M : ℕ) (t : ℝ) (P : Poly) :
    zoom z t (box M P) = box M (zoom z t P) := by
  rw [box,box,recip,map_mul,zoom_C,map_sum]
  simp_rw [map_pow]

theorem box_residual (mp : 0 < M) (h : mass (V^M) ≤ 2) :
    (M:ℝ) * mass ((V-1)*box M V) ≤ 3 := by
  rw [box_identity,recip,constant_mul,norm_inv,Complex.norm_natCast,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]
  exact (mass_sub _ _).trans (by rw [mass_one]; linarith)

theorem separate (V : Poly) (u : ℂ) (P : Poly) :
    ‖u-1‖ * mass P ≤ mass ((V-1)*P) + mass (V-C u)*mass P := by
  rw [← constant_mul, map_sub,map_one,show C u-1 = V-1-(V-C u) by ring,sub_mul]
  exact (mass_sub _ _).trans (add_le_add_right (mass_mul _ _) _)

end Growth.ScalarGrid.Row

end

/-! At a distant coordinate the translated box has norm at most one half. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {L M : ℕ} {t : ℝ} {w z : σ → ℂ} {i : σ}

theorem zoom_ratio (z : σ → ℂ) (p : 0 ≤ t) (hw : ‖w i‖ = 1) (hz : ‖z i‖ = 1) :
    mass (zoom z t (variableRatio w i)) ≤ 1+t := by
  rw [variableRatio,map_mul,zoom_C,zoom_X]
  apply (mass_mul _ _).trans
  rw [mass_C,norm_inv,hw,inv_one,mul_one]
  apply (mass_add _ _).trans
  rw [mass_C,hz]
  apply add_le_add le_rfl
  apply (mass_mul _ _).trans
  rw [mass_C,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,mass_X,mul_one]

theorem scalar_bound {a b c : ℝ} (tL : M = 16*L) (bn : 0 ≤ b)
    (far : 1 ≤ L*a) (short : (M:ℝ)*t ≤ 1/2)
    (res : (M:ℝ)*c ≤ 3) (diff : a*b ≤ c+t*b) : b ≤ 1/2 := by
  have ma : 16 ≤ (M:ℝ)*a := by rw [tL,Nat.cast_mul]; norm_num; linarith
  have h := mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg M)
  linarith only [h,res,mul_le_mul_of_nonneg_right ma bn,mul_le_mul_of_nonneg_right short bn]

theorem box_away (hw : ‖w i‖ = 1) (hz : ‖z i‖ = 1) (lp : 0 < L)
    (p : 0 ≤ t) (short : (↑(16*L):ℝ)*t ≤ 1/2) (far : ¬close L (w i) (z i)) :
    mass (zoom z t (box (16*L) (variableRatio w i))) ≤ 1/2 := by
  let V := zoom z t (variableRatio w i)
  have h : mass (V-C (z i/w i)) ≤ t := by
    simpa only [change_apply,ratio_eval] using change_ratio z p hw
  have small := geometric_cost short (zoom_ratio z p hw hz)
  have nz : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have fa : 1 ≤ (L:ℝ)*‖z i/w i-1‖ := by
    rw [div_sub_one nz,norm_div,hw,div_one]
    exact le_of_not_gt far
  rw [box_shift]
  exact scalar_bound rfl (mass_nonneg _) fa short (box_residual (by positivity) small)
    ((separate V (z i/w i) _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right h (mass_nonneg _)) _))

theorem box_all (hw : ∀ i, ‖w i‖ = 1) (hz : ∀ i, ‖z i‖ = 1)
    (mp : 0 < M) (p : 0 ≤ t) (i : σ) :
    mass (zoom z t (box M (variableRatio w i))) ≤ Real.exp (M*t) := by
  apply (zoom_exp p hz _).trans
  apply (mul_le_of_le_one_left (Real.exp_pos _).le (box_mass mp (ratio_mass (hw i)))).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast box_degree M (ratio_degree w i)) p

end Growth.ScalarGrid.Row

end

/-! An upper bound for a weighted sum over a full root grid in one coordinate. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def roots (s : ℕ) := Polynomial.nthRootsFinset s (1:ℂ)

theorem num_roots (s : ℕ) : Fintype.card ↥(roots s) ≤ s := by
  classical
  rw [Fintype.card_coe,roots,Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

variable {s L : ℕ} {a : ℂ} {B g : ℝ}

theorem root (sp : 0 < s) (x : roots s) : x.val ^ s = 1 :=
  (Polynomial.mem_nthRootsFinset sp _).mp x.property

theorem modulus (sp : 0 < s) (x : roots s) : ‖x.val‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (root sp x) sp.ne'

theorem root_sum (sp : 0 < s) (sl : s ≤ L) (bp : 0 ≤ B) (gp : 0 ≤ g)
    (f : ↥(roots s) → ℝ) (all : ∀ x, f x ≤ B)
    (far : ∀ x, ¬close L a x.val → f x ≤ g) :
    ∑ x, f x ≤ B + L*g := by
  classical
  let N := univ.filter fun x : roots s => close L a x.val
  have n : N.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact Subtype.ext (two_close sp sl (root sp x) (root sp y) (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have h : (∑ x : roots s, if x ∈ N then B else 0) ≤ B := by
    rw [← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left bp (by exact_mod_cast n)
  have d : (∑ _ : roots s, g) ≤ L*g := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (num_roots s).trans sl) gp
  apply le_trans _ (add_le_add h d)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  · exact (all x).trans (le_add_of_nonneg_right gp)
  · rename_i hx
    rw [zero_add]
    exact far x fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)

end Growth.ScalarGrid.Row

end

/-! A product bound with only logarithmically many copies of each geometric sum. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Row
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def atom (w : σ → ℂ) (i : σ) (L p s : ℕ) (t : ℝ) (x : roots s) : ℝ :=
  mass (zoom (fun _ => x.val) t (box (16*L) (variableRatio w i))) ^ p

def perCoordinate (L p : ℕ) (t : ℝ) : ℝ :=
  (p:ℝ)*(↑(16*L)*t)+L*(1/2:ℝ)^p

variable {L p s : ℕ} {t : ℝ} {w z : σ → ℂ}

theorem atom_nonneg (w : σ → ℂ) (i : σ) (L p s : ℕ) (t : ℝ) (x : roots s) :
    0 ≤ atom w i L p s t x := pow_nonneg (mass_nonneg _) _

theorem atom_bound (u : ∀ i, ‖w i‖ = 1) (i : σ) (p : ℕ)
    (sp : 0 < s) (sl : s ≤ L) (tp : 0 ≤ t) (small : (↑(16*L):ℝ)*t ≤ 1/2) :
    ∑ x, atom w i L p s t x ≤ Real.exp (perCoordinate L p t) := by
  let X := (p:ℝ)*(↑(16*L)*t)
  let Y := (L:ℝ)*(1/2:ℝ)^p
  have lp := sp.trans_le sl
  have hi : ∀ x, atom w i L p s t x ≤ Real.exp X := by
    intro x
    unfold X atom
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (mass_nonneg _)
      (box_all u (z := fun _ => x.val) (fun _ => modulus sp x) (by positivity) tp i) _
  have far : ∀ x, ¬close L (w i) x.val → atom w i L p s t x ≤ (1/2:ℝ)^p := by
    intro x away
    exact pow_le_pow_left₀ (mass_nonneg _) (box_away (z := fun _ => x.val)
      (u i) (modulus sp x) lp tp small away) _
  apply (root_sum sp sl (Real.exp_pos X).le (by positivity) _ hi far).trans
  change Real.exp X + Y ≤ Real.exp (X + Y)
  have yn : 0 ≤ Y := by unfold Y; positivity
  have xn : 0 ≤ X := by unfold X; positivity
  rw [Real.exp_add]
  have l := mul_le_mul_of_nonneg_left (Real.add_one_le_exp Y) (Real.exp_pos X).le
  have h := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr xn) yn
  linarith only [l,h]

theorem atom_price {k : ℕ} (pwr : k*L ≤ 2^p)
    (thin : (k:ℝ)*(p*(↑(16*L)*t)) ≤ 1) : k*perCoordinate L p t ≤ 2 := by
  have b : (k:ℝ)*L ≤ 2^p := by exact_mod_cast pwr
  have c : (k:ℝ)*L*(1/2:ℝ)^p ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr b
  unfold perCoordinate
  linarith only [c,thin]

end Growth.ScalarGrid.Row

end
