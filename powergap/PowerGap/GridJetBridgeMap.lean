/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetBridgeNorm

/-! Ordinary coefficient norms after a dilation and translation of all the variables. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def zoom (z : σ → ℂ) (t : ℝ) : Poly →+* Poly :=
  eval₂Hom C (fun i => C (z i) + C (t:ℂ)*X i)

def changeAt (z : σ → ℂ) (t : ℝ) : Poly →+ Poly :=
  (zoom z t).toAddMonoidHom - (C.comp (eval z)).toAddMonoidHom

theorem zoom_C (z : σ → ℂ) (t : ℝ) (a : ℂ) : zoom z t (C a) = C a :=
  eval₂Hom_C C _ _

theorem zoom_X (z : σ → ℂ) (t : ℝ) (i : σ) :
    zoom z t (X i) = C (z i) + C (t:ℂ)*X i := eval₂Hom_X' C _ _

theorem change_apply (z : σ → ℂ) (t : ℝ) (P : Poly) :
    changeAt z t P = zoom z t P - C (eval z P) := rfl

theorem change_C (z : σ → ℂ) (t : ℝ) (a : ℂ) : changeAt z t (C a) = 0 := by
  rw [change_apply, zoom_C, eval_C,sub_self]

theorem change_left (z : σ → ℂ) (t : ℝ) (a : ℂ) (P : Poly) :
    changeAt z t (C a * P) = C a * changeAt z t P := by
  rw [change_apply,map_mul,zoom_C,map_mul,eval_C,map_mul,change_apply,mul_sub]

theorem change_right (z : σ → ℂ) (t : ℝ) (a : ℂ) (P : Poly) :
    changeAt z t (P * C a) = changeAt z t P * C a := by
  rw [mul_comm,change_left,mul_comm]

theorem change_X (z : σ → ℂ) (t : ℝ) (i : σ) : changeAt z t (X i) = C (t:ℂ)*X i := by
  rw [change_apply,zoom_X,eval_X,add_sub_cancel_left]

theorem change_ratio (z : σ → ℂ) {t : ℝ} (p : 0 ≤ t) {w : σ → ℂ} {i : σ}
    (unit : ‖w i‖ = 1) : mass (changeAt z t (variableRatio w i)) ≤ t := by
  rw [variableRatio,change_right,change_X]
  apply (mass_mul _ _).trans
  rw [mass_C,norm_inv,unit,inv_one,mul_one]
  apply (mass_mul _ _).trans
  rw [mass_C,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,mass_X,mul_one]

def substitute (P : Poly) : Polynomial ℝ →+* Poly :=
  Polynomial.eval₂RingHom (C.comp Complex.ofRealHom) P

theorem sub_C (P : Poly) (a : ℝ) : substitute P (Polynomial.C a) = C (a:ℂ) :=
  Polynomial.eval₂_C (C.comp Complex.ofRealHom) P

theorem sub_X (P : Poly) : substitute P Polynomial.X = P :=
  Polynomial.eval₂_X (C.comp Complex.ofRealHom) P

theorem test (F : Polynomial ℝ →+* Poly) (h : ∀ x : ℝ, F (Polynomial.C x) = C (x:ℂ)) :
    Bounded (fun P => mass (F P)) where
  nonneg := fun _ => mass_nonneg _
  add := fun a b => by rw [map_add]; exact mass_add _ _
  mul := fun a b => by rw [map_mul]; exact mass_mul _ _
  const := fun x => by rw [h,mass_C,Complex.norm_real,Real.norm_eq_abs]

theorem zoom_test (z : σ → ℂ) (t : ℝ) (P : Poly) :
    Bounded (fun Q => mass (zoom z t (substitute P Q))) := by
  exact test ((zoom z t).comp (substitute P)) fun x => by
    rw [RingHom.comp_apply,sub_C,zoom_C]

end Growth.ScalarGrid.Bump

end

/-! Chebyshev estimates after substituting an affine form in paired coordinates. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

theorem sub_sum (P : Poly) (Q : Polynomial ℝ) :
    substitute P Q = ∑ j ∈ Q.support, C (Q.coeff j : ℂ) * P^j := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  simp_rw [map_mul,map_pow,sub_C,sub_X]

theorem sub_eval {P : Poly} {z : σ → ℂ} {x : ℝ} (p : eval z P = x) (Q : Polynomial ℝ) :
    eval z (substitute P Q) = Complex.ofReal (Q.eval x) := by
  rw [sub_sum,map_sum]
  conv_rhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp_rw [map_mul,map_pow,eval_C,p,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

theorem sub_degree {P : Poly} (p : P.totalDegree ≤ 1) (Q : Polynomial ℝ) :
    (substitute P Q).totalDegree ≤ Q.natDegree := by
  rw [sub_sum]
  apply degree_sum
  intro j hj
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_pow _ _).trans
  apply (Nat.mul_le_mul_left j p).trans
  rw [mul_one]
  exact Polynomial.le_natDegree_of_mem_supp j hj

variable {y x d t : ℝ} {P : MvPolynomial σ ℂ} {z : σ → ℂ} {N : ℕ}

theorem global_estimate (small : mass P ≤ 3) (p : 0 ≤ y) (N : ℕ) :
    mass (substitute P (kernel N y)) ≤ 7^N := by
  refine (test (substitute P) (sub_C P)).global ?_ p N
  rwa [sub_X]

theorem change_sub (p : eval z P = x) (t : ℝ) :
    zoom z t (substitute P (Polynomial.X-Polynomial.C x)) = changeAt z t P := by
  rw [map_sub,sub_X,sub_C,map_sub,zoom_C,change_apply,p]

theorem sub_center (p : 0 ≤ y) (h : eval z P = ((1+y:ℝ):ℂ))
    (small : (N:ℝ)^2 * mass (changeAt z t P) ≤ 1/2) :
    mass (zoom z t (substitute P (kernel N y))) ≤ 2 := by
  refine (zoom_test z t P).at_center p ?_
  rwa [change_sub h]

theorem sub_away (p : 0 ≤ y) (q : y ≤ 1) (lo : y ≤ d) (hi : d ≤ 1)
    (h : eval z P = ((1+y-d:ℝ):ℂ)) (small : (N:ℝ)^2 * mass (changeAt z t P) ≤ 1/2) :
    mass (zoom z t (substitute P (kernel N y))) ≤ 4 * Real.exp (-(N*Real.sqrt y/2)) := by
  refine (zoom_test z t P).far p q lo hi ?_
  rwa [change_sub h]

end Growth.ScalarGrid.Bump

end

/-! The squared chordal distance as an affine form on paired coordinates. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

structure Paired (m : σ → σ) (w : σ → ℂ) (S : Finset σ) : Prop where
  unit : ∀ i ∈ S, ‖w i‖ = 1
  inverse : ∀ i ∈ S, w (m i) = (w i)⁻¹

def chord (m : σ → σ) (w : σ → ℂ) (i : σ) : Poly :=
  C (2:ℂ) - variableRatio w i - variableRatio w (m i)

variable {m : σ → σ} {S : Finset σ} {w z : σ → ℂ} {i : σ}

theorem chordal {u : ℂ} (unit : ‖u‖ = 1) :
    2-u-u⁻¹ = ((‖u-1‖^2 : ℝ) : ℂ) := by
  have v : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq,unit,one_pow,inv_one,Complex.ofReal_one,mul_one]
  have e : u*(starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit,one_pow,Complex.ofReal_one]
  rw [v,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sub,map_one]
  linear_combination -e

theorem Paired.mirror (h : Paired m w S) (hi : i ∈ S) : ‖w (m i)‖ = 1 := by
  rw [h.inverse i hi,norm_inv,h.unit i hi,inv_one]

theorem chord_eval (hw : Paired m w S) (hz : Paired m z S) (hi : i ∈ S) :
    eval z (chord m w i) = ((‖z i/w i-1‖^2:ℝ):ℂ) := by
  have dual : z (m i) / w (m i) = (z i / w i)⁻¹ := by
    rw [hz.inverse i hi,hw.inverse i hi,inv_div_inv,inv_div]
  rw [chord,map_sub,map_sub,eval_C,ratio_eval,ratio_eval,dual]
  exact chordal (u := z i / w i) (by rw [norm_div,hz.unit i hi,hw.unit i hi,div_one])

theorem chord_degree (m : σ → σ) (w : σ → ℂ) (i : σ) :
    (chord m w i).totalDegree ≤ 1 := by
  unfold chord
  exact (degree_sub _ _).trans (max_le ((degree_sub _ _).trans
    (max_le (by simp) (ratio_degree w i))) (ratio_degree w (m i)))

theorem chord_mass (hw : Paired m w S) (hi : i ∈ S) : mass (chord m w i) ≤ 4 := by
  unfold chord
  apply (mass_sub _ _).trans
  apply (add_le_add ((mass_sub _ _).trans
    (add_le_add le_rfl (ratio_mass (hw.unit _ hi)))) (ratio_mass (hw.mirror hi))).trans
  rw [mass_C]
  norm_num

theorem chord_change (hw : Paired m w S) (hi : i ∈ S) (z : σ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    mass (changeAt z t (chord m w i)) ≤ 2*t := by
  rw [chord,map_sub,map_sub,change_C,two_mul]
  apply (mass_sub _ _).trans
  apply add_le_add _ (change_ratio _ ht (hw.mirror hi))
  exact (mass_sub _ _).trans (by rw [mass_zero,zero_add]; exact change_ratio _ ht (hw.unit _ hi))

end Growth.ScalarGrid.Bump

end

/-! The mean squared distance controls the input of the Chebyshev polynomial. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap)

def scale (S : Finset σ) : ℂ := Complex.ofReal ((4*S.card:ℝ)⁻¹)

def average (m : σ → σ) (w : σ → ℂ) (S : Finset σ) : Poly :=
  C (scale S) * ∑ i ∈ S, chord m w i

def distance (w z : σ → ℂ) (S : Finset σ) := gap w z S / (4*S.card)

variable {m : σ → σ} {S : Finset σ} {w z : σ → ℂ}

theorem scale_norm (S : Finset σ) : ‖scale S‖ = (4*(S.card:ℝ))⁻¹ := by
  rw [scale,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem average_degree (m : σ → σ) (w : σ → ℂ) (S : Finset σ) :
    (average m w S).totalDegree ≤ 1 := by
  unfold average
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact degree_sum fun i _ => chord_degree _ _ _

theorem scale_mass {f : σ → Poly} (s : 0 < S.card) {B : ℝ}
    (h : ∀ i ∈ S, mass (f i) ≤ B) : mass (C (scale S) * ∑ i ∈ S, f i) ≤ B/4 := by
  have n := (mass_sum S f).trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul] at n
  apply (mass_mul _ _).trans
  rw [mass_C,scale_norm, inv_mul_le_iff₀ (by positivity)]
  exact n.trans (le_of_eq (by ring))

theorem average_mass (hw : Paired m w S) (s : 0 < S.card) :
    mass (average m w S) ≤ 1 :=
  (scale_mass (f := chord m w) s (fun _ hi => chord_mass hw hi)).trans (by norm_num)

theorem average_change (hw : Paired m w S) (s : 0 < S.card)
    (z : σ → ℂ) {t : ℝ} (p : 0 ≤ t) :
    mass (changeAt z t (average m w S)) ≤ t/2 := by
  rw [average,change_left,map_sum]
  apply (scale_mass s (B := 2*t) (fun i hi => chord_change hw hi z p)).trans
  exact le_of_eq (by ring)

theorem average_eval (hw : Paired m w S) (hz : Paired m z S) :
    eval z (average m w S) = ↑(distance w z S) := by
  rw [average,map_mul,eval_C,map_sum,distance,div_eq_inv_mul,gap,Complex.ofReal_mul,
    Complex.ofReal_sum]
  exact congrArg (scale S * ·) (sum_congr rfl fun _ hi => chord_eval hw hz hi)

theorem distance_self (hw : Paired m w S) : distance w w S = 0 := by
  have g : gap w w S = 0 := by
    apply sum_eq_zero
    intro i hi
    have nz : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw.unit i hi]; norm_num)
    rw [div_self nz,sub_self,norm_zero]
    norm_num
  rw [distance,g,zero_div]

theorem distance_le (hw : Paired m w S) (hz : Paired m z S)
    (s : 0 < S.card) : distance w z S ≤ 1 := by
  rw [distance,div_le_iff₀ (by positivity),one_mul,mul_comm]
  have b : ∀ i ∈ S, ‖z i/w i-1‖^2 ≤ (4:ℝ) := by
    intro i hi
    have e := norm_sub_le (z i / w i) 1
    rw [norm_div,hz.unit i hi,hw.unit i hi,div_one,norm_one] at e
    apply (pow_le_pow_left₀ (norm_nonneg _) e 2).trans
    norm_num
  rw [gap]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum b

end Growth.ScalarGrid.Bump

end

/-! The affine substitution, with all parameters finite. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Bump
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Window

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def argument (m : σ → σ) (w : σ → ℂ) (S : Finset σ) (y : ℝ) : Poly :=
  C (Complex.ofReal (1+y)) - average m w S

def cap (m : σ → σ) (w : σ → ℂ) (S : Finset σ) (N : ℕ) (y : ℝ) : Poly :=
  substitute (argument m w S y) (kernel N y)

variable {m : σ → σ} {w z : σ → ℂ} {S : Finset σ} {y t : ℝ} {N : ℕ}

theorem cap_degree (m : σ → σ) (w : σ → ℂ) (S : Finset σ) (N : ℕ) (y : ℝ) :
    (cap m w S N y).totalDegree ≤ N := by
  apply le_trans _ (kernel_degree N y)
  apply sub_degree
  exact (degree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) (average_degree _ _ _))

theorem cap_mass (hw : Paired m w S) (s : 0 < S.card) (p : 0 ≤ y)
    (q : y ≤ 1) (N : ℕ) : mass (cap m w S N y) ≤ 7^N := by
  apply global_estimate _ p
  unfold argument
  apply (mass_sub _ _).trans
  rw [mass_C, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  linarith only [q,average_mass hw s]

theorem argument_eval (hw : Paired m w S) (hz : Paired m z S) (y : ℝ) :
    eval z (argument m w S y) = Complex.ofReal (1+y-distance w z S) := by
  rw [argument,map_sub,eval_C,average_eval hw hz,Complex.ofReal_sub]

theorem argument_center (hw : Paired m w S) (y : ℝ) :
    eval w (argument m w S y) = Complex.ofReal (1+y) := by
  rw [argument_eval hw hw,distance_self hw,sub_zero]

theorem argument_change (hw : Paired m w S) (s : 0 < S.card) (z : σ → ℂ) (y : ℝ)
    (tp : 0 ≤ t) (small : (N:ℝ)^2 * t ≤ 1) :
    (N:ℝ)^2 * mass (changeAt z t (argument m w S y)) ≤ 1/2 := by
  rw [argument,map_sub,change_C]
  apply (mul_le_mul_of_nonneg_left (mass_sub _ _) (sq_nonneg _)).trans
  rw [mass_zero,zero_add]
  apply (mul_le_mul_of_nonneg_left (average_change hw s z tp) (sq_nonneg _)).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right small (by norm_num)

theorem cap_one (hw : Paired m w S) (p : 0 ≤ y) (N : ℕ) : eval w (cap m w S N y) = 1 := by
  rw [cap, sub_eval (argument_center hw y),kernel_one p,Complex.ofReal_one]

theorem cap_center (hw : Paired m w S) (s : 0 < S.card) (p : 0 ≤ y)
    (tp : 0 ≤ t) (small : (N:ℝ)^2 * t ≤ 1) :
    mass (zoom w t (cap m w S N y)) ≤ 2 :=
  sub_center p (argument_center hw y) (argument_change hw s w y tp small)

theorem cap_far (hw : Paired m w S) (hz : Paired m z S) (s : 0 < S.card)
    (p : 0 ≤ y) (q : y ≤ 1) (tp : 0 ≤ t) (small : (N:ℝ)^2 * t ≤ 1)
    (far : y ≤ distance w z S) :
    mass (zoom z t (cap m w S N y)) ≤ 4*Real.exp (-(N*Real.sqrt y/2)) :=
  sub_away p q far (distance_le hw hz s)
    (argument_eval hw hz y) (argument_change hw s z y tp small)

end Growth.ScalarGrid.Bump

end
