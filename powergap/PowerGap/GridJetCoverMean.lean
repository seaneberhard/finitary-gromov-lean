/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverMass

/-! The squared geometric average, with one possible large term in any rotated grid. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (geom)
open Growth.ScalarGrid.Row (roots root modulus close)
variable {L s M : ℕ} {w z : ℂ}

def mean (M : ℕ) (x : ℂ) : ℂ := (M:ℂ)⁻¹ * geom M x
def valueAt (L : ℕ) (w z : ℂ) := ‖mean (16*L) (z/w)‖^2

theorem mean_size (M : ℕ) (x : ℂ) : ‖mean M x‖ = ‖geom M x‖/M := by
  rw [mean,norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]

theorem mean_bound {x : ℂ} (mp : 0 < M) (u : ‖x‖ = 1) : ‖mean M x‖ ≤ 1 := by
  rw [mean_size,div_le_iff₀ (by positivity),one_mul]
  apply (norm_sum_le _ _).trans
  simp only [norm_pow,u,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,le_refl]

theorem value_le (lp : 0 < L) (u : ‖w‖ = 1) (v : ‖z‖ = 1) : valueAt L w z ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (mean_bound (by positivity) (by rw [norm_div,u,v,div_one]))

theorem value_far (lp : 0 < L) (u : ‖w‖ = 1) (v : ‖z‖ = 1)
    (far : ¬close L w z) : valueAt L w z ≤ 1/2 := by
  have nz := norm_ne_zero_iff.mp (by rw [u]; norm_num : ‖w‖ ≠ 0)
  have unit : ‖z/w‖ = 1 := by rw [norm_div,u,v,div_one]
  have d : 1 ≤ (L:ℝ)*‖z/w-1‖ := by
    rw [div_sub_one nz,norm_div,u,div_one]
    exact le_of_not_gt far
  have p : z/w ≠ 1 := by intro e; rw [e,sub_self,norm_zero,mul_zero] at d; norm_num at d
  have d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr p)
  have e : ‖mean (16*L) (z/w)‖ ≤ 1/2 := by
    rw [mean_size,geom,geom_sum_eq p,norm_div,div_le_iff₀ (by positivity),
      div_le_iff₀ d₀,Nat.cast_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_pow,unit,one_pow,norm_one]
    norm_num
    linarith only [d]
  exact (pow_le_pow_left₀ (norm_nonneg _) e 2).trans (by norm_num)

theorem value_sum (sp : 0 < s) (sl : s ≤ L) (u : ‖w‖ = 1) :
    ∑ x : roots s, valueAt L w x.val ≤ 2 := by
  let z := fun x : roots s => x.val/w
  have nz := norm_ne_zero_iff.mp (by rw [u];norm_num : ‖w‖ ≠ 0)
  have m : 0 < 16*L := by omega
  have a : ∀ x, ‖z x‖ = 1 := fun x => by unfold z;rw [norm_div,modulus sp,u,div_one]
  have p : ∀ i j, z i ^ s = z j ^ s := fun i j => by unfold z;rw [div_pow,div_pow,root sp,root sp]
  have inj : Function.Injective z := fun _ _ h => Subtype.ext ((div_left_inj₀ nz).mp h)
  have b := grid_energy (M := 16*L) sp (by omega) a p inj
  simp only [valueAt,mean_size,div_pow]
  rw [← sum_div,div_le_iff₀ (by positivity)]
  exact b

end Growth.ScalarGrid.Multiscale

end

/-! Representing squared absolute values in the paired ordinary variables. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin)
open Growth.ScalarGrid.Farey (geom)
local notation "cc" => starRingEnd ℂ

variable {k L M : ℕ} {w x : Fin k → ℂ}

def signal (w : Fin k → ℂ) (L : ℕ) (i : Fin k) : MvPolynomial (Pair k) ℂ :=
  box (16*L) (variableRatio (twin w) (Sum.inl i)) *
  box (16*L) (variableRatio (twin w) (Sum.inr i))

theorem signal_degree (w : Fin k → ℂ) (L : ℕ) (i : Fin k) :
    (signal w L i).totalDegree ≤ 32*L := by
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (box_degree _ (ratio_degree _ _)) (box_degree _ (ratio_degree _ _))).trans
  omega

theorem twin_unit (u : ∀ i, ‖w i‖ = 1) (a : Pair k) : ‖twin w a‖ = 1 := by
  cases a with
  | inl i => exact u i
  | inr i => exact (norm_inv _).trans (by rw [u,inv_one])

theorem signal_mass (lp : 0 < L) (u : ∀ i, ‖w i‖ = 1) (i : Fin k) :
    mass (signal w L i) ≤ 1 := by
  apply (mass_mul _ _).trans
  exact (mul_le_of_le_one_right (mass_nonneg _)
    (box_mass (by positivity) (ratio_mass (twin_unit u _)))).trans
      (box_mass (by positivity) (ratio_mass (twin_unit u _)))

theorem box_mean (M : ℕ) (a b : σ → ℂ) (i : σ) :
    eval b (box M (variableRatio a i)) = mean M (b i/a i) := by
  rw [box,recip,map_mul,eval_C,map_sum]
  simp only [map_pow,ratio_eval,mean,geom]

theorem mean_inverse {z : ℂ} (h : ‖z‖ = 1) (M : ℕ) :
    mean M z⁻¹ = cc (mean M z) := by
  have k : cc z = z⁻¹ := (inv_eq_of_mul_eq_one_right (star_unit h)).symm
  simp only [mean,geom,map_mul,map_inv₀,map_natCast,map_sum,map_pow,k]

theorem signal_value (u : ∀ i, ‖w i‖ = 1) (v : ∀ i, ‖x i‖ = 1)
    (L : ℕ) (i : Fin k) :
    eval (twin x) (signal w L i) = (valueAt L (w i) (x i):ℂ) := by
  have nv : ‖x i / w i‖ = 1 := by rw [norm_div,u,v,div_one]
  rw [signal,map_mul,box_mean,box_mean]
  change mean _ (x i/w i) * mean _ ((x i)⁻¹/(w i)⁻¹) = _
  rw [show (x i)⁻¹/(w i)⁻¹ = (x i/w i)⁻¹ by simp [div_eq_mul_inv,mul_comm],mean_inverse nv,valueAt,sq_cast]

theorem signal_one (u : ∀ i, ‖w i‖ = 1) (lp : 0 < L) (i : Fin k) :
    eval (twin w) (signal w L i) = 1 := by
  have b (a : Pair k) : eval (twin w) (box (16*L) (variableRatio (twin w) a)) = 1 := by
    apply box_one (by positivity)
    rw [ratio_eval,div_self (norm_ne_zero_iff.mp (by rw [twin_unit u];norm_num))]
  rw [signal,map_mul,b,b,one_mul]

end Growth.ScalarGrid.Multiscale

end

/-! The mass of the nonconstant terms after a dilation at a torus point. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.TaylorJet (constant_zoom)

theorem split_mass (P : Poly) :
    mass (P-C (constantCoeff P)) + ‖constantCoeff P‖ = mass P := by
  classical
  let Q := P-C (constantCoeff P)
  let s := insert 0 (P.support ∪ Q.support)
  have a : P.support ⊆ s := subset_union_left.trans (subset_insert _ _)
  have b : Q.support ⊆ s := subset_union_right.trans (subset_insert _ _)
  have e : (0 : σ →₀ ℕ) ∈ s := mem_insert_self _ _
  have z : Q.coeff 0 = 0 := by
    rw [← constantCoeff_eq]
    unfold Q
    rw [map_sub,constantCoeff_C,sub_self]
  change mass Q + ‖constantCoeff P‖ = mass P
  rw [mass_extend _ b,mass_extend _ a,← sum_erase_add _ (fun i => ‖Q.coeff i‖) e,
    ← sum_erase_add _ (fun i => ‖P.coeff i‖) e,z,norm_zero,add_zero,constantCoeff_eq]
  congr 1
  apply sum_congr rfl
  intro d hd
  change ‖P.coeff d - (C (constantCoeff P)).coeff d‖ = _
  rw [coeff_C,ite_eq_right (mem_erase.mp hd).1.symm,sub_zero]

variable {z : σ → ℂ} {t : ℝ} {D : ℕ}

theorem mono_change (u : ∀ i, ‖z i‖ = 1) (p : 0 ≤ t)
    (d : σ →₀ ℕ) (a : ℂ) (h : (d.sum fun _ j => j) ≤ D) :
    mass (changeAt z t (monomial d a)) ≤ ‖a‖ * (Real.exp (D*t) - 1) := by
  have b := (zoom_exp p u (monomial d a)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((totalDegree_monomial_le d a).trans h)) p)) (mass_nonneg _))
  have g := split_mass (zoom z t (monomial d a))
  rw [constant_zoom,← change_apply] at g
  rw [eval_monomial,norm_mul,Finsupp.prod,norm_prod] at g
  simp only [norm_pow,u,one_pow,prod_const_one,mul_one] at g
  rw [mass_monomial] at b
  linarith only [b,g]

theorem vary {P : Poly} (u : ∀ i, ‖z i‖ = 1) (p : 0 ≤ t) (h : P.totalDegree ≤ D) :
    mass (changeAt z t P) ≤ mass P * (Real.exp (D*t)-1) := by
  conv_lhs => rw [P.as_sum,map_sum]
  conv_rhs => rw [mass,sum_mul]
  exact (mass_sum _ _).trans (sum_le_sum fun d hd => mono_change u p d _ ((le_totalDegree hd).trans h))

end Growth.ScalarGrid.Multiscale

end

/-! A multiplicative bound for the nonconstant part with separate control of the constant. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

structure Near (d : ℕ) (v : ℝ) (P : Poly) : Prop where
  at_zero : ‖constantCoeff P‖ ≤ 1
  rest : mass P - ‖constantCoeff P‖ ≤ (1+2*v)^d-1

variable {P Q : MvPolynomial σ ℂ} {d n : ℕ} {v : ℝ}

theorem Near.full (h : Near d v P) : mass P ≤ (1+2*v)^d := by
  linarith only [h.at_zero,h.rest]

theorem Near.mul (h : Near d v P) (g : Near n v Q) : Near (d+n) v (P*Q) := by
  have mp := mass_nonneg (P - C (constantCoeff P))
  have nr : 0 ≤ mass P - ‖constantCoeff P‖ := by linarith only [split_mass P,mp]
  constructor
  · rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) g.at_zero).trans h.at_zero
  · rw [map_mul,norm_mul,pow_add]
    have e := mul_le_mul h.rest g.full (mass_nonneg Q) (nr.trans h.rest)
    have mq := mass_nonneg (Q-C (constantCoeff Q))
    have nq : 0 ≤ mass Q-‖constantCoeff Q‖ := by linarith only [split_mass Q,mq]
    have f := (mul_le_of_le_one_left nq h.at_zero).trans g.rest
    linarith only [mass_mul P Q,e,f]

theorem Near.pow (h : Near d v P) (a : ℕ) : Near (a*d) v (P^a) := by
  induction a with
  | zero =>
    rw [pow_zero,zero_mul]
    exact ⟨by simp,by simp [mass_one]⟩
  | succ a ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

theorem Near.move (h : Near d v P) (u : 0 ≤ v) (hn : d ≤ n) : Near n v P :=
  ⟨h.at_zero,h.rest.trans (sub_le_sub
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2*v)) hn) le_rfl)⟩

end Growth.ScalarGrid.Multiscale

end

/-! Mass control on both halves of the binomial expansion. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

theorem basis_bound (x : Poly) (n r : ℕ) :
    mass (basis n x r) ≤ mass x ^ r * mass (1-x) ^ (n-r) * n.choose r := by
  unfold basis
  apply (mass_mul _ _).trans
  rw [mass_nat]
  refine mul_le_mul_of_nonneg_right ((mass_mul _ _).trans ?_) (by positivity)
  exact mul_le_mul (mass_pow _ _) (mass_pow _ _) (mass_nonneg _) (pow_nonneg (mass_nonneg _) _)

theorem bin_total (x : Poly) (m : ℕ) :
    mass (flat m x) + mass (1-flat m x) ≤ (mass x + mass (1-x))^(2*m+1) := by
  have e : 1-flat m x = ∑ r ∈ range (m+1), basis (2*m+1) x (m+1+r) := by
    rw [← rest m x,add_sub_cancel_left]
  rw [e,flat]
  apply (add_le_add (mass_sum _ _) (mass_sum _ _)).trans
  rw [← sum_range_add,show m+1+(m+1) = 2*m+1+1 by omega,add_pow]
  exact sum_le_sum fun j _ => basis_bound x _ j

theorem real_flat {a : ℝ} (p : 0 ≤ a) (q : a ≤ 1) (m : ℕ) :
    0 ≤ flat m a ∧ flat m a ≤ 1 := by
  have h : 0 ≤ 1-a := sub_nonneg.mpr q
  have g (j : ℕ) : 0 ≤ basis (2*m+1) a j := by unfold basis;positivity
  exact ⟨sum_nonneg fun j _ => g j, (le_add_of_nonneg_right
    (sum_nonneg (s := range (m+1)) fun j _ => g (m+1+j))).trans_eq (rest m a)⟩

theorem map_flat {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (m : ℕ) (a : A) :
    f (flat m a) = flat m (f a) := by
  simp only [flat,basis,map_sum,map_mul,map_pow,map_sub,map_one,map_natCast]

end Growth.ScalarGrid.Multiscale

end
