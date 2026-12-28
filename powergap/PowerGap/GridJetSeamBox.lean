/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetSeamBounds

/-! Normalized geometric sums in one chosen coordinate. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type*}

local notation "Poly" => MvPolynomial σ ℂ

def variableRatio (w : σ → ℂ) (i : σ) : Poly := X i * C (w i)⁻¹

theorem ratio_degree (w : σ → ℂ) (i : σ) : (variableRatio w i).totalDegree ≤ 1 := by
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_X,totalDegree_C])

theorem ratio_mass {w : σ → ℂ} {i : σ} (h : ‖w i‖ = 1) : mass (variableRatio w i) ≤ 1 := by
  exact (mass_mul _ _).trans (by rw [mass_X,mass_C,norm_inv,h,inv_one,one_mul])

theorem ratio_eval (w z : σ → ℂ) (i : σ) : eval z (variableRatio w i) = z i / w i := by
  rw [variableRatio,map_mul,eval_X,eval_C,div_eq_mul_inv]

def box (s : ℕ) (x : Poly) : Poly := recip s * ∑ j ∈ range s, x^j

theorem box_degree (s : ℕ) {x : Poly} (h : x.totalDegree ≤ 1) :
    (box s x).totalDegree ≤ s := by
  unfold box recip
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply degree_sum
  intro j hj
  apply (totalDegree_pow x j).trans
  exact (Nat.mul_le_mul_left j h).trans (by rw [mul_one]; exact le_of_lt (mem_range.mp hj))

theorem box_mass {s : ℕ} (sp : 0 < s) {x : Poly} (h : mass x ≤ 1) : mass (box s x) ≤ 1 := by
  have upper : mass (∑ j ∈ range s, x^j) ≤ s := by
    refine (mass_sum _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_)
    · intro j _
      simpa only [one_pow] using (mass_pow x j).trans (pow_le_pow_left₀ (mass_nonneg _) h _)
    · simp
  unfold box recip
  apply (mass_mul _ _).trans
  rw [mass_C,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left upper (by positivity)).trans (inv_mul_cancel₀ (by positivity)).le

theorem box_one {s : ℕ} (sp : 0 < s) {x : Poly} {z : σ → ℂ}
    (h : eval z x = 1) : eval z (box s x) = 1 := by
  rw [box,recip,map_mul,eval_C,map_sum]
  simp only [map_pow,h,one_pow,sum_const,card_range,nsmul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr sp.ne')

theorem box_zero {s : ℕ} {x : Poly} {z : σ → ℂ} (hn : eval z x ≠ 1)
    (h : (eval z x)^s = 1) : eval z (box s x) = 0 := by
  rw [box,map_mul,map_sum]
  simp_rw [map_pow]
  rw [geom_sum_eq hn,h,sub_self,zero_div,mul_zero]

end Growth.ScalarGrid.Seam

end

/-! Products that distinguish matching coordinates on every candidate grid. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type*}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (candidateOrders order_count divisors)

def cell (r L A : ℕ) (w : σ → ℂ) (i : σ) : Poly :=
  ∏ s ∈ candidateOrders r L A, box s (variableRatio w i)

variable {r s L A : ℕ} {w z : σ → ℂ} {i : σ}

theorem cell_degree (rp : 0 < r) (L A : ℕ) (w : σ → ℂ) (i : σ) :
    (cell r L A w i).totalDegree ≤ (divisors r).card*A*L := by
  unfold cell
  apply (degree_prod _ _).trans
  refine (sum_le_sum (g := fun _ => L) ?_).trans ?_
  · intro s hs
    have h := mem_range.mp (mem_filter.mp hs).1
    exact (box_degree s (ratio_degree _ _)).trans (by omega)
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (order_count rp L A)

theorem cell_mass (r L A : ℕ) (h : ‖w i‖ = 1) : mass (cell r L A w i) ≤ 1 := by
  unfold cell
  apply (mass_prod _ _).trans
  refine (compare_prod (g := fun _ => (1:ℝ)) (fun _ _ => mass_nonneg _) ?_).trans ?_
  · exact fun s hs => box_mass (mem_filter.mp hs).2.1 (ratio_mass h)
  · simp

theorem cell_one (r L A : ℕ) (nz : w i ≠ 0) (same : z i = w i) :
    eval z (cell r L A w i) = 1 := by
  rw [cell,map_prod]
  exact prod_eq_one fun s hs => box_one (mem_filter.mp hs).2.1
    (by rw [ratio_eval,same,div_self nz])

theorem cell_zero (mem : s ∈ candidateOrders r L A)
    (wp : w i ^ s = 1) (zp : z i ^ s = 1) (nz : w i ≠ 0) (diff : z i ≠ w i) :
    eval z (cell r L A w i) = 0 := by
  rw [cell,map_prod]
  apply prod_eq_zero mem
  apply box_zero
  · rw [ratio_eval,Ne,div_eq_one_iff_eq nz]
    exact diff
  · rw [ratio_eval,div_pow,wp,zp,div_one]

end Growth.ScalarGrid.Seam

end

/-! One and the same polynomial for all the close pairs on common grids. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (candidateOrders divisors mismatch)

def onGrid (r L A J : ℕ) (w : σ → ℂ) (S : Finset σ) : Poly :=
  gate (fun i : S => cell r L A w i.val) J

variable {r s L A J : ℕ} {w z : σ → ℂ} {S : Finset σ}

theorem onGrid_degree (rp : 0 < r) (L A J : ℕ) (w : σ → ℂ) (S : Finset σ) :
    (onGrid r L A J w S).totalDegree ≤ 3*J*((divisors r).card*A*L) :=
  gate_degree J _ (fun i => cell_degree rp L A w i.val)

theorem onGrid_mass (r L A J : ℕ) (unit : ∀ i ∈ S, ‖w i‖ = 1) :
    mass (onGrid r L A J w S) ≤ allowanceMass S.card J := by
  unfold onGrid
  rw [← Fintype.card_coe S]
  exact gate_mass J _ (fun i => cell_mass _ _ _ (unit i.val i.property))

theorem onGrid_center (r L A J : ℕ) (nz : ∀ i ∈ S, w i ≠ 0) :
    onGrid r L A J w S - 1 ∈ (atPoint w)^(J+1) :=
  gate_at_center J (fun i => cell_one r L A (nz i.val i.property) rfl)

theorem mismatches (w z : σ → ℂ) (S : Finset σ) :
    (univ.filter (fun i : S => z i.val ≠ w i.val)).card = (mismatch w z S).card := by
  classical
  rw [← attach_eq_univ, filter_attach (fun i => z i ≠ w i), card_map,card_attach]
  rfl

theorem onGrid_hit (mem : s ∈ candidateOrders r L A) (nz : ∀ i ∈ S, w i ≠ 0)
    (both : ∀ i ∈ S, w i ^ s = 1 ∧ z i ^ s = 1) (pos : 0 < (mismatch w z S).card)
    (few : (mismatch w z S).card ≤ J) :
    onGrid r L A J w S ∈ (atPoint z)^(J+1) := by
  classical
  let E := univ.filter (fun i : S => z i.val ≠ w i.val)
  have n : E.card = (mismatch w z S).card := mismatches _ _ _
  have small := n.le.trans few
  have ne := (pos.trans_eq n.symm).ne'
  have val := gate_jet (z := z) (E := E) (J := J) (b := fun i : S => cell r L A w i.val)
    (fun i hi => cell_zero mem (both _ i.property).1 (both _ i.property).2
      (nz _ i.property) (mem_filter.mp hi).2)
    (fun i hi => cell_one r L A (nz _ i.property)
      (Classical.byContradiction fun no => hi (mem_filter.mpr ⟨mem_univ i,no⟩))) small
  simpa only [ne,ite_false,sub_zero,onGrid] using val

end Growth.ScalarGrid.Seam

end

/-! Substitution into a single coordinate transfers the divisor filters and their jets. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type*}

local notation "Poly" => MvPolynomial σ ℂ

def liftCoord (i : σ) : Polynomial ℂ →+* Poly :=
  Polynomial.eval₂RingHom C (X i)

theorem lift_C (i : σ) (a : ℂ) : liftCoord i (Polynomial.C a) = C a :=
  Polynomial.eval₂_C C (X i)

theorem lift_X (i : σ) : liftCoord i Polynomial.X = X i :=
  Polynomial.eval₂_X C (X i)

theorem lift_sum (i : σ) (Q : Polynomial ℂ) :
    liftCoord i Q = ∑ j ∈ Q.support, C (Q.coeff j) * X i ^ j := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  simp_rw [map_mul,map_pow,lift_C,lift_X]

theorem lift_eval (i : σ) (z : σ → ℂ) (Q : Polynomial ℂ) :
    eval z (liftCoord i Q) = Q.eval (z i) := by
  rw [lift_sum,map_sum]
  conv_rhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp_rw [map_mul,map_pow,eval_C,eval_X,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]

theorem lift_degree (i : σ) (Q : Polynomial ℂ) :
    (liftCoord i Q).totalDegree ≤ Q.natDegree := by
  rw [lift_sum]
  apply degree_sum
  intro j hj
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_pow _ _).trans
  rw [totalDegree_X,mul_one]
  exact Polynomial.le_natDegree_of_mem_supp j hj

theorem lift_mass (i : σ) (Q : Polynomial ℂ) : mass (liftCoord i Q) ≤ Farey.weight Q := by
  rw [lift_sum]
  apply (mass_sum _ _).trans
  apply sum_le_sum
  intro j _
  apply (mass_mul _ _).trans
  rw [mass_C]
  exact mul_le_of_le_one_right (norm_nonneg _) ((mass_pow _ _).trans
    (by rw [mass_X,one_pow]))

theorem lift_dvd {i : σ} {z : σ → ℂ} {Q : Polynomial ℂ} {M : ℕ}
    (h : (Polynomial.X-Polynomial.C (z i))^M ∣ Q) :
    liftCoord i Q ∈ (atPoint z)^M := by
  obtain ⟨R,rfl⟩ := h
  rw [map_mul,map_pow,map_sub,lift_X,lift_C]
  apply Ideal.mul_mem_right
  exact Ideal.pow_mem_pow (by rw [mem_at,map_sub,eval_X,eval_C,sub_self]) _

end Growth.ScalarGrid.Seam

end

/-! A filter at one divisor, with a degree bound uniform in that divisor. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Seam

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (HasFactor divisors)

def price (L A J : ℕ) : ℝ :=
  4*(J+1:ℝ)*L*A*(1+Real.log ((A:ℝ)^2))

theorem price_nonneg (L A J : ℕ) (ap : 0 < A) : 0 ≤ price L A J := by
  have lo : (1:ℝ) ≤ A := by exact_mod_cast ap
  have log := Real.log_nonneg (one_le_pow₀ lo (n := 2))
  unfold price
  positivity

variable {r L A J d : ℕ} {w : σ → ℂ} {S : Finset σ}

theorem price_le (L A J d : ℕ) (dp : 0 < d) (dl : d ≤ L) (ap : 0 < A) :
    4*(J+1:ℝ)*L*A*(1+Real.log ((↑(min A (L/d)):ℝ)^2)) ≤ price L A J := by
  have p : 0 < min A (L/d) := lt_min ap (Nat.div_pos dl dp)
  have m : (↑(min A (L/d)):ℝ) ≤ A := by exact_mod_cast min_le_left _ _
  unfold price
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.log_le_log (by positivity)
      (pow_le_pow_left₀ (by positivity) m _)) _) (by positivity)

def active (r L A J d : ℕ) (w : σ → ℂ) (S : Finset σ) : Prop :=
  ∃ i ∈ S, HasFactor r L A d J (w i)

def kills (r L A J d : ℕ) (P : Poly) (S : Finset σ) : Prop :=
  ∀ s : ℕ, 0 < s → s ≤ L → Nat.gcd r s = d → s/d ≤ A →
    ∀ z : σ → ℂ, (∀ i ∈ S, z i ^ s = 1) → P ∈ (atPoint z)^(J+1)

structure Valid (r L A J d : ℕ) (w : σ → ℂ) (S : Finset σ) (P : Poly) : Prop where
  wt : mass P ≤ 1
  deg : (P.totalDegree:ℝ) ≤ price L A J
  val : eval w P = 1
  vanishes : active r L A J d w S → kills r L A J d P S

theorem filter_exists (rp : 0 < r) (rl : r ≤ L) (ap : 0 < A) (J : ℕ)
    (w : σ → ℂ) (S : Finset σ) (d : ℕ) (hd : d ∈ divisors r) :
    ∃ P : Poly, Valid r L A J d w S P := by
  classical
  by_cases a : active r L A J d w S
  · have div := (mem_filter.mp hd).2
    have pd := Nat.pos_of_dvd_of_pos div rp
    have dl := (Nat.le_of_dvd rp div).trans rl
    obtain ⟨i,hi,Q,qm,qw,qd,qk⟩ := a
    refine ⟨liftCoord i Q, (lift_mass _ _).trans qm.le, ?_, (lift_eval _ _ _).trans qw, ?_⟩
    · have de : ((liftCoord i Q).totalDegree:ℝ) ≤ Q.natDegree := by
        exact_mod_cast lift_degree i Q
      exact de.trans (qd.trans (price_le _ _ _ _ pd dl ap))
    · intro _ s sp sl g t z h
      exact lift_dvd (i := i) (qk s sp sl g t _ (h i hi))
  · refine ⟨1,mass_one.le,?_,map_one _,fun h => (a h).elim⟩
    rw [totalDegree_one,Nat.cast_zero]
    exact price_nonneg _ _ _ ap

end Growth.ScalarGrid.Seam

end
