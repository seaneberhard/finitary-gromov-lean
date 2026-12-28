/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverMean

/-! Preparing the three factors of the smoothed one-coordinate cutoff. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {Z : MvPolynomial σ ℂ} {a v : ℝ}

structure Source (Z : Poly) (a v : ℝ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 1
  at_zero : constantCoeff Z = (a:ℂ)
  change : mass (Z-C (a:ℂ)) ≤ v

theorem Source.pos (h : Source Z a v) : 0 ≤ v := (mass_nonneg _).trans h.change

theorem Source.first (h : Source Z a v) : Near 1 v Z := by
  have b : ‖constantCoeff Z‖ = a := by rw [h.at_zero,Complex.norm_of_nonneg h.lo]
  have e := split_mass Z
  have g := h.change
  rw [← h.at_zero] at g
  exact ⟨b.le.trans h.hi, by rw [pow_one];linarith only [e,g,h.pos]⟩

theorem Source.second (h : Source Z a v) : Near 1 v (Z+Z-1) := by
  have u : constantCoeff (Z+Z-1) = ((a+a-1:ℝ):ℂ) := by
    rw [map_sub,map_add,h.at_zero,map_one,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one]
  constructor
  · rw [u,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [h.lo],by linarith only [h.hi]⟩
  · rw [← eq_sub_of_add_eq (split_mass _),u,pow_one]
    have e : Z+Z-1-C ((a+a-1:ℝ):ℂ) = (Z-C (a:ℂ))+(Z-C (a:ℂ)) := by
      rw [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,map_sub,map_add,map_one]
      ring
    rw [e]
    exact (mass_add _ _).trans ((add_le_add h.change h.change).trans (le_of_eq (by ring)))

theorem Source.bin (h : Source Z a v) (m : ℕ) : Near (2*m+1) v (1-flat m Z) := by
  have c : mass Z ≤ a+v := by
    have e := split_mass Z
    rw [h.at_zero,Complex.norm_of_nonneg h.lo] at e
    linarith only [e,h.change]
  have u : mass (1-Z) ≤ 1-a+v := by
    have d : 1-Z = C ((1-a:ℝ):ℂ) - (Z-C (a:ℂ)) := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,map_sub,map_one];ring
    rw [d]
    apply (mass_sub _ _).trans
    rw [mass_C,Complex.norm_of_nonneg (sub_nonneg.mpr h.hi)]
    exact add_le_add_right h.change _
  have b := (bin_total Z m).trans (pow_le_pow_left₀
    (add_nonneg (mass_nonneg _) (mass_nonneg _))
    (show mass Z + mass (1-Z) ≤ 1+2*v by linarith only [c,u]) _)
  have hm : constantCoeff (flat m Z) = ((flat m a:ℝ):ℂ) := by
    rw [map_flat,h.at_zero]
    exact (map_flat Complex.ofRealHom m a).symm
  have f := real_flat h.lo h.hi m
  have e : ‖constantCoeff (1-flat m Z)‖ = 1-flat m a := by
    rw [map_sub,map_one,hm,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr f.2)]
  have l : flat m a ≤ mass (flat m Z) := by
    have x := split_mass (flat m Z)
    rw [hm,Complex.norm_of_nonneg f.1] at x
    exact (le_add_of_nonneg_left (mass_nonneg _)).trans_eq x
  exact ⟨by rw [e];linarith only [f.1],by rw [e];linarith only [b,l]⟩

end Growth.ScalarGrid.Multiscale

end

/-! One smoothed cutoff, including its exact value at the center and its jet error. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def smooth {A : Type} [CommRing A] (m : ℕ) (x : A) := x*(x+x-1)^20 * (1-flat m x)

theorem map_smooth {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (m : ℕ) (a : A) :
    f (smooth m a) = smooth m (f a) := by
  simp only [smooth,map_mul,map_sub,map_add,map_pow,map_one,map_flat]

theorem smooth_one (m : ℕ) : smooth m (1:ℂ) = 1 := by
  have h : flat m (1:ℂ) = 0 := by
    apply sum_eq_zero
    intro i hi
    have v : 2*m+1-i ≠ 0 := by have := mem_range.mp hi; omega
    rw [basis,sub_self,zero_pow v,mul_zero,zero_mul]
  simp [smooth,h]

variable {Z : MvPolynomial σ ℂ} {a v : ℝ}

theorem Source.smooth_near (h : Source Z a v) (m : ℕ) :
    Near (2*m+22) v (smooth m Z) := by
  have f := (h.first.mul (h.second.pow 20)).mul (h.bin m)
  rw [show 1+20*1+(2*m+1)=2*m+22 by omega] at f
  exact f

theorem Source.smoothed (h : Source Z a v) (m : ℕ) :
    mass (smooth m Z-C ((smooth m a:ℝ):ℂ)) ≤ (1+2*v)^(2*m+22)-1 := by
  have e : constantCoeff (smooth m Z) = ((smooth m a:ℝ):ℂ) := by
    rw [map_smooth,h.at_zero]
    exact (map_smooth Complex.ofRealHom m a).symm
  rw [← e,eq_sub_of_add_eq (split_mass _)]
  exact (h.smooth_near m).rest

theorem smooth_degree (x : Poly) (m : ℕ) :
    (smooth m x).totalDegree ≤ (2*m+22)*x.totalDegree := by
  have d : (x+x-1).totalDegree ≤ x.totalDegree :=
    (degree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_self _).le) (by simp))
  have e : (1-flat m x).totalDegree ≤ (2*m+1)*x.totalDegree :=
    (degree_sub _ _).trans (max_le (by simp) (flat_deg x m))
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add_left
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ d)) _)) e).trans
  exact le_of_eq (by ring)

theorem smooth_mass (x : Poly) (h : mass x ≤ 1) (m : ℕ) :
    mass (smooth m x) ≤ 3^(2*m+22) := by
  have k : mass (x+x-1) ≤ 3 := by
    apply (mass_sub _ _).trans
    rw [mass_one]
    linarith only [mass_add x x,h]
  have u : mass (1-flat m x) ≤ 3^(2*m+2) := by
    apply (mass_sub _ _).trans
    rw [mass_one,pow_succ]
    have t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := 2*m+1)
    linarith only [t,flat_mass _ h m]
  have f : mass (x*(x+x-1)^20) ≤ 3^20 :=
    (mass_mul _ _).trans ((mul_le_of_le_one_left (mass_nonneg _) h).trans
      ((mass_pow _ _).trans (pow_le_pow_left₀ (mass_nonneg _) k _)))
  apply (mass_mul _ _).trans
  apply (mul_le_mul f u (mass_nonneg _) (by positivity)).trans
  rw [← pow_add,show 20+(2*m+2) = 2*m+22 by omega]

end Growth.ScalarGrid.Multiscale

end

/-! A majority polynomial is close to a step away from its midpoint. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {a : ℝ} {m i : ℕ}

theorem symmetry (m : ℕ) (a : ℝ) : flat m (1-a) = 1 - flat m a := by
  have e : 1-flat m a = ∑ i ∈ range (m+1), basis (2*m+1) a (m+1+i) := by
    rw [← rest m a,add_sub_cancel_left]
  rw [e,flat]
  conv_lhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have v := mem_range.mp hi
  have d : 2*m+1-(m+1+i) = m+1-1-i := by omega
  rw [basis,basis,sub_sub_cancel,← d,Nat.choose_symm (by omega : m+1+i ≤ 2*m+1),
    Nat.sub_sub_self (by omega),mul_comm ((1-a)^_)]

theorem single_tail (p : 1/2 ≤ a) (q : a ≤ 1) (h : i ≤ m) :
    a^i*(1-a)^(2*m+1-i) ≤ (a*(1-a))^m/2 := by
  have u : 0 ≤ 1-a := sub_nonneg.mpr q
  have v : 0 ≤ a := by linarith
  rw [show 2*m+1-i = m+(m-i)+1 by omega,pow_succ,pow_add]
  have w := pow_le_pow_left₀ u (by linarith only [p] : 1-a ≤ a) (m-i)
  calc
    _ ≤ a^i*((1-a)^m*a^(m-i)*(1/2)) := by
      have b := mul_le_mul_of_nonneg_left w (pow_nonneg u m)
      exact mul_le_mul_of_nonneg_left (mul_le_mul b (by linarith only [p]) u
        (by positivity)) (pow_nonneg v _)
    _ = (a*(1-a))^m/2 := by
      have b : a^m = a^i * a^(m-i) := by rw [← pow_add,Nat.add_sub_of_le h]
      rw [mul_pow,b]
      ring

theorem flat_tail (m : ℕ) (p : 1/2 ≤ a) (q : a ≤ 1) : flat m a ≤ (4*a*(1-a))^m := by
  have u : 0 ≤ 1-a := sub_nonneg.mpr q
  have v : 0 ≤ a := by linarith
  let c := (a*(1-a))^m/2
  have h : 0 ≤ c := by unfold c;positivity
  calc
    _ ≤ ∑ i ∈ range (m+1), c * (2*m+1).choose i := by
      exact sum_le_sum fun _ hi => mul_le_mul_of_nonneg_right
        (single_tail p q (Nat.le_of_lt_succ (mem_range.mp hi))) (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ range (2*m+1+1), c * (2*m+1).choose i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros;positivity)
    _ = (4*a*(1-a))^m := by
      rw [← mul_sum,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,
        pow_succ,pow_mul]
      unfold c
      rw [mul_assoc 4 a (1-a),mul_pow 4]
      ring

end Growth.ScalarGrid.Multiscale

end

/-! A uniform scalar error for the smoothed cutoff. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

variable {a b : ℝ} {m n : ℕ}

def limit (a : ℝ) := a * max (a+a-1) 0 ^ 20

theorem limit_far (a : ℝ) (h : a ≤ 1/2) : limit a = 0 := by
  simp only [limit,max_eq_right (by linarith : a+a-1 ≤ 0),zero_pow (by decide : 20 ≠ 0),mul_zero]

theorem limit_nonneg (h : 0 ≤ a) : 0 ≤ limit a := by unfold limit;positivity

theorem limit_one (h : 0 ≤ a) (q : a ≤ 1) : limit a ≤ 1 := by
  have u : max (a+a-1) 0 ≤ 1 := max_le (by linarith only [q]) zero_le_one
  exact (mul_le_of_le_one_right h (pow_le_one₀ (le_max_right _ _) u)).trans q

theorem small_tail (p : 0 ≤ b) (q : b ≤ 1) (n : ℕ) :
    b*(1-b)^n ≤ 1/((n:ℝ)+1) := by
  have u : 0 ≤ 1-b := sub_nonneg.mpr q
  have v : 1-b ≤ 1 := sub_le_self _ p
  have h : ∑ _ ∈ range (n+1), (1-b)^n ≤ ∑ i ∈ range (n+1), (1-b)^i :=
    sum_le_sum fun _ i => pow_le_pow_of_le_one u v (Nat.le_of_lt_succ (mem_range.mp i))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  have e := geom_sum_mul_neg (1-b) (n+1)
  rw [sub_sub_cancel] at e
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h p,e,pow_nonneg u (n+1)]

theorem damp (p : 0 ≤ b) (q : b ≤ 1) (fit : n*10 ≤ m) :
    b^10*(1-b)^m ≤ (1/((n:ℝ)+1))^10 := by
  have u : 0 ≤ 1-b := sub_nonneg.mpr q
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one u (sub_le_self _ p) fit) (pow_nonneg p 10)).trans
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg p (pow_nonneg u _)) (small_tail p q n) _

theorem step_error (lo : 0 ≤ a) (hi : a ≤ 1) (fit : n*10 ≤ m) :
    |smooth m a - limit a| ≤ a * (1/((n:ℝ)+1))^10 := by
  have z : 0 ≤ 1-a := sub_nonneg.mpr hi
  have w : 0 ≤ 4*a*(1-a) := by positivity
  have sq : 4*a*(1-a) = 1-(a+a-1)^2 := by ring
  have up : (a+a-1)^2 ≤ 1 := by linarith only [w,sq]
  have d : (a+a-1)^20 * (4*a*(1-a))^m ≤ (1/((n:ℝ)+1))^10 := by
    rw [sq,show 20=2*10 by decide, pow_mul]
    exact damp (sq_nonneg _) up fit
  have f := real_flat lo hi m
  have k : 0 ≤ (a+a-1)^20 := by positivity
  rcases le_total a (1/2) with l|l
  · have e := flat_tail m (show 1/2 ≤ 1-a by linarith) (sub_le_self _ lo)
    rw [symmetry,sub_sub_cancel,show 4*(1-a)*a=4*a*(1-a) by ring] at e
    rw [limit_far a l,sub_zero,smooth,abs_of_nonneg
      (mul_nonneg (mul_nonneg lo k) (sub_nonneg.mpr f.2)),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left e k).trans d) lo
  · rw [limit,max_eq_left (by linarith only [l] : 0 ≤ a+a-1),smooth,mul_sub,mul_one,
      sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (mul_nonneg lo k) f.1),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (flat_tail m l hi) k).trans d) lo

end Growth.ScalarGrid.Multiscale

end

/-! An explicit scale for the variation of all the cutoff polynomials. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

def orderAt (r : ℕ) := 1024*2^r
def depth (r : ℕ) := 2*orderAt r + 22
def spread (L : ℕ) (t : ℝ) := Real.exp (↑(32*L)*t)-1
def drift (L r : ℕ) (t : ℝ) := (1+2*spread L t)^(depth r)-1
def Time (R L : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ 16*(L:ℝ)*depth R*(↑(32*L)*t) ≤ eps R

theorem exp_linear {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/2) : Real.exp x - 1 ≤ 2*x := by
  have e := Real.exp_bound_div_one_sub_of_interval lo (show x < 1 by linarith)
  have u := (le_div_iff₀ (by linarith : 0 < 1-x)).mp e
  have b : 1 ≤ (2*x+1)*(1-x) := by nlinarith
  have w := le_of_mul_le_mul_right (u.trans b) (by linarith : 0 < 1-x)
  linarith only [w]

theorem eps_le_one (r : ℕ) : eps r ≤ 1 := by
  rw [eps,inv_le_one₀ (by positivity)]
  exact one_le_pow₀ (by norm_num)

theorem eps_rev {r R : ℕ} (h : r ≤ R) : eps R ≤ eps r := by
  rw [eps,eps]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀
    (by norm_num) (by omega))

theorem depth_mono {r R : ℕ} (h : r ≤ R) : depth r ≤ depth R := by
  unfold depth orderAt
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) h))) _

variable {L R r : ℕ} {t : ℝ}

theorem Time.step (w : Time R L t) (h : r ≤ R) : Time r L t := by
  have ht := w.1
  refine ⟨ht,le_trans ?_ (w.2.trans (eps_rev h))⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (depth_mono h)) (by positivity)) (by positivity)

theorem spread_nonneg (L : ℕ) (p : 0 ≤ t) : 0 ≤ spread L t :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))

theorem drift_nonneg (L r : ℕ) (p : 0 ≤ t) : 0 ≤ drift L r t :=
  sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (spread_nonneg _ p))))

theorem Time.drift_le (w : Time R L t) (l : 0 < L) (h : r ≤ R) :
    (L:ℝ) * drift L r t ≤ eps r/2 := by
  let x := (↑(32*L):ℝ)*t
  have tp := w.1
  have xp : 0 ≤ x := by unfold x;positivity
  have kp : 1 ≤ (L:ℝ) := by exact_mod_cast l
  have dp : 1 ≤ (depth r:ℝ) := by exact_mod_cast (show 1 ≤ depth r by unfold depth;omega)
  have v : 16*(L:ℝ)*depth r*x ≤ eps r := (w.step h).2
  have y := v.trans (eps_le_one r)
  have e : (depth r:ℝ)*x ≤ 1/16 := by
    have a := mul_le_mul_of_nonneg_right kp (mul_nonneg (Nat.cast_nonneg (depth r)) xp)
    linarith only [y,a]
  have s : spread L t ≤ 2*x := exp_linear xp
    (by linarith only [e,mul_le_mul_of_nonneg_right dp xp])
  have z : (depth r:ℝ)*(2*spread L t) ≤ 1/2 := by
    linarith only [e,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (depth r))]
  have u := spread_nonneg L tp
  have f := exp_linear (by positivity) z
  have j := cost_exp (n := depth r) (show 0 ≤ 2*spread L t by positivity)
  have m : drift L r t ≤ 8*depth r*x := by
    unfold drift
    linarith only [f,j,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (depth r))]
  linarith only [v,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg L)]

end Growth.ScalarGrid.Multiscale

end
