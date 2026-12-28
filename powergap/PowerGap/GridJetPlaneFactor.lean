/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Positive cardinal polynomials on a finite set on the circle. The basic factor has three terms. -/

@[expose] public noncomputable section
open Finset Polynomial
namespace Growth.ScalarGrid.Farey

variable {T m : ℕ}

variable {P Q : ℝ[X]} {r : ℝ} {z : ℂ}

def Nonneg (P : ℝ[X]) := ∀ i, 0 ≤ P.coeff i

structure Probability (P : ℝ[X]) : Prop where
  pos : Nonneg P
  total : P.eval 1 = 1

def atPoint (P : ℝ[X]) (z : ℂ) := P.eval₂ Complex.ofRealHom z

theorem Nonneg.const (h : 0 ≤ r) : Nonneg (C r) := by
  intro i
  rw [coeff_C]
  split <;> simp [h]

theorem Nonneg.powX (m : ℕ) : Nonneg (X^m) := by
  intro i
  rw [coeff_X_pow]
  split <;> norm_num

theorem Nonneg.add (hp : Nonneg P) (hq : Nonneg Q) : Nonneg (P+Q) := by
  intro i
  rw [coeff_add]
  exact add_nonneg (hp i) (hq i)

theorem Nonneg.mul (hp : Nonneg P) (hq : Nonneg Q) : Nonneg (P*Q) := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg (fun _ _ => mul_nonneg (hp _) (hq _))

theorem Probability.one : Probability 1 := by
  have k : Nonneg (C 1) := Nonneg.const (by norm_num)
  exact ⟨by simpa using k, by simp⟩

theorem Probability.mul (hp : Probability P) (hq : Probability Q) :
    Probability (P*Q) :=
  ⟨hp.pos.mul hq.pos, by rw [eval_mul,hp.total,hq.total,one_mul]⟩

theorem atPoint_mul (P Q : ℝ[X]) (z : ℂ) :
    atPoint (P*Q) z = atPoint P z * atPoint Q z := eval₂_mul _ _

theorem Probability.at_one (hp : Probability P) : atPoint P 1 = 1 := by
  rw [atPoint,eval₂_at_one,hp.total,map_one]

def factor (m : ℕ) (r : ℝ) : ℝ[X] :=
  C (2+r)⁻¹ * (C 1+C r*X^m+X^m*X^m)

theorem factor_probability (m : ℕ) (u : 0 ≤ r) : Probability (factor m r) := by
  have a : 0 < 2+r := by linarith only [u]
  have hp := Nonneg.const (inv_nonneg.mpr a.le)
  refine ⟨hp.mul (((Nonneg.const zero_le_one).add
    ((Nonneg.const u).mul (Nonneg.powX m))).add ((Nonneg.powX m).mul (Nonneg.powX m))),?_⟩
  simp only [factor,eval_mul,eval_add,eval_C,eval_pow,eval_X,one_pow,mul_one]
  rw [show 1+r+1 = 2+r by ring,inv_mul_cancel₀ a.ne']

theorem factor_degree (m : ℕ) (r : ℝ) : (factor m r).natDegree ≤ 2*m := by
  have h : (C r*X^m).natDegree ≤ m := by
    refine le_trans natDegree_mul_le ?_
    rw [natDegree_C,natDegree_X_pow,zero_add]
  have k : (X^m*X^m : ℝ[X]).natDegree ≤ 2*m := by
    refine le_trans natDegree_mul_le ?_
    rw [natDegree_X_pow,two_mul]
  unfold factor
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_C,zero_add]
  refine le_trans (natDegree_add_le _ _) (max_le ?_ k)
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · rw [natDegree_C]; exact Nat.zero_le _
  · omega

theorem quadratic_zero (w : ℂ) (unit : ‖w‖ = 1) :
    1 + ((-2*w.re : ℝ) : ℂ)*w+w*w = 0 := by
  have m := Complex.mul_conj w
  rw [Complex.normSq_eq_norm_sq,unit,one_pow,Complex.ofReal_one] at m
  have a : ((-2*w.re : ℝ) : ℂ) = -(w + starRingEnd ℂ w) := by
    rw [Complex.add_conj,neg_mul,Complex.ofReal_neg]
  rw [a]
  calc
    _ = 1-w*starRingEnd ℂ w := by ring
    _ = 0 := by rw [m,sub_self]

theorem factor_zero (m : ℕ) (unit : ‖z‖ = 1) :
    atPoint (factor m (-2*(z^m).re)) z = 0 := by
  have hx := quadratic_zero (z^m) (by rw [norm_pow,unit,one_pow])
  simp only [factor,atPoint,eval₂_mul,eval₂_add,eval₂_C,eval₂_X_pow,eval₂_one,map_one]
  change _ * (1 + ((-2*(z^m).re : ℝ) : ℂ)*z^m+z^m*z^m) = 0
  rw [hx,mul_zero]

end Growth.ScalarGrid.Farey

end

/-! A positive annihilator at a prescribed nonzero angle, with a reciprocal degree bound. -/

@[expose] public noncomputable section
open Finset Polynomial
namespace Growth.ScalarGrid.Farey

variable {T m : ℕ}

variable {x y : ℝ}

def turn (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)

theorem turn_unit (x : ℝ) : ‖turn x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  unfold turn
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem turn_sub (x y : ℝ) : turn (x-y) = turn x / turn y := by
  unfold turn
  rw [mul_sub,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

theorem turn_int (n : ℤ) : turn n = 1 := by
  unfold turn
  rw [Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show 2*(Real.pi:ℂ)*n*Complex.I = n*(2*(Real.pi:ℂ)*Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem turn_pow (x : ℝ) (m : ℕ) : (turn x)^m = turn (m*x) := by
  induction m with
  | zero => simp [turn]
  | succ m ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,turn_add]

theorem quarter (h : 0 < x) (cap : x ≤ 1/2) :
    ∃ m : ℕ, 1/4 ≤ m*x ∧ m*x ≤ 3/4 ∧ (m:ℝ) ≤ 1/x := by
  let m := ⌈(1/4)/x⌉₊
  have a : (1/4)/x ≤ m := Nat.le_ceil _
  have c : (m:ℝ) < (1/4)/x+1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num) h.le)
  have t : ((m:ℝ)-1)*x < 1/4 :=
    (lt_div_iff₀ h).mp (by linarith only [c])
  refine ⟨m,(div_le_iff₀ h).mp a,?_,(le_div_iff₀ h).mpr ?_⟩
  all_goals linarith only [cap,t]

theorem nonpositive (lo : 1/4 ≤ |x|) (hi : |x| ≤ 3/4) : (turn x).re ≤ 0 := by
  rw [turn, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs,abs_mul,
    abs_of_pos (show 0 < 2 * Real.pi by linarith only [Real.pi_pos])]
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le]
  · linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]

theorem turn_factor (h : 0 < |x|) (cap : |x| ≤ 1/2) :
    ∃ P : ℝ[X], Probability P ∧ (P.natDegree:ℝ) ≤ 2/|x| ∧ atPoint P (turn x) = 0 := by
  obtain ⟨m,a,c,d⟩ := quarter h cap
  have j : |(m:ℝ)*x| = m*|x| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
  have hm : ((turn x)^m).re ≤ 0 := by
    rw [turn_pow]
    exact nonpositive (by rw [j];exact a) (by rw [j];exact c)
  refine ⟨_,factor_probability m (show 0 ≤ -2*((turn x)^m).re by linarith only [hm]),
    ?_,factor_zero m (turn_unit x)⟩
  have q : ((factor m (-2*((turn x)^m).re)).natDegree:ℝ) ≤ ↑(2*m) := by
    exact_mod_cast factor_degree m (-2*((turn x)^m).re)
  push_cast at q
  rw [show (2:ℝ)/|x| = 2*(1/|x|) by ring]
  linarith only [q,d]

end Growth.ScalarGrid.Farey

end

/-! Summing the degrees over signed, separated turns on either side of the origin. -/

@[expose] public noncomputable section
open Finset Polynomial
namespace Growth.ScalarGrid.Farey

variable {ι : Type} {S : Finset ι} {f : ι → ℝ}

def H (m : ℕ) := ∑ i ∈ range m, (1:ℝ) / (i+1)

theorem H_succ (m : ℕ) : H (m+1) = H m + 1 / ((m:ℝ)+1) := sum_range_succ _ _

theorem H_mono : Monotone H := by
  intro j k le
  exact sum_le_sum_of_subset_of_nonneg (range_mono le) (by intros; positivity)

structure Spaced (S : Finset ι) (f : ι → ℝ) : Prop where
  first : ∀ i ∈ S, 1 ≤ f i
  gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i-f j|

theorem Spaced.sub (d : Spaced S f) (A : Finset ι) (h : A ⊆ S) : Spaced A f :=
  ⟨fun i a => d.first i (h a),fun i a j b => d.gap i (h a) j (h b)⟩

theorem reciprocal_aux (f : ι → ℝ) (n : ℕ) :
    ∀ S : Finset ι, S.card = n → Spaced S f →
      (∀ M, 0 ≤ M → (∀ i ∈ S, f i ≤ M) → (n:ℝ) ≤ M) ∧
      (∑ i ∈ S, 1 / f i) ≤ H n := by
  classical
  induction n with
  | zero =>
    intro S hs _
    rw [card_eq_zero.mp hs]
    simp [H]
  | succ n ih =>
    intro S hs d
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image f (card_pos.mp (by omega))
    have a := d.first i hi
    have er : (S.erase i).card = n := by rw [card_erase_of_mem hi,hs];omega
    obtain ⟨m,w⟩ := ih (S.erase i) er (d.sub _ (erase_subset _ _))
    have cap : (n:ℝ) ≤ f i-1 := by
      apply m _ (by linarith only [a])
      intro j h
      obtain ⟨neq,hj⟩ := mem_erase.mp h
      have g := d.gap i hi j hj neq.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (hmax _ hj))] at g
      linarith only [g]
    constructor
    · intro M _ v
      push_cast
      linarith only [cap,v i hi]
    · rw [H_succ,← sum_erase_add S (fun j => 1/f j) hi]
      exact add_le_add w (one_div_le_one_div_of_le (by positivity) (by linarith only [cap]))

theorem reciprocal (d : Spaced S f) : (∑ i ∈ S, 1 / f i) ≤ H S.card :=
  (reciprocal_aux f S.card S rfl d).2

theorem signed_total (lo : ∀ i ∈ S, 1 ≤ |f i|)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i-f j|) :
    (∑ i ∈ S, 1 / |f i|) ≤ 2*H S.card := by
  let A := S.filter fun i => 0 ≤ f i
  let B := S.filter fun i => ¬ 0 ≤ f i
  have sa := filter_subset (fun i => 0 ≤ f i) S
  have sb := filter_subset (fun i => ¬ 0 ≤ f i) S
  have da : Spaced A (fun i => |f i|) := by
    refine ⟨fun i h => lo i (sa h),?_⟩
    intro i hi j hj ne
    rw [abs_of_nonneg (mem_filter.mp hi).2,abs_of_nonneg (mem_filter.mp hj).2]
    exact sep _ (sa hi) _ (sa hj) ne
  have db : Spaced B (fun i => |f i|) := by
    refine ⟨fun i h => lo i (sb h),?_⟩
    intro i hi j hj ne
    rw [abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2),
      abs_of_neg (lt_of_not_ge (mem_filter.mp hj).2),neg_sub_neg]
    exact sep _ (sb hj) _ (sb hi) ne.symm
  have a := (reciprocal da).trans (H_mono (card_le_card sa))
  have b := (reciprocal db).trans (H_mono (card_le_card sb))
  rw [two_mul,← sum_filter_add_sum_filter_not S (fun i => 0 ≤ f i)]
  exact add_le_add a b

end Growth.ScalarGrid.Farey

end

/-! Canonical rational turns and separation after translating by a pivot on the circle. -/

@[expose] public noncomputable section
open Finset Polynomial
namespace Growth.ScalarGrid.Farey

variable {T m : ℕ}

variable {x y w : ℝ}

def grid (T : ℕ) : Finset ℝ :=
  (range T).biUnion fun n => (range (n+1)).image (fun j : ℕ => (j:ℝ)/(n+1))

theorem grid_card (T : ℕ) : (grid T).card ≤ T*T := by
  unfold grid
  refine (card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _n ∈ range T, T := by
      apply sum_le_sum
      intro n hn
      apply card_image_le.trans
      rw [card_range]
      exact mem_range.mp hn
    _ = _ := by simp

theorem denom (h : x ∈ grid T) :
    ∃ a b : ℕ, 0 < b ∧ b ≤ T ∧ a < b ∧ x = (a:ℝ)/b := by
  obtain ⟨n,hn,j⟩ := mem_biUnion.mp h
  obtain ⟨a,ha,eq⟩ := mem_image.mp j
  exact ⟨a,n+1,by omega,mem_range.mp hn,mem_range.mp ha,by push_cast;exact eq.symm⟩

theorem in_grid {a b : ℕ} (h : a < b) (top : b ≤ T) : (a:ℝ)/b ∈ grid T := by
  cases b with
  | zero => omega
  | succ n =>
    refine mem_biUnion.mpr ⟨n,mem_range.mpr top,mem_image.mpr ⟨a,mem_range.mpr h,?_⟩⟩
    push_cast
    rfl

theorem turn_bounds (h : x ∈ grid T) : 0 ≤ x ∧ x < 1 := by
  obtain ⟨a,b,bp,_,lt,rfl⟩ := denom h
  have ab : (a:ℝ) < b := by exact_mod_cast lt
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr ab⟩

theorem not_period (h : x ∈ grid T) (k : y ∈ grid T) (ne : x ≠ y) (j : ℤ) :
    x-y-(j:ℝ) ≠ 0 := by
  obtain ⟨a,b⟩ := turn_bounds h
  obtain ⟨c,d⟩ := turn_bounds k
  intro eq
  have j0 : j ≠ 0 := fun u => by rw [u,Int.cast_zero] at eq;exact ne (by linarith only [eq])
  have e : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs j0
  rcases le_total (0:ℝ) (j:ℝ) with lo|lo
  · rw [abs_of_nonneg lo] at e
    linarith only [e,eq,b,c]
  · rw [abs_of_nonpos lo] at e
    linarith only [e,eq,a,d]

theorem farey_gap (h : x ∈ grid T) (k : y ∈ grid T) (ne : x ≠ y) (j : ℤ) :
    1 ≤ (T:ℝ)^2*|x-y-(j:ℝ)| := by
  have mp := not_period h k ne j
  obtain ⟨a,b,bp,bt,_,eqx⟩ := denom h
  obtain ⟨c,d,dp,dt,_,eqy⟩ := denom k
  let z : ℤ := (a:ℤ)*d-(c:ℤ)*b-j*b*d
  have expr : (z:ℝ) = (b:ℝ)*d*(x-y-(j:ℝ)) := by
    unfold z
    rw [eqx,eqy]
    push_cast
    have hb : (b:ℝ) ≠ 0 := by positivity
    have hd : (d:ℝ) ≠ 0 := by positivity
    field_simp
  have nz : z ≠ 0 := by
    have r : (z:ℝ) ≠ 0 := by rw [expr];exact mul_ne_zero (by positivity) mp
    exact fun eq => r (by rw [eq,Int.cast_zero])
  have e : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs nz
  rw [expr,abs_mul,abs_of_pos (show 0 < (b:ℝ)*d by positivity)] at e
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [sq]
  exact_mod_cast Nat.mul_le_mul bt dt

def centered (x w : ℝ) := x-w-(⌊x-w+1/2⌋ : ℤ)

theorem centered_eval (x w : ℝ) :
    turn (centered x w) = turn x / turn w := by
  rw [centered,turn_sub,turn_int,div_one,turn_sub]

theorem centered_bound (x w : ℝ) : |centered x w| ≤ 1/2 := by
  unfold centered
  refine abs_le.mpr ⟨?_,?_⟩ <;>
    linarith only [Int.floor_le (x-w+1/2),Int.lt_floor_add_one (x-w+1/2)]

theorem centered_gap (h : x ∈ grid T) (k : y ∈ grid T) (ne : x ≠ y) (w : ℝ) :
    1 ≤ (T:ℝ)^2*|centered x w-centered y w| := by
  have d := farey_gap h k ne (⌊x-w+1/2⌋-⌊y-w+1/2⌋)
  rw [Int.cast_sub] at d
  unfold centered
  rwa [show x-w-↑⌊x-w+1/2⌋-(y-w-↑⌊y-w+1/2⌋) =
     x-y-(↑⌊x-w+1/2⌋-↑⌊y-w+1/2⌋) by ring]

end Growth.ScalarGrid.Farey

end

/-! Cardinal interpolation at a rational turn with nonnegative coefficients after rotation. -/

@[expose] public noncomputable section
open Finset Polynomial
namespace Growth.ScalarGrid.Farey

variable {T m : ℕ}

variable {x w : ℝ}

theorem H_log {n : ℕ} (pos : 0 < n) : H n ≤ 1 + Real.log n := by
  induction n, pos using Nat.le_induction with
  | base => simp [H]
  | succ n hn ih =>
    have npos : 0 < (n:ℝ) := by exact_mod_cast hn
    have den : 0 < (n:ℝ)+1 := by positivity
    have r := Real.log_le_sub_one_of_pos (div_pos npos den)
    rw [Real.log_div npos.ne' den.ne'] at r
    have a : (n:ℝ)/(n+1)-1 = -(1/(n+1:ℝ)) := by field_simp;ring
    rw [a] at r
    rw [H_succ,Nat.cast_succ]
    linarith only [ih,r]

theorem annihilate (S : Finset ℝ) (w : ℝ)
    (nonzero : ∀ x ∈ S, centered x w ≠ 0) :
    ∃ P : ℝ[X], Probability P ∧
      (P.natDegree:ℝ) ≤ (∑ x ∈ S, 2 / |centered x w|) ∧
      ∀ x ∈ S, atPoint P (turn x/turn w) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,Probability.one,by simp,by simp⟩
  | @insert x S h ih =>
    obtain ⟨P,p,u,hp⟩ := ih (fun _ k => nonzero _ (mem_insert_of_mem k))
    obtain ⟨Q,q,v,hq⟩ := turn_factor
      (abs_pos.mpr (nonzero x (mem_insert_self _ _))) (centered_bound x w)
    rw [centered_eval] at hq
    refine ⟨Q*P,q.mul p,?_,?_⟩
    · rw [sum_insert h]
      have d : ((Q*P).natDegree:ℝ) ≤ (Q.natDegree:ℝ)+P.natDegree := by
        exact_mod_cast (natDegree_mul_le (p:=Q) (q:=P))
      exact d.trans (add_le_add v u)
    · intro y hy
      rw [atPoint_mul]
      rcases mem_insert.mp hy with rfl|r
      · rw [hq,zero_mul]
      · rw [hp _ r,mul_zero]

theorem total_degrees (hw : w ∈ grid T) :
    (∑ x ∈ (grid T).erase w, 2 / |centered x w|) ≤
       4*(T:ℝ)^2 * (1+Real.log ((T:ℝ)^2)) := by
  let S := (grid T).erase w
  let f := fun x => (T:ℝ)^2 * centered x w
  obtain ⟨_,n,hn,t,_,_⟩ := denom hw
  have tp : 0 < T := hn.trans_le t
  have ht : 0 < (T:ℝ)^2 := by positivity
  have lo : ∀ x ∈ S, 1 ≤ |f x| := by
    intro x hx
    obtain ⟨ne,r⟩ := mem_erase.mp hx
    rw [show f x = (T:ℝ)^2 * centered x w from rfl,abs_mul,abs_of_pos ht]
    exact farey_gap r hw ne _
  have sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |f x-f y| := by
    intro x hx y hy neq
    unfold f
    rw [← mul_sub,abs_mul,abs_of_pos ht]
    exact centered_gap (mem_erase.mp hx).2 (mem_erase.mp hy).2 neq w
  have count : S.card ≤ T*T := (card_le_card (erase_subset _ _)).trans (grid_card T)
  have bound := (H_mono count).trans (H_log (Nat.mul_pos tp tp))
  rw [Nat.cast_mul,← sq] at bound
  calc
    _ = (2*(T:ℝ)^2) * (∑ x ∈ S, 1 / |f x|) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro x hx
      unfold f
      rw [abs_mul,abs_of_pos ht,← div_div]
      rw [← mul_div_assoc]
      congr 1
      field_simp
    _ ≤ 2*(T:ℝ)^2 * (2*(1+Real.log ((T:ℝ)^2))) :=
      mul_le_mul_of_nonneg_left
        ((signed_total lo sep).trans (mul_le_mul_of_nonneg_left bound (by norm_num)))
        (by positivity)
    _ = _ := by ring

/-- A shifted polynomial at any root of order at most T. No inverse matrix is used.
The coefficient sum at the pivot is exactly one and all coefficients are nonnegative. -/
theorem cardinal_polynomial (hw : w ∈ grid T) :
    ∃ P : ℝ[X], Probability P ∧
      (P.natDegree:ℝ) ≤ 4*(T:ℝ)^2 * (1+Real.log ((T:ℝ)^2)) ∧
      atPoint P (turn w / turn w) = 1 ∧
      ∀ x ∈ grid T, x ≠ w → atPoint P (turn x / turn w) = 0 := by
  have a : ∀ x ∈ (grid T).erase w, centered x w ≠ 0 := by
    intro x hx
    obtain ⟨ne,r⟩ := mem_erase.mp hx
    exact not_period r hw ne _
  obtain ⟨P,p,u,r⟩ := annihilate _ _ a
  have nz : turn w ≠ 0 := Complex.exp_ne_zero _
  exact ⟨P,p,u.trans (total_degrees hw),by rw [div_self nz,p.at_one],
    fun x h ne => r x (mem_erase.mpr ⟨ne,h⟩)⟩

end Growth.ScalarGrid.Farey

end
