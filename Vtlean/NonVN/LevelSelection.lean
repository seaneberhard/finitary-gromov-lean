import Vtlean.NonVN.GeometricCap
import Vtlean.NonVN.Band

/-!
# Selecting a stable geometric time using a test at a longer time
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {C x V : ℝ} {k : ℕ}

/-- Geometric smoothing times, including the final comparison time. -/
def smoothing (x : ℝ) (k i : ℕ) := exp (x/2 - i*x/(4*k))
def horizon (x : ℝ) := ⌊exp x⌋₊ + 1

theorem horizon_bound (x : ℝ) : exp x ≤ (horizon x:ℝ) := by
  unfold horizon
  rw [Nat.cast_succ]
  exact (Nat.lt_floor_add_one _).le

theorem smoothing_eq (x : ℝ) (j : Fin k) :
    smoothing x k j.val = spreadTime (scale x j) (factor x k) := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  unfold smoothing spreadTime scale factor exponent
  rw [←exp_nat_mul,←exp_add,←exp_nat_mul]
  push_cast
  congr 1
  field_simp
  ring

theorem smoothing_next (x : ℝ) (j : Fin k) :
    smoothing x k (j.val+1) = spreadTime (scale x j) (factor x k)/factor x k^13 := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  rw [←smoothing_eq]
  unfold smoothing factor
  rw [←exp_nat_mul,←exp_sub]
  push_cast
  congr 1
  field_simp
  ring

namespace Regime
variable (h : Regime C x V k)
include h

theorem factor_time : factor x k ^ 2 ≤ exp (x/20) := by
  have he : x/(52*k) ≤ x/52 :=
    div_le_div_of_nonneg_left h.xpos.le (by norm_num) (by linarith [h.k_one])
  rw [factor,←exp_nat_mul,exp_le_exp]
  push_cast
  linarith [h.xpos]

theorem control : 1000000*(V/x) ≤ factor x k := by
  exact le_trans (by linarith [h.d_le]) (h.v_le.trans h.factor_base)

theorem test_size {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 10*V) :
    1000000*(V/x)*r ≤ exp (3/5*x) := by
  have hp := h.xpos
  have hv := h.vpos
  calc
    _ ≤ factor x k ^ 2 := by
      rw [sq]
      exact mul_le_mul h.control
        (h.size hr) (by positivity) (exp_pos _).le
    _ ≤ _ := h.factor_time.trans (exp_le_exp.mpr (by linarith))

theorem drift {e : ℝ} (he : e ≤ exp (-(7/10)*x)) :
    8*exp (13/20*x)*e ≤ 1/(1000000*(V/x)) := by
  have hp := h.xpos
  have hv := h.vpos
  calc
    _ ≤ 8*exp (13/20*x)*exp (-(7/10)*x) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 8/exp (x/20) := by
      rw [mul_assoc,←exp_add,show 13/20*x + -(7/10)*x = -(x/20) by ring,
        exp_neg,←div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      apply le_trans _ h.factor_time
      rw [sq]
      exact mul_le_mul (by linarith [h.factor_big]) h.control (by positivity) (exp_pos _).le

theorem smooth_lower {i : ℕ} (hi : i ≤ k) : 2 ≤ smoothing x k i := by
  have hk : (0:ℝ) < k := by linarith [h.k_one]
  have hh : (i:ℝ)*x/(4*k) ≤ x/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ k) h.xpos.le]
  unfold smoothing
  exact le_trans (by linarith [h.x_big]) (Real.add_one_le_exp _)

theorem smooth_upper (i : ℕ) : smoothing x k i ≤ exp (3/5*x) := by
  have hp := h.xpos
  unfold smoothing
  rw [exp_le_exp]
  linarith [show 0 ≤ (i:ℝ)*x/(4*k) by positivity]

theorem select_level (l : ℕ → ℝ) (hl : 1/(10000*(V/x)) ≤ l 0) (hu : l k ≤ 1) :
    ∃ j : Fin k, l (j.val+1) ≤ 4*l j.val := by
  have hd : 0 < V/x := by linarith [h.d1]
  have h0 : 0 < l 0 := lt_of_lt_of_le (by positivity) hl
  have he : exp 1 ≤ 4 := by
    have hx : 1/2 ≤ (exp (1/2))⁻¹ := by
      rw [←exp_neg]
      linarith [Real.add_one_le_exp (-(1/2))]
    rw [←one_div,le_div_iff₀ (exp_pos _)] at hx
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  by_contra! hs
  have hb (i : ℕ) (hi : i ≤ k) : exp i*l 0 ≤ l i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hm := ih (by omega)
      have hp : 0 ≤ l i := le_trans (by positivity) hm
      rw [Nat.cast_succ,exp_add,mul_right_comm]
      exact (mul_le_mul hm he (exp_pos _).le hp).trans (by
        rw [mul_comm]
        exact (hs ⟨i,hi⟩).le)
  have hkd : C*(V/x) ≤ exp k := by
    have hc := h.cpos
    exact (Real.log_le_iff_le_exp (by positivity)).mp h.k_log
  have hh := (mul_le_mul hkd hl (by positivity) (exp_pos _).le).trans ((hb k le_rfl).trans hu)
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hh
  nlinarith [h.c_big,h.d1]

end Regime

namespace Rotation
variable (a : Rotation G E)

structure Stable (S : Finset G) (v : E) (q : E → ℝ) (ρ F d : ℝ) : Prop where
  finite : FiniteEnergy q
  residual : ∀ z, spreadTime ρ F*q z ≤ a.energy S v z + (spreadTime ρ F-1)*a.rotate S q z
  lower : 1/(10000*d) ≤ level q
  big : 2 ≤ spreadTime ρ F
  error : ∀ n < lastTime ρ F,
    avg S (fun s => ‖a.jump S v n s-a.delta v s‖^2) ≤ level q/64
  cap : ∀ m ≤ lastTime ρ F, firstCut ρ F < m →
    a.Cap S v m (64*m*level q) ∧ a.Cap S v (m-1) (64*m*level q)

theorem stable_time (h : Marking S) (hr : Regime C x V k) (hvol : volume S (exp x) ≤ V)
    (hcard : (S.card:ℝ) ≤ 10*V) (v : E) (hen : avg S (fun t => ‖a.delta v t‖^2) = 1)
    (hsmall : ‖v-a.step S v‖^2 ≤ exp (-(7/10)*x)) :
    ∃ (j : Fin k) (q : E → ℝ), a.Stable S v q (scale x j) (factor x k) (V/x) := by
  let q := fun i => a.geometric S v (smoothing x k i) (horizon x)
  let L := fun i => level (q i)
  let η := 1/(1000000*(V/x))
  have hx := hr.xpos
  have hd : 0 < V/x := by linarith [hr.d1]
  have hη : 0 ≤ η := by unfold η; positivity
  have hu := hr.drift hsmall
  have hh : exp (13/20*x) ≤ (horizon x:ℝ) :=
    (exp_le_exp.mpr (by linarith : 13/20*x ≤ x)).trans (horizon_bound _)
  have ht (i : ℕ) (hi : i ≤ k) : 1 ≤ smoothing x k i := by linarith [hr.smooth_lower hi]
  have hf (i : ℕ) (hi : i ≤ k) : FiniteEnergy (q i) :=
    a.finite_geometric h v hen.le (ht _ hi) _
  have hb (i : ℕ) (hi : i ≤ k) : 1/(10000*(V/x)) ≤ L i := by
    apply a.test_lower h (by linarith [hr.x_big]) hr.d1 _ v hen hu
      (hr.test_size (Nat.cast_nonneg _) hcard) (ht i hi) (hr.smooth_upper i) hh
    rw [div_mul_cancel₀ _ hx.ne']
    exact hvol
  obtain ⟨j,hj⟩ := hr.select_level L (hb 0 (Nat.zero_le _)) (hf k le_rfl).level_one
  have hj' : j.val+1 ≤ k := j.isLt
  have htimes := hr.times j
  have hlast : (lastTime (scale x j) (factor x k):ℝ) ≤ exp (13/20*x) := by
    have hle := htimes.upper
    refine le_trans ?_ ((good_scale_time j hx.le).trans (exp_le_exp.mpr (by linarith)))
    calc
      _ ≤ factor x k ^ 2*(lastTime (scale x j) (factor x k):ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ htimes.F_one)
      _ ≤ _ := hle.trans (by
        unfold spreadTime
        rw [mul_pow]
        exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ htimes.F_one)))
  have he (n : ℕ) (hn : n < lastTime (scale x j) (factor x k)) :
      avg S (fun s => ‖a.jump S v n s-a.delta v s‖^2) ≤ η := by
    apply (a.jump_error h v n).trans
    apply le_trans _ hu
    have hn' : (n:ℝ)+1 ≤ exp (13/20*x) := le_trans (by exact_mod_cast hn) hlast
    gcongr
  have hη' : η ≤ L j.val/64 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (hb _ j.isLt.le) (by norm_num))
    unfold η
    have hv := hr.vpos
    field_simp
    norm_num
  refine ⟨j,q j.val,hf _ j.isLt.le,?_,hb _ j.isLt.le,?_,fun n hn => (he n hn).trans hη',?_⟩
  · rw [←smoothing_eq]
    exact a.geometric_residual S v (ht _ j.isLt.le) _
  · rw [←smoothing_eq]
    exact hr.smooth_lower j.isLt.le
  · intro m hm hm'
    have ht' : smoothing x k (j.val+1) ≤ (m:ℝ) := by
      rw [smoothing_next]
      exact htimes.lower_cut hm'
    have hcap (p : ℕ) (hp : p ≤ m) : a.Cap S v p (64*m*L j.val) := by
      have hp' : p ≤ horizon x := Nat.cast_le.mp
        ((Nat.cast_le.mpr (hp.trans hm)).trans (hlast.trans hh))
      have hn : 0 ≤ L j.val := (hf _ j.isLt.le).level_pos
      refine a.cap_geometric h v (ht _ hj') hp' (hf _ hj').level_pos hη
        (hf _ hj').at_level (fun i hi => he i (hi.trans_le (hp.trans hm)))
        (Nat.cast_le.mpr hp) ht' ?_
      change (m:ℝ)*(4*L (j.val+1)+2*η) ≤ _
      rw [mul_comm 64, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    exact ⟨hcap _ le_rfl,hcap _ (by omega)⟩

end Rotation

end Vtlean.NonVN
