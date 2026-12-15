import Vtlean.NonVN.Rotation

/-!
# Conditional mean and covariance of an orbit

The right walk from x has the mean obtained by translating the mean at
identity. Its covariance, tested in any direction, is given by the
explicit recurrence below.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking Info
variable {S : Finset G} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Rotation
variable (a : Rotation G E) (h : Marking S) {x : G} {r R : ℝ}

def state (v : E) (x : G) := a.act x v

/-- Directional covariance, defined by the first-letter recursion. -/
def cov (S : Finset G) (v : E) : ℕ → E → ℝ
  | 0, _ => 0
  | n+1, z => avg S (fun t => cov S v n (a.act t⁻¹ z) + ⟪z,a.jump S v n t⟫^2)

theorem first_mean (A : Finset G) (f : G → E) (n : ℕ) (x : G) :
    mean A (h.prob (n+1) x) f = ∑ t ∈ S, uniform S t • mean A (h.prob n (x*t)) f := by
  simp only [mean,h.first_step,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem first_moment (A : Finset G) (f : G → E) (n : ℕ) (x : G) (y z : E) :
    moment A (h.prob (n+1) x) f y z =
      avg S (fun t => moment A (h.prob n (x*t)) f y z) := by
  simp only [moment,h.first_step,Finset.sum_mul,avg,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]

theorem state_mean (v : E) (n : ℕ) (hr : 0 ≤ r)
    (hx : x ∈ ball S r) (hR : r+n ≤ R) :
    mean (ball S R) (h.prob n x) (a.state v) = a.act x (((a.step S)^n) v) := by
  classical
  induction n generalizing x r with
  | zero =>
    have hxr : x ∈ ball S R := ball_mono (by simpa using hR : r ≤ R) hx
    have hz : ∀ y, h.prob 0 x y = if y=x then 1 else 0 := by
      intro y
      change ((PMF.pure x) y).toReal = _
      rw [PMF.pure_apply]
      split <;> simp
    simp [mean,hz,ite_smul,hxr,state]
  | succ n ih =>
    rw [first_mean h,pow_succ',mul_apply_eq_comp,a.step_apply,map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [ih (by positivity : 0 ≤ r+1) (mem_ball_mul hr zero_le_one hx (subset_ball le_rfl ht))
      (by rw [Nat.cast_succ] at hR; linarith),map_mul,mul_apply_eq_comp,map_smul]

theorem state_shift (v : E) (n : ℕ) (hr : 0 ≤ r) (hx : x ∈ ball S r)
    (hR : r+(n+1:ℕ) ≤ R) {t : G} (ht : t ∈ S) :
    mean (ball S R) (h.prob n (x*t)) (a.state v) -
      mean (ball S R) (h.prob (n+1) x) (a.state v) = a.act x (a.jump S v n t) := by
  rw [a.state_mean h v (n+1) hr hx hR,
    a.state_mean h v n (by positivity : 0 ≤ r+1)
      (mem_ball_mul hr zero_le_one hx (subset_ball le_rfl ht)) (by rw [Nat.cast_succ] at hR; linarith),
    map_mul, mul_apply_eq_comp, jump, map_sub]

theorem state_cov (v : E) (n : ℕ) (z : E) (hr : 0 ≤ r)
    (hx : x ∈ ball S r) (hR : r+n ≤ R) :
    moment (ball S R) (h.prob n x) (a.state v)
      (mean (ball S R) (h.prob n x) (a.state v)) z = a.cov S v n (a.act x⁻¹ z) := by
  classical
  induction n generalizing x r with
  | zero =>
    have hz : ∀ y, h.prob 0 x y = if y=x then 1 else 0 := by
      intro y
      change ((PMF.pure x) y).toReal = _
      rw [PMF.pure_apply]
      split <;> simp
    rw [a.state_mean h v 0 hr hx hR]
    simp [moment,hz,ite_mul,state,cov]
  | succ n ih =>
    rw [first_moment h,cov]
    unfold avg
    refine Finset.sum_congr rfl fun t ht => ?_
    have hxt := mem_ball_mul hr zero_le_one hx (subset_ball le_rfl ht)
    have hlen : r+1+n ≤ R := by rw [Nat.cast_succ] at hR; linarith
    have hm : Law (ball S R) (h.prob n (x*t)) :=
      pmf_law (h.walk_support (by positivity) hxt hlen)
    dsimp only
    rw [moment_shift hm, ih (by positivity) hxt hlen, a.state_shift h v n hr hx hR ht,
      a.pair, mul_inv_rev, map_mul,mul_apply_eq_comp]

def Cap (S : Finset G) (v : E) (n : ℕ) (V : ℝ) : Prop :=
  ∀ z, a.cov S v n z ≤ V * ‖z‖^2

theorem state_variance (v : E) (n : ℕ) {V : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ ball S r) (hR : r+n ≤ R) (hcap : a.Cap S v n V) :
    Variance (ball S R) (h.prob n x) (a.state v) V := by
  intro z
  rw [a.state_cov h v n z hr hx hR]
  simpa only [a.preserves] using hcap (a.act x⁻¹ z)

omit [Group G] in
theorem project_mean {A : Finset G} {q : G → ℝ} (hq : Law A q)
    (P : E →L[ℝ] E) (v : E) (f : G → E) :
    mean A q (fun x => P (f x-v)) = P (mean A q f-v) := by
  rw [mean,←show ∑ x ∈ A, q x • (f x-v) = mean A q f-v by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hq.mass,one_smul,mean]]
  simp only [map_sum,map_smul]

theorem projected_shift (v : E) (P : E →L[ℝ] E) (n : ℕ) (hr : 0 ≤ r)
    (hx : x ∈ ball S r) (hR : r+(n+1:ℕ) ≤ R) {t : G} (ht : t ∈ S) :
    mean (ball S R) (h.prob n (x*t)) (fun g => P (a.delta v g)) -
      mean (ball S R) (h.prob (n+1) x) (fun g => P (a.delta v g)) =
      P (a.act x (a.jump S v n t)) := by
  have hxt := mem_ball_mul hr zero_le_one hx (subset_ball le_rfl ht)
  have hlen : r+1+n ≤ R := by rw [Nat.cast_succ] at hR; linarith
  have h₁ : Law (ball S R) (h.prob n (x*t)) := pmf_law (h.walk_support (by positivity) hxt hlen)
  have h₂ : Law (ball S R) (h.prob (n+1) x) := pmf_law (h.walk_support hr hx hR)
  rw [show (fun g => P (a.delta v g)) = (fun g => P (a.state v g-v)) by rfl]
  rw [project_mean h₁ P v (a.state v),project_mean h₂ P v (a.state v),←map_sub,
    sub_sub_sub_cancel_right,a.state_shift h v n hr hx hR ht]

omit [Group G] in
theorem project_variance [CompleteSpace E] {A : Finset G} {q : G → ℝ} {V : ℝ}
    (hq : Law A q) (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) (v : E) (f : G → E)
    (hV : 0 ≤ V) (hv : Variance A q f V) :
    Variance A q (fun x => P (f x-v)) V := by
  intro z
  rw [project_mean hq P v f]
  let y := (ContinuousLinearMap.adjoint P) z
  have hy : ‖y‖ ≤ ‖z‖ := ((ContinuousLinearMap.adjoint P).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hP))
  apply le_trans _ ((hv y).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hy 2) hV))
  apply le_of_eq
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [←map_sub, sub_sub_sub_cancel_right,←ContinuousLinearMap.adjoint_inner_left]

include h

theorem jump_bound (v : E) (n : ℕ) (hen : avg S (fun t => ‖a.delta v t‖^2) ≤ 1)
    {t : G} (ht : t ∈ S) : ‖a.jump S v n t‖^2 ≤ S.card := by
  have hm := le_card_avg (f:=fun t => ‖a.jump S v n t‖^2) h (fun _ _ => sq_nonneg _) ht
  exact hm.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ((a.jump_energy h v n).trans hen))

theorem jump_lower (v : E) (n : ℕ) (hen : avg S (fun t => ‖a.delta v t‖^2) = 1) :
    1/2-8*((n:ℝ)+1)*‖v-a.step S v‖^2 ≤ avg S (fun t => ‖a.jump S v n t‖^2) := by
  have hu : avg S (fun t => ‖a.delta v t‖^2) ≤
      avg S (fun t => 2*‖a.jump S v n t‖^2 + 2*‖a.jump S v n t - a.delta v t‖^2) := by
    refine avg_le fun t _ => ?_
    simpa only [sub_sub_cancel] using squared_triangle (a.jump S v n t) (a.jump S v n t-a.delta v t)
  rw [avg_add,avg_mul,avg_mul,hen] at hu
  linarith [a.jump_error h v n]

/-- A long time with a quantitative information test for *any* upper
bound V on both directional covariances. -/
theorem test_time {x d : ℝ} (hx : 40 ≤ x) (hd : 1 ≤ d)
    (hb : log ((ball S (exp x)).card:ℝ) ≤ d*x) (v : E)
    (hen : avg S (fun t => ‖a.delta v t‖^2) = 1) :
    ∃ n : ℕ, exp (3/5*x) < (n:ℝ)+1 ∧ (n:ℝ)+1 ≤ exp (13/20*x) ∧
      ∀ V : ℝ, 0 ≤ V → a.Cap S v (n+1) V → a.Cap S v n V →
        ((n:ℝ)+1) * (1/2-8*((n:ℝ)+1)*‖v-a.step S v‖^2) ≤
          2*(2*V+S.card)*(40*d) := by
  obtain ⟨n,h₁,h₂,hi⟩ := h.first_letter_time hx hd hb
  refine ⟨n,h₁,h₂,?_⟩
  intro V hV hm hn
  have hr : (n:ℝ)+1 ≤ exp x := h₂.trans (exp_le_exp.mpr (by linarith))
  have hr' : (0:ℝ)+↑(n+1) ≤ exp x := by rw [Nat.cast_succ]; linarith
  have mix : Mixture (ball S (exp x)) S (h.prob (n+1) 1) (uniform S) (h.prob n) := by
    refine ⟨h.law_uniform,fun _ _ => inv_pos.mpr h.card_pos,?_,?_⟩
    · intro t ht
      exact pmf_law (h.walk_support zero_le_one (subset_ball le_rfl ht) (by linarith))
    · intro y _
      simpa only [one_mul] using (h.first_step n 1 y).symm
  have he : ∀ t ∈ S, mean (ball S (exp x)) (h.prob n t) (a.state v) -
      mean (ball S (exp x)) (h.prob (n+1) 1) (a.state v) = a.jump S v n t := by
    intro t ht
    simpa only [one_mul,map_one,one_apply_eq_self] using
      a.state_shift h v n le_rfl (one_ball S 0) hr' ht
  have hu := mix.mean_shift (U:=(S.card:ℝ)) hV
    (a.state_variance h v (n+1) le_rfl (one_ball S 0) hr' hm)
    (fun t ht => a.state_variance h v n zero_le_one (subset_ball le_rfl ht) (by linarith) hn)
    (fun t ht => by rw [he t ht]; exact a.jump_bound h v n hen.le ht)
  have heq : avg S (fun t => ‖a.jump S v n t‖^2) = ∑ t ∈ S, uniform S t *
      ‖mean (ball S (exp x)) (h.prob n t) (a.state v) -
      mean (ball S (exp x)) (h.prob (n+1) 1) (a.state v)‖^2 :=
    Finset.sum_congr rfl fun t ht => by rw [he t ht]
  have hw := (a.jump_lower h v n hen).trans (heq.le.trans hu)
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (n:ℝ)+1)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

end Rotation

end Vtlean.NonVN
