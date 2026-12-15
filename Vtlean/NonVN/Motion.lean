import Vtlean.NonVN.Window

/-!
# Absorbing the commutator errors

Here w is a radius, m is the Milnor count, ρ is the comparison radius,
F is exp(x/(52k)), and the projected step bound is in the original metric.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {w ρ F m t A : ℝ} {k : ℕ} {C x V W : ℝ}

/-- All error terms are estimated relative to 1/(ρ F⁴) = 1/√t. -/
def unitError (ρ F : ℝ) := 1/(ρ*F^4)

def lossBound (w ρ F : ℝ) := w*unitError ρ F

def noise (w m ρ F : ℝ) := 10*(w^2+m)*lossBound w ρ F

def motion (w F : ℝ) := 500*w^4/F^4

structure Room (w m ρ F : ℝ) : Prop where
  large : 2001 ≤ w
  mnonneg : 0 ≤ m
  count : m ≤ w
  enough : 10000*w^4 ≤ F
  scale : F ≤ ρ

theorem Window.room (h : Window C x V W k) (j : Fin k) :
    Room (exp W) (countStep V) (scale x j) (factor x k) := by
  refine ⟨h.w_floor,Nat.cast_nonneg _,h.count_le,?_,h.factor_le_scale j⟩
  have he : 10000 ≤ exp W^2 := by nlinarith [h.w_floor]
  calc
    _ ≤ exp W^2*exp W^4 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = exp W^6 := by ring
    _ ≤ exp W^60 := pow_le_pow_right₀ (by linarith [h.w_floor]) (by norm_num)
    _ ≤ _ := h.power_le_factor

namespace Room
variable (h : Room w m ρ F)
include h

theorem w_one : 1 ≤ w := by linarith [h.large]
theorem w_pos : 0 < w := by linarith [h.large]
theorem F_one : 1 ≤ F := by linarith [one_le_pow₀ h.w_one (n:=4),h.enough]
theorem F_pos : 0 < F := by linarith [h.F_one]
theorem ρ_one : 1 ≤ ρ := h.F_one.trans h.scale
theorem ρ_pos : 0 < ρ := h.F_pos.trans_le h.scale
theorem sq_le : w^2 ≤ ρ :=
  (pow_le_pow_right₀ h.w_one (by norm_num : (2:ℕ) ≤ 4)).trans
    (by linarith [h.enough,h.scale,show 0 ≤ w^4 by positivity])

theorem tiny : 0 < unitError ρ F := by
  have := h.ρ_pos
  have := h.F_pos
  unfold unitError
  positivity

theorem cube_small : w^3*unitError ρ F ≤ 1/10000 := by
  have a := h.ρ_pos
  have b := h.F_pos
  have hf : F ≤ ρ*F^4 :=
    (le_self_pow₀ h.F_one (by norm_num : (4:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) h.ρ_one)
  unfold unitError
  rw [←mul_div_assoc, mul_one]
  apply (div_le_iff₀ (by positivity : 0 < ρ*F^4)).mpr
  linarith [h.enough,pow_le_pow_right₀ h.w_one (by norm_num : (3:ℕ) ≤ 4)]

theorem noise_bound : noise w m ρ F ≤ 20*(w^3*unitError ρ F) := by
  unfold noise lossBound
  have hm : m ≤ w^2 := by nlinarith [h.count,h.w_one]
  calc
    _ ≤ 10*(w^2+w^2)*(w*unitError ρ F) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h.w_pos.le h.tiny.le)
    _ = _ := by ring

theorem noise_pos : 0 ≤ noise w m ρ F :=
  mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) h.mnonneg))
    (mul_nonneg h.w_pos.le h.tiny.le)

theorem noise_small : noise w m ρ F ≤ 1/16 := by linarith [h.noise_bound,h.cube_small]

theorem start : 1/1000+2*(w+m)*lossBound w ρ F ≤ 1/100 := by
  have hd : 0 ≤ lossBound w ρ F := mul_nonneg h.w_pos.le h.tiny.le
  have h' : 2*(w+m)*lossBound w ρ F ≤ noise w m ρ F := by
    unfold noise
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.w_one,h.mnonneg]) hd
  linarith [h.noise_bound,h.cube_small]

theorem penultimate (ht : t ≤ unitError ρ F) :
    t/4+2*noise w m ρ F + 2*(m+2*w^2)*lossBound w ρ F ≤ 50*(w^3*unitError ρ F) := by
  have hu : unitError ρ F ≤ w^3*unitError ρ F := le_mul_of_one_le_left h.tiny.le (one_le_pow₀ h.w_one)
  have hd : 0 ≤ lossBound w ρ F := mul_nonneg h.w_pos.le h.tiny.le
  have he : 2*(m+2*w^2)*lossBound w ρ F ≤ 6*(w^3*unitError ρ F) := by
    calc
      _ ≤ 6*w^2 * lossBound w ρ F := mul_le_mul_of_nonneg_right (by nlinarith [h.count,h.w_one]) hd
      _ = _ := by unfold lossBound; ring
  linarith [h.noise_bound,h.tiny]

theorem step_motion (ht : t ≤ unitError ρ F) :
    2*(t/4+2*noise w m ρ F + 2*(m+2*w^2)*lossBound w ρ F)*((w^2+2*(m+ρ))*w)
      ≤ motion w F := by
  have hw := h.w_pos
  have hm := h.mnonneg
  have hr := h.ρ_pos
  have hf := h.F_pos
  have hu := h.tiny
  have hmr : m ≤ ρ := by nlinarith [h.count,h.sq_le,h.w_one]
  calc
    _ ≤ 2*(50*(w^3*unitError ρ F))*(5*ρ*w) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (h.penultimate ht) (by norm_num))
        (mul_le_mul_of_nonneg_right (by linarith [h.sq_le]) hw.le) <;> positivity
    _ = _ := by unfold unitError motion; field_simp; ring

theorem separation {r : ℝ} (hr : r ≤ ρ) :
    2*(r*motion w F) ≤ 3*(ρ/F^3) := by
  have hf := h.F_pos
  have hρ := h.ρ_pos
  have hw := h.w_pos
  have hu : motion w F ≤ 1/F^3 := by
    unfold motion
    field_simp
    linarith [h.enough]
  calc
    _ ≤ 2*(ρ*(1/F^3)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hr hu (by unfold motion; positivity) hρ.le
    _ ≤ _ := by rw [←mul_div_assoc,mul_one]; linarith [show 0 < ρ/F^3 by positivity]

end Room

theorem Window.inner_le (h : Window C x V W k) (j : Fin k) :
    scale (x-1000*W) j ≤ scale x j := by
  unfold scale
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by linarith [h.one]) (by linarith [exponent_ge j])

theorem Window.loss (h : Window C x V W k) (j : Fin k) {L : ℝ} (hL : 0 ≤ L)
    (hl : L ≤ C*(2+V)) :
    C*L*(V/x)^2/(scale x j * factor x k^4) ≤ lossBound (exp W) (scale x j) (factor x k) := by
  have hc : 0 < C := by linarith [h.large]
  have hv := h.pos.trans_le h.cost
  have hc' : C ≤ C*(2+V) := by nlinarith
  have hv' : V/x ≤ C*(2+V) :=
    (div_le_self hv.le (by linarith [h.large_x])).trans (by nlinarith [h.large])
  have hxx := h.pos
  have hn : 0 ≤ scale x j * factor x k^4 := by unfold scale factor; positivity
  unfold lossBound unitError
  rw [←mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ hn
  calc
    _ ≤ C*(2+V)*(C*(2+V))*(C*(2+V))^2 := by gcongr
    _ = (C*(2+V))^4 := by ring
    _ ≤ _ := h.large_w

end Vtlean.NonVN
