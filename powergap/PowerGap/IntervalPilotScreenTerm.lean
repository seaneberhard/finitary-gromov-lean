/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDiscAdvance
public import PowerGap.IntervalPilotDiscParseval
public import PowerGap.IntervalPilotDiscReturnTail
public import PowerGap.IntervalPilotDiscSlopes
public import PowerGap.PilotPrelude

/-! Exact quadrature for products of first-return polynomials on a longer grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


def silent (N M : ℕ) (ρ : ℝ) (F : ℂ → ℂ) :=
  ∀ j : ℕ, M+j < N → ∑ i ∈ range N, ((ρ:ℂ)*phase N i)^j * F (ρ*phase N i) = 0

theorem no_alias (ρ : ℝ) (p : 0 < j) (h : j < N) :
    ∑ i ∈ range N, ((ρ:ℂ)*phase N i)^j = 0 := by
  have a : ∑ i ∈ range N, phase N i^j = 0 := by
    simpa [p.ne'] using phase_sum h (p.trans h)
  simp only [mul_pow,← mul_sum,a,mul_zero]

theorem silence (ρ : ℝ) (f : ℕ → ℂ) (M N : ℕ) :
    silent N M ρ (fun z => ∑ i ∈ range M, f i * z^(i+1)) := by
  intro j h
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have u := mem_range.mp hi
  simp_rw [mul_left_comm _ (f i),← pow_add]
  rw [← mul_sum,no_alias ρ (by omega) (by omega),mul_zero]

theorem silent.right {F : ℂ → ℂ} (h : silent N n ρ F) (f : ℕ → ℂ) (M : ℕ) :
    silent N (n+M) ρ (fun z => F z * (∑ i ∈ range M, f i * z^(i+1))) := by
  intro j g
  have a (i k : ℕ) :
      ((ρ:ℂ)*phase N k)^j * (F (ρ*phase N k) * (f i*((ρ:ℂ)*phase N k)^(i+1))) =
      f i * (((ρ:ℂ)*phase N k)^(j+(i+1))* F (ρ*phase N k)) := by
    rw [pow_add]; ring
  simp only [Finset.mul_sum,a]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have u := mem_range.mp hi
  rw [← mul_sum,h _ (by omega),mul_zero]

omit [FiniteDimensional ℝ E] in
theorem signal_form (V : Rot E) (M : ℕ) (z : ℂ) :
    signal M V z = ∑ i ∈ range M, (coeff V i:ℂ)*z^(i+1) := by
  rw [signal,realPoly,poly,mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Cancellation of the nonlinear remainder and conversion from real parts to moduli. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


theorem silent.zero {F : ℂ → ℂ} (h : silent N n ρ F) (p : n < N) :
    ∑ i ∈ range N, F (ρ*phase N i) = 0 := by
  simpa using h 0 (by omega)

omit [FiniteDimensional ℝ E] in
theorem signal_silent (V : Rot E) (N M : ℕ) (ρ : ℝ) :
    silent N M ρ (signal M V) := by
  rw [show signal M V = fun z => ∑ i ∈ range M, (coeff V i:ℂ)*z^(i+1) from funext (signal_form V M)]
  exact silence _ _ _ _

omit [FiniteDimensional ℝ E] in
theorem return_cancel (V : Rot E) (ρ : ℝ) (room : (h+1)*m < N) :
    ∑ i ∈ range N, signal m V (ρ*phase N i) * (jump m V (ρ*phase N i))^h = 0 := by
  have a (j : ℕ) : silent N ((j+1)*m) ρ (fun z => signal m V z * (jump m V z)^j) := by
    induction j with
    | zero => simpa using signal_silent V N m ρ
    | succ j ih =>
      rw [Nat.succ_mul]
      simp only [pow_succ,←mul_assoc]
      exact ih.right (fun i => (visit V i:ℂ)) m
  exact (a h).zero room

theorem twice_real (z : ℂ) : ‖z‖^2+(z*z).re = 2*z.re^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  ring

omit [FiniteDimensional ℝ E] in
theorem real_sum (V : Rot E) (ρ : ℝ) (room : m+m < N) :
    ∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2 =
    2 * ∑ i ∈ range N, (signal m V (ρ*phase N i)).re^2 := by
  have a := ((signal_silent V N m ρ).right (fun i => (coeff V i:ℂ)) m).zero room
  simp_rw [← signal_form] at a
  have b := congrArg Complex.re a
  rw [Complex.re_sum,Complex.zero_re] at b
  rw [← add_zero (∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2),← b,
    ← sum_add_distrib,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => twice_real _
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! On every phase the scalar signal lies in a half-plane and its nonlinear remainder can be removed at linear cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {H ε₀ : ℝ}

theorem real_half (cap : ‖z‖ ≤ H) (p : 0 ≤ ε₀) (tiny : (2*H+1)*ε₀ ≤ 1)
    (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ ε₀) :
    -1 ≤ z.re := by
  have a := (norm_sub_norm_le z (w*(1+z))).trans ((norm_sub_rev _ _).le.trans e)
  have l : ‖w*(1+z)‖ ≤ ‖1+z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) b
  have g : ‖z‖-‖1+z‖ ≤ ε₀ := by linarith only [l,a]
  have u : ‖z‖+‖1+z‖ ≤ 2*H+1 := by
    have v := norm_add_le (1:ℂ) z
    rw [norm_one] at v
    linarith only [v,cap]
  have r := mul_le_mul g u (by positivity) p
  have j : ‖1+z‖^2 = 1+2*z.re+‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    ring
  linarith only [r,tiny,j]

theorem jump_diff (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ 1) (h : ℕ) :
    ‖z-z*w^h‖ ≤ 2*(h:ℝ) := by
  have a : ‖z-z*w‖ ≤ 2 := by
    rw [show z-z*w = w-(w*(1+z)-z) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add b e).trans_eq (by norm_num))
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show z-z*w^(h+1) = z-z*w^h+(z-z*w)*w^h by rw [pow_succ];ring]
    refine (norm_add_le _ _).trans ((add_le_add ih ?_).trans_eq
      (show 2*(h:ℝ)+2 = 2*((h+1:ℕ):ℝ) by push_cast; ring))
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) b)).trans a

theorem jump_small (a : ‖z‖ ≤ 1/36) (b : ‖w‖ ≤ 1)
    (e : ‖w*(1+z)-z‖ ≤ 1/4) : ‖w‖ ≤ 1/2 := by
  have u : ‖w*z‖ ≤ ‖z‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) b
  have k := norm_add_le (w*(1+z)-z) (z-w*z)
  rw [show w*(1+z)-z+(z-w*z) = w by ring] at k
  linarith only [k,u,e,a,norm_sub_le z (w*z)]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A pointwise majorant with only a linear dependence on the global height. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {H C : ℝ}

theorem small_tail (p : 0 ≤ H) (wide : 10000*H ≤ (2:ℝ)^h)
    (a : ‖z‖ ≤ 1/36) (b : ‖w‖ ≤ 1/2) :
    z.re^2 ≤ 1/1000 + H*(z*w^h).re := by
  have c : ‖z*w^h‖ ≤ (1/2:ℝ)^h := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (a.trans (by norm_num))).trans
      (pow_le_pow_left₀ (norm_nonneg _) b _)
  have r : H*(1/2:ℝ)^h ≤ 1/10000 := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [wide]
  have d := mul_le_mul_of_nonneg_left (abs_le.mp ((Complex.abs_re_le_norm _).trans c)).1 p
  have y := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans a) 2
  rw [sq_abs] at y
  linarith only [d,y,r]

theorem return_pay (cap : ‖z‖ ≤ H) (wide : 10000*H ≤ (2:ℝ)^h)
    (p : 0 ≤ ε) (tiny : (2*H+1)*ε ≤ 1) (acc : ε ≤ 1/4)
    (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ ε)
    (q : 0 ≤ C) (good : C ≤ 1 → ‖z‖ ≤ 1/36) :
    z.re^2 ≤ 1/1000 + H*(z*w^h).re + H*(2*h+2)*C := by
  have u := (norm_nonneg _).trans cap
  rcases le_total C 1 with l|l
  · exact (small_tail u wide (good l) (jump_small (good l) b (e.trans acc))).trans
      (le_add_of_nonneg_right (by positivity))
  have a := real_half cap p tiny b e
  have y := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (jump_diff b
    (e.trans (acc.trans (by norm_num))) h))
  rw [Complex.sub_re] at y
  have t : |z.re| ≤ (z*w^h).re+(2*h+2)*C := by
    have v := le_mul_of_one_le_right (show 0 ≤ 2*(h:ℝ)+2 by positivity) l
    exact abs_le.mpr ⟨by linarith only [a,y,v],by linarith only [y,v]⟩
  have z₁ := mul_le_mul ((Complex.abs_re_le_norm z).trans cap) t (abs_nonneg _) u
  rw [← sq,sq_abs] at z₁
  linarith only [z₁]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Discarding the final powers gives a shorter polynomial on the same grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


theorem signal_trim (V : Rot E) (l : m ≤ N) (u : ‖z‖ ≤ 1) :
    ‖signal N V z - signal m V z‖ ≤ N*‖z‖^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [signal_form,signal_form,sum_range_add,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => ‖z‖^m) ?_).trans ?_)
  · intro i _
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have a : |coeff V (m+i)| ≤ 1 := (tau_bound _).trans (norm_op _)
    exact (mul_le_of_le_one_left (by positivity) a).trans (pow_le_pow_of_le_one
      (norm_nonneg z) u (by omega))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by simp) (by positivity)

omit [FiniteDimensional ℝ E] in
theorem trim_energy (V : Rot E) (l : m ≤ N) (ρ : ℝ) :
    ∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2 =
      (N:ℝ)*∑ i ∈ range m, (ρ^(i+1)*coeff V i)^2 := by
  have r := parseval l (fun i => (↑(ρ^(i+1)*coeff V i):ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at r
  refine Eq.trans (sum_congr rfl fun k hk => ?_) r
  rw [power_eval,norm_mul,phase_norm ((Nat.zero_le k).trans_lt (mem_range.mp hk)),one_mul]

omit [FiniteDimensional ℝ E] in
theorem trim_light (p : 0 < N) (a : m ≤ N) (d : K ≤ m) (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : 1/2 ≤ ρ^K)
    (small : ∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2 ≤ (N:ℝ)/400) : Light K V := by
  rw [trim_energy V a] at small
  have l : ∑ i ∈ range m, (ρ^(i+1)*coeff V i)^2 ≤ 1/400 := by
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
    exact small.trans_eq (by ring)
  have b := (sum_le_sum_of_subset_of_nonneg (range_mono d) (fun _ _ _ => sq_nonneg _)).trans l
  have c (i : ℕ) (hi : i ∈ range K) :
      (1/2:ℝ)^2 * coeff V i ^ 2 ≤ (ρ^(i+1)*coeff V i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (k.trans (pow_le_pow_of_le_one e j (mem_range.mp hi))) 2) (sq_nonneg _)
  have g := (sum_le_sum c).trans b
  rw [← mul_sum] at g
  unfold Light
  linarith only [g]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A uniform charge estimate for the real part of the shorter polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


structure Quiet (N m h : ℕ) (ρ H : ℝ) : Prop where
  pos : 0 < m
  room : (h+1)*m < N
  extra : m+m < N
  half : 3*ρ^m + ρ^2 ≤ 1
  trim : N*ρ^m ≤ (1:ℝ)/10000
  tiny : (2*H+1)*(((m:ℝ)^2+1)*ρ^m) ≤ 1
  acc : ((m:ℝ)^2+1)*ρ^m ≤ 1/4
  wide : 10000*H ≤ (2:ℝ)^h

variable [Nontrivial E] {H c : ℝ}

theorem Quiet.pay (sc : Quiet N m h ρ H)
    (unit : ‖z‖ = ρ) (u : ‖z‖ ≤ 1) (nonneg : 0 ≤ c)
    (good : c ≤ 1 → ‖signal N V z‖ ≤ 1/40)
    (big : ‖signal N V z‖+1 ≤ H) :
    (signal m V z).re^2 ≤ 1/1000 + H*(signal m V z*(jump m V z)^h).re + H*(2*h+2)*c := by
  have r := sc.extra
  have small : ‖signal m V z‖ ≤ ‖signal N V z‖ + 1/10000 := by
    have l := signal_trim V (show m ≤ N by omega) u
    rw [unit] at l
    have y := norm_sub_norm_le (signal m V z) (signal N V z)
    rw [norm_sub_rev] at y
    linarith only [l,y,sc.trim]
  have fit : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [unit]; exact sc.half
  have g := jump_near V sc.pos u fit
  rw [unit] at g
  exact return_pay (by linarith only [small,big] : ‖signal m V z‖ ≤ H)
    sc.wide (mul_nonneg (by positivity) (pow_nonneg (unit ▸ norm_nonneg z) _))
    sc.tiny sc.acc (jump_unit V sc.pos fit) g nonneg fun x => by linarith only [small,good x]

theorem Quiet.energy (sc : Quiet N m h ρ H)
    (e : 0 ≤ ρ) (u : ρ ≤ 1) (p : 0 ≤ H)
    (cap : H*(2*h+2)*c ≤ (N:ℝ)/5000)
    (big : ∀ w : ℂ, ‖w‖ = 1 → ‖signal N V (ρ*w)‖ + 1 ≤ H)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N V (ρ*phase N i)‖ ≤ 1/40)) :
    ∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2 ≤ (N:ℝ)/400 := by
  have r := sc.extra
  have a (i : ℕ) (hi : i ∈ range N) :=
    let l := phase_norm (by omega : 0 < N) i
    let d : ‖(ρ:ℂ)*phase N i‖ = ρ := by rw [norm_mul,l,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
    sc.pay d (d.le.trans u) (g i hi).1 (g i hi).2 (big _ l)
  have y := sum_le_sum a
  have j := congrArg Complex.re (return_cancel V ρ sc.room)
  rw [Complex.re_sum,Complex.zero_re] at j
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,← mul_sum,j,mul_zero] at y
  rw [real_sum V ρ r]
  linarith only [y,(mul_le_mul_of_nonneg_left fee (show 0 ≤ H*(2*h+2) by positivity)).trans cap,
    Nat.cast_nonneg (α := ℝ) N]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! On each short block the Gram sum of the normalized operators is bounded by twice the number of shifts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

def Tiny (L : ℕ) (V : Rot E) := ∑ i ∈ range L, |coeff V i| ≤ 1/100

def corr (V : Rot E) (j i : ℕ) := tau (op ((V^j)⁻¹*V^i))

open TensorProduct

theorem corr_flip (V : Rot E) (i j : ℕ) : corr V i j = corr V j i := by
  rw [corr,corr,← frame_pair,← frame_pair]
  exact real_inner_comm (frame (op (V^j))) (frame (op (V^i)))

omit [FiniteDimensional ℝ E] in
theorem corr_move (V : Rot E) (n i j : ℕ) : corr V (n+i) (n+j) = corr V i j := by
  rw [corr,corr,pow_add,pow_add,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

omit [FiniteDimensional ℝ E] in
theorem corr_upper (V : Rot E) (u : i < j) : corr V i j = coeff V (j-1-i) := by
  rw [corr,coeff,show (V^i)⁻¹*V^j = V^(j-1-i+1) by
    rw [inv_mul_eq_iff_eq_mul,← pow_add,show i+(j-1-i+1)=j by omega]]

omit [FiniteDimensional ℝ E] in
theorem Tiny.col (t : Tiny L V) (l : n ≤ L) :
    ∑ i ∈ range n, |corr V i n| ≤ 1/100 := by
  have h := (sum_le_sum_of_subset_of_nonneg (range_mono l)
    (fun _ _ _ => abs_nonneg _)).trans (show ∑ i ∈ range L, |coeff V i| ≤ _ from t)
  rw [← sum_range_reflect (fun j => |coeff V j|) n] at h
  exact (sum_congr rfl fun i hi => congrArg abs (corr_upper V (mem_range.mp hi))).le.trans h

theorem Tiny.gram [Nontrivial E] (t : Tiny L V) (l : n ≤ L) :
    ∑ i ∈ range n, ∑ j ∈ range n, |corr V i j| ≤ 2*(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := t.col (by omega : n ≤ L)
    have b : ∑ j ∈ range n, |corr V n j| ≤ 1/100 :=
      (sum_congr rfl fun j _ => congrArg abs (corr_flip V n j)).le.trans a
    have h : |corr V n n| = 1 := by rw [corr,inv_mul_cancel,map_one,tau_one,abs_one]
    rw [sum_range_succ,sum_range_succ,h]
    simp only [sum_range_succ (fun j => |corr V _ j|) n,sum_add_distrib,Nat.cast_succ]
    linarith only [a,b,ih (by omega)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Shift the long row for each short index. Its low-end correction uses only the short trace bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

def place (V : Rot E) (z : ℂ) (i j : ℕ) := (conj z)^i * (z^j*corr V i j)

omit [FiniteDimensional ℝ E] in
theorem place_norm (V : Rot E) (z : ℂ) (i j : ℕ) :
    ‖place V z i j‖ = ‖z‖^i * (‖z‖^j*|corr V i j|) := by
  rw [place,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]

omit [FiniteDimensional ℝ E] in
theorem place_forward (V : Rot E) (z : ℂ) (i j : ℕ) :
    place V z i (i+1+j) = (↑((‖z‖^2)^i):ℂ) * (z*((coeff V j:ℂ)*z^j)) := by
  have h : corr V i (i+1+j) = coeff V j := by
    rw [corr_upper V (by omega),show i+1+j-1-i=j by omega]
  rw [place,h,Complex.ofReal_pow,← multiply_conj,pow_add,pow_succ,mul_pow]
  ring

omit [FiniteDimensional ℝ E] in
theorem shifted (V : Rot E) (N i : ℕ) (z : ℂ) :
    ∑ j ∈ range N, place V z i (i+1+j) = (↑((‖z‖^2)^i):ℂ)*signal N V z := by
  simp only [place_forward,signal,realPoly,poly,mul_sum]

theorem Tiny.low [Nontrivial E] (t : Tiny L V) (u : ‖z‖ ≤ 1) (l : i ≤ L) :
    ‖∑ j ∈ range (i+1), place V z i j‖ ≤ 2 := by
  have d : |corr V i i| = 1 := by rw [corr,inv_mul_cancel,map_one,tau_one,abs_one]
  refine (norm_sum_le _ _).trans ?_
  have p (j : ℕ) : ‖place V z i j‖ ≤ |corr V j i| := by
    rw [place_norm,corr_flip]
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) u)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) u))
  refine (sum_le_sum fun j _ => p j).trans ?_
  rw [sum_range_succ,d]
  linarith only [t.col l]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Weighted sums of consecutive shifts have Hilbert–Schmidt norm at most the square root of twice the length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

open TensorProduct
variable {a b' : ℕ → ℝ}

def packet (V : Rot E) (L n : ℕ) (a : ℕ → ℝ) :=
  ∑ i ∈ range L, a i • frame (op (V^(n+i)))

theorem packet_inner (V : Rot E) (L n m : ℕ) (a b : ℕ → ℝ) :
    ⟪packet V L n a,packet V L m b⟫ =
      ∑ i ∈ range L, ∑ j ∈ range L, a i*(b j*corr V (n+i) (m+j)) := by
  rw [packet,packet,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  erw [real_inner_smul_left (frame _) _ (a i),real_inner_smul_right (frame _) (frame _) (b j),
    frame_pair,corr]

variable [Nontrivial E]

theorem Tiny.packet_norm (t : Tiny L V) (n : ℕ) (p : ∀ i, |a i| ≤ 1) :
    ‖packet V L n a‖^2 ≤ 2*(L:ℝ) := by
  rw [← real_inner_self_eq_norm_sq,packet_inner]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_).trans (t.gram le_rfl)
  rw [corr_move]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (p i)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (p j))

theorem Tiny.packet_pair (t : Tiny L V) (n : ℕ) (p : ∀ i, |a i| ≤ 1) (q : ∀ i, |b' i| ≤ 1) :
    |∑ i ∈ range L, ∑ j ∈ range L, a i * (b' j * corr V i (n+j))| ≤ 2*(L:ℝ) := by
  have h := abs_real_inner_le_norm (packet V L 0 a) (packet V L n b')
  rw [packet_inner] at h
  simp only [zero_add] at h
  refine h.trans ?_
  linarith only [t.packet_norm 0 p,t.packet_norm n q,
    sq_nonneg (‖packet V L 0 a‖ - ‖packet V L n b'‖)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The rectangular Cesàro sum is bounded linearly in the long side, even on bad phases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

open TensorProduct
variable {a b' : ℕ → ℝ}

def block (V : Rot E) (L n : ℕ) (a b : ℕ → ℂ) :=
  ∑ i ∈ range L, ∑ j ∈ range L, a i * (b j * corr V i (n+j))

variable [Nontrivial E]

theorem Tiny.block_norm (t : Tiny L V) (n : ℕ) {a b : ℕ → ℂ} (p : ∀ i, ‖a i‖ ≤ 1)
    (q : ∀ i, ‖b i‖ ≤ 1) : ‖block V L n a b‖ ≤ 8*(L:ℝ) := by
  have ax (i : ℕ) := (Complex.abs_re_le_norm (a i)).trans (p i)
  have ay (i : ℕ) := (Complex.abs_im_le_norm (a i)).trans (p i)
  have bx (i : ℕ) := (Complex.abs_re_le_norm (b i)).trans (q i)
  have by' (i : ℕ) := (Complex.abs_im_le_norm (b i)).trans (q i)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [block,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,zero_add,sum_sub_distrib,sum_add_distrib]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  linarith only [t.packet_pair n ax bx,t.packet_pair n ay by',t.packet_pair n ax by',
    t.packet_pair n ay bx]

def rect (V : Rot E) (L N : ℕ) (z : ℂ) :=
  ∑ i ∈ range L, ∑ j ∈ range N, (conj z)^i*(z^j*corr V i j)

theorem Tiny.rect_norm (t : Tiny L V) (u : ‖z‖ ≤ 1) (l : L ∣ N) :
    ‖rect V L N z‖ ≤ 8*(N:ℝ) := by
  obtain ⟨k,rfl⟩ := l
  induction k with
  | zero => simp [rect]
  | succ k ih =>
    have eq : rect V L (L*(k+1)) z = rect V L (L*k) z +
        block V L (L*k) (fun i => conj z ^ i) (fun i => z ^ (L*k+i)) := by
      simp only [rect,block,Nat.mul_succ,sum_range_add,sum_add_distrib]
    have p (i : ℕ) : ‖conj z ^ i‖ ≤ 1 := by
      rw [norm_pow,Complex.norm_conj];exact pow_le_one₀ (norm_nonneg _) u
    have q (i : ℕ) : ‖z ^ (L*k+i)‖ ≤ 1 := by
      rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) u
    rw [eq]
    exact (norm_add_le _ _).trans
      ((add_le_add ih (t.block_norm _ p q)).trans_eq (by rw [Nat.mul_succ,Nat.cast_add,mul_add]))

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The omitted endpoint and the excess tail in the shift cost at most three per short index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

theorem high_end (V : Rot E) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol) (l : i < N) :
    ‖∑ j ∈ range (i+1), place V z i (N+j)‖ ≤ 1 := by
  have p (j : ℕ) : ‖place V z i (N+j)‖ ≤ ‖z‖^N := by
    rw [place_norm]
    have a : |corr V i (N+j)| ≤ 1 := (tau_bound _).trans (norm_op _)
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) u)).trans
      ((mul_le_of_le_one_right (by positivity) a).trans
        (pow_le_pow_of_le_one (norm_nonneg _) u (by omega)))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => p j).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  have h := (Nat.cast_le (α := ℝ)).mpr (show i+1 ≤ N from l)
  have r : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact (mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ r (by decide : 2 ≠ 0)))
    (by positivity)).trans (d.trans (by norm_num [tol]))

variable [Nontrivial E]

theorem Tiny.one_row (t : Tiny L V) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol)
    (l : L ≤ N) (j : i < L) :
    ‖(↑((‖z‖^2)^i):ℂ) * signal N V z - ∑ k ∈ range N, place V z i k‖ ≤ 3 := by
  have eq := congrArg (fun m => ∑ k ∈ range m, place V z i k) (Nat.add_comm (i+1) N)
  rw [sum_range_add _ (i+1) N,sum_range_add _ N (i+1),shifted] at eq
  rw [show (↑((‖z‖^2)^i):ℂ) * signal N V z - ∑ k ∈ range N, place V z i k =
      (∑ k ∈ range (i+1), place V z i (N+k)) -
        ∑ k ∈ range (i+1), place V z i k by linear_combination eq]
  exact (norm_sub_le _ _).trans ((add_le_add (high_end V u d (j.trans_le l))
    (t.low u j.le)).trans (by norm_num))

theorem Tiny.all_rows (t : Tiny L V) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol)
    (l : L ≤ N) (r : L ∣ N) :
    (∑ i ∈ range L, (‖z‖^2)^i) * ‖signal N V z‖ ≤ 11*(N:ℝ) := by
  have a : ‖(↑(∑ i ∈ range L, (‖z‖^2)^i):ℂ) * signal N V z - rect V L N z‖ ≤ (L:ℝ)*3 := by
    rw [Complex.ofReal_sum,sum_mul,rect,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi =>
      t.one_row u d l (mem_range.mp hi)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  have c := (norm_le_norm_sub_add _ _).trans (add_le_add a (t.rect_norm u r))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)] at c
  linarith only [c,(Nat.cast_le (α := ℝ)).mpr l]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The exceptional-phase loss is bounded by the ratio of the two test lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

theorem Tiny.uniform [Nontrivial E] (t : Tiny L V) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol)
    (l : L ≤ N) (r : L ∣ N) (p : 0 < L) (v : 1/2 ≤ ‖z‖^L) :
    ‖signal N V z‖ ≤ 44*(N:ℝ)/L := by
  have h : (L:ℝ)*(1/2)^2 ≤ ∑ i ∈ range L, (‖z‖^2)^i := by
    have w (i : ℕ) (hi : i ∈ range L) : (1/2:ℝ)^2 ≤ (‖z‖^2)^i := by
      rw [pow_right_comm]
      exact pow_le_pow_left₀ (by norm_num) (v.trans
        (pow_le_pow_of_le_one (norm_nonneg _) u (mem_range.mp hi).le)) 2
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum w
  rw [le_div_iff₀ (by positivity)]
  linarith only [(mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (t.all_rows u d l r)]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The high-order square-sum estimate only uses the linear trace estimate for the short prefix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

variable {A₀ B₀ : MomentGrid} {M₀ : ℕ} {δ : ℝ}

structure Window (N M L h : ℕ) (ε : ℝ) : Prop where
  high : 12 ≤ N
  length : N ≤ 2^h
  long : M ≤ N
  short : L ≤ M
  divides : L ∣ N
  positive : 0 < L
  cost : 45*(N:ℝ)/L * (2*h+2) * (144*arcDebit h N ε) ≤ (N:ℝ)/5000
  cut : ∃ m : ℕ, M ≤ m ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧ (N:ℝ)^2*ρ^N ≤ tol ∧
    Quiet N m h ρ (45*(N:ℝ)/L)

theorem Window.estimate [Nontrivial E] (w : Window N M₀ L h ε)
    (f : Bounded A₀) (g : Bounded B₀) (a : MixedStart A₀ true) (d : MixedStart B₀ false)
    (r : ∀ i, A₀ 0 i = traces J V i) (q : Charge N (144*arcDebit h N ε) (ordered N A₀ B₀))
    (t : Tiny L V) : Light M₀ V := by
  obtain ⟨m,lm,ρ,e,j,l,k,sc⟩ := w.cut
  have mn := sc.extra
  have ll := w.short.trans w.long
  have lp := w.positive
  have np : 0 < N := (by decide : 0 < 12).trans_le w.high
  obtain ⟨A,fee,ok⟩ := q
  refine trim_light np (by omega : m ≤ N) lm e j l (sc.energy e j (by positivity) w.cost ?_ A fee ?_)
  · intro z hz
    have eq : ‖(ρ:ℂ)*z‖ = ρ := by rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
    have a := t.uniform (eq.le.trans j) (by rw [eq]; exact k) ll w.divides lp
      (by rw [eq]; exact l.trans (pow_le_pow_of_le_one e j w.short))
    refine (add_le_add_left a 1).trans ?_
    have b : (L:ℝ) ≤ N := by exact_mod_cast ll
    have lp' : 0 < (L:ℝ) := by positivity
    field_simp
    linarith only [b]
  intro i hi
  exact ⟨(ok i hi).1,fun h => good_signal w.high f g a d r e j k
    (phase_norm np i) ((ok i hi).2 h)⟩

theorem tiny_of_step (p : StepMeets L δ A₀ B₀) (q : StepMeets L δ B₀ A₀) (e : δ ≤ 1/1000)
    (a : MixedStart A₀ true) (d : MixedStart B₀ false) (r : ∀ i, A₀ 0 i = traces J V i) :
    Tiny L V := by
  have l := local_summable p q e a d
  simp_rw [r] at l
  exact (sum_le_sum fun i _ => coeff_le V J i).trans l

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pair the rank error with the four neighboring moment entries. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 1200000

variable {U : Rot E} {m L : ℕ}

def loopPrice (A B : MomentGrid) (ε : ℝ) (m i j : ℕ) :=
  ‖A 0 i‖ + ‖A m (j+1)‖ + ε + (‖B 1 i‖ + ‖A (m+1) j‖ + ε)

theorem screen_cost (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (cx : Commute J X) (cy : Commute J Y)
    {w : Fin 4} (lo : w = 0 ∨ w = 1) (m i j : ℕ) (l : Fin 4) :
    |loopTerm (units4 J K l) (adjoint (units4 J K w)*X^(m+1)) X Y i j -
      loopTerm (screen P (units4 J K) l) (adjoint (screen P (units4 J K) w)*X^(m+1)) X Y i j| ≤
      2*ε*loopPrice (momentsOf J X Y) (momentsOf J Y X) ε m i j := by
  have a (k : ℕ) : Commute J (altWord X Y k) := cy.mul_right ((cx.mul_right cy).pow_right _)
  have b := screen_pair s p t ep (pow_small x (m+1)) (pow_small (mul_small y x) i)
    (alt_small x y j) (cx.pow_right _) ((cy.mul_right cx).pow_right _) (a j) lo l
  have c := screen_pair s p t ep (pow_small x (m+1)) (alt_small x y i) (pow_small (mul_small x y) j)
    (cx.pow_right _) (a i) ((cx.mul_right cy).pow_right _) lo l
  have e : X^(m+1)*altWord X Y j = X^m*(X*Y)^(j+1) := by
    rw [pow_succ X,mul_assoc,alt_power]
  rw [ctau_swap s cx,e] at b
  rw [ctau_alt s cy] at c
  simp only [loopTerm,loopPrice,momentsOf,pow_zero,one_mul,pow_one]
  rw [sub_sub_sub_comm,mul_add (2*ε) (_ + _ + ε)]
  exact (abs_sub _ _).trans (add_le_add b c)

theorem screen_loop (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (cx : Commute J X) (cy : Commute J Y)
    {w : Fin 4} (lo : w = 0 ∨ w = 1) (m k : ℕ) :
    |loopSum (units4 J K) (adjoint (units4 J K w)*X^(m+1)) X Y k -
      loopSum (screen P (units4 J K)) (adjoint (screen P (units4 J K) w)*X^(m+1)) X Y k| ≤
      8*ε*∑ i ∈ range (k+1), loopPrice (momentsOf J X Y) (momentsOf J Y X) ε m i (k-i) := by
  rw [loopSum,loopSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ =>
    screen_cost s p t ep x y cx cy lo m i (k-i) l).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
