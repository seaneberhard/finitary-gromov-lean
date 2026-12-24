/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctDiscComplex
public import PowerGap.SuccinctDiscReturnStart
public import PowerGap.SuccinctShieldedRule

/-! First-return convolution by telescoping one matrix power at a time. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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


def traceAt (V : Rot E) (i : ℕ) := tau (op (V^i))

theorem traceAt_bound (V : Rot E) (n : ℕ) : |traceAt V n| ≤ 1 :=
  (tau_bound _).trans (norm_op _)

variable [Nontrivial E]

theorem renew (V : Rot E) (n : ℕ) :
    ∑ i ∈ range (n+1), visit V i * traceAt V (n-i) = coeff V n := by
  let f (i : ℕ) := tau (op (V^(n+1-i)) * away V i)
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      visit V i * traceAt V (n-i) = f i - f (i+1) := by
    have := mem_range.mp hi
    unfold f
    rw [show n+1-i=n-i+1 by omega,show n+1-(i+1)=n-i by omega,
      pow_succ,map_mul op,mul_assoc,show away V (i+1) = op V * away V i - visit V i • 1 from rfl,mul_sub,map_sub,sub_sub_cancel,
      mul_smul_comm,mul_one,map_smul,smul_eq_mul,traceAt]
  rw [sum_congr rfl h,sum_range_sub']
  unfold f
  rw [Nat.sub_self,pow_zero,map_one,one_mul,away_trace,sub_zero,Nat.sub_zero,away,mul_one,coeff]

theorem renew_low (V : Rot E) (z : ℂ) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N,
      if i+j<N then (↑(visit V i * traceAt V j):ℂ)*z^(i+j+1) else 0) =
    signal N V z := by
  rw [grid_low (fun i j => (↑(visit V i * traceAt V j):ℂ))]
  unfold signal realPoly poly
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_sum,renew,pow_succ]
  ring
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An exact identity for shifted real coefficient lists. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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


def wave (V : Rot E) (N : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range N, f i • away V i

omit [FiniteDimensional ℝ E] in
theorem wave_next (V : Rot E) (N : ℕ) (f : ℕ → ℝ) :
    wave V (N+1) f - f 0 • (1 : E →L[ℝ] E) =
      op V * wave V N (fun i => f (i+1)) -
        tau (op V * wave V N (fun i => f (i+1))) • (1 : E →L[ℝ] E) := by
  unfold wave
  rw [sum_range_succ',show away V 0 = 1 from rfl,add_sub_cancel_right,mul_sum,map_sum,sum_smul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [away,smul_sub,mul_smul_comm,map_smul,smul_eq_mul,smul_smul]

omit [FiniteDimensional ℝ E] in
theorem wave_output (V : Rot E) (N : ℕ) (f : ℕ → ℝ) :
    tau (op V * wave V N (fun i => f (i+1))) =
      ∑ i ∈ range N, visit V i * f (i+1) := by
  rw [wave,mul_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm,visit]

variable [Nontrivial E]

theorem wave_trace (V : Rot E) (N : ℕ) (f : ℕ → ℝ) :
    tau (wave V (N+1) f) = f 0 := by
  rw [wave,sum_range_succ',map_add,map_sum]
  simp [map_smul,away_trace,show away V 0 = 1 from rfl,tau_one]

theorem wave_balance (V : Rot E) (N : ℕ) (f : ℕ → ℝ) :
    ‖frame (wave V (N+1) f)‖^2 + (∑ i ∈ range N, visit V i * f (i+1))^2 =
      (f 0)^2 + ‖frame (wave V N (fun i => f (i+1)))‖^2 := by
  have a := split_frame (wave V (N+1) f)
  rw [wave_trace,wave_next] at a
  have b := split_frame (op V * wave V N (fun i => f (i+1)))
  rw [frame_left] at b
  rw [← wave_output]
  linarith only [a,b]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! For a complex radius the two real coefficient lists rotate together. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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


omit [FiniteDimensional ℝ E] in
theorem linear_energy (a b : ℝ) (x y : E) :
    ‖a • x + (-b) • y‖^2 + ‖b • x + a • y‖^2 =
      (a^2+b^2)*(‖x‖^2+‖y‖^2) := by
  simp only [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

open TensorProduct
theorem wave_combo (V : Rot E) (N : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    frame (wave V N (fun i => a*f i + b*g i)) =
      a • frame (wave V N f) + b • frame (wave V N g) := by
  have l (x : ℝ) (C : E →L[ℝ] E) : frame (x • C) = x • frame C := by
    rw [frame,vec_smul,smul_comm,← frame]
  have r (C D : E →L[ℝ] E) : frame (C + D) = frame C + frame D := by
    rw [frame,vec_add,smul_add]; rfl
  rw [← l,← l,← r,wave,wave,wave,Finset.smul_sum,Finset.smul_sum,← sum_add_distrib]
  exact congrArg frame (sum_congr rfl fun i _ => by rw [add_smul,smul_smul,smul_smul])

def waveEnergy (V : Rot E) (N : ℕ) (z : ℂ) :=
  ‖frame (wave V N (fun i => (z^i).re))‖^2 +
  ‖frame (wave V N (fun i => (z^i).im))‖^2

theorem wave_rotate (V : Rot E) (N : ℕ) (z : ℂ) :
    ‖frame (wave V N (fun i => (z^(i+1)).re))‖^2 +
    ‖frame (wave V N (fun i => (z^(i+1)).im))‖^2 = ‖z‖^2*waveEnergy V N z := by
  have r : (fun i : ℕ => (z^(i+1)).re) =
      fun i => z.re*(z^i).re + (-z.im)*(z^i).im := by
    funext i; rw [pow_succ',Complex.mul_re,neg_mul,sub_eq_add_neg]
  have j : (fun i : ℕ => (z^(i+1)).im) =
      fun i => z.im*(z^i).re + z.re*(z^i).im := by
    funext i; rw [pow_succ',Complex.mul_im,add_comm]
  rw [r,j,wave_combo,wave_combo,Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact linear_energy z.re z.im _ _
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The last coefficient costs less than the decrease from multiplying by the radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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


variable [Nontrivial E]

theorem wave_shift (V : Rot E) (N : ℕ) (f : ℕ → ℝ) (t : |f N| ≤ ε) :
    ‖frame (wave V N f)‖ ≤ ‖frame (wave V (N+1) f)‖ + ε := by
  have a : wave V (N+1) f - wave V N f = f N • away V N := by
    rw [wave,wave,sum_range_succ,add_sub_cancel_left]
  have b : ‖frame (wave V (N+1) f) - frame (wave V N f)‖ ≤ ε := by
    rw [← frame_sub,a,frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (away_norm V N)).trans t
  linarith only [(abs_le.mp ((abs_norm_sub_norm_le _ _).trans b)).1]

theorem wave_term {x y : ℝ} (_p : 0 ≤ y) (q : 0 ≤ x) (r : x ≤ y + ε) (s : 0 ≤ ε) :
    x^2 ≤ y^2 + ε*(x^2+1) := by
  have h : x^2 - y^2 ≤ 2*x*ε := by nlinarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_left r q]
  nlinarith only [h,mul_nonneg s (sq_nonneg (x-1))]

theorem wave_drop (V : Rot E) (pos : 0 < N) (t : 3*‖z‖^N + ‖z‖^2 ≤ 1) :
    ‖z‖^2*waveEnergy V N z ≤ waveEnergy V (N+1) z := by
  have g : 1 ≤ waveEnergy V N z := by
    unfold waveEnergy
    refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have a := split_frame (wave V (i+1) (fun j => (z^j).re))
    rw [wave_trace] at a
    simp only [pow_zero,Complex.one_re,one_pow] at a
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) a.le
  have p : 0 ≤ ‖z‖^N := by positivity
  have a (f : ℕ → ℝ) (e : |f N| ≤ ‖z‖^N) := wave_term (norm_nonneg _) (norm_nonneg _)
    (wave_shift V N f e) p
  have b := a (fun i => (z^i).re) ((Complex.abs_re_le_norm _).trans_eq (norm_pow _ _))
  have c := a (fun i => (z^i).im) ((Complex.abs_im_le_norm _).trans_eq (norm_pow _ _))
  have d := mul_le_mul_of_nonneg_right t (zero_le_one.trans g)
  have i := mul_le_mul_of_nonneg_left g p
  unfold waveEnergy at d i ⊢
  nlinarith only [b,c,d,i]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The first-return series takes the truncated radial circle to the closed unit disk. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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


def jump (N : ℕ) (V : Rot E) (z : ℂ) :=
  ∑ i ∈ range N, (visit V i:ℂ)*z^(i+1)

variable [Nontrivial E]
theorem jump_balance (V : Rot E) (N : ℕ) (z : ℂ) :
    waveEnergy V (N+1) z + ‖jump N V z‖^2 = 1 + ‖z‖^2*waveEnergy V N z := by
  have a := wave_balance V N (fun i => (z^i).re)
  have b := wave_balance V N (fun i => (z^i).im)
  rw [← wave_rotate,Complex.sq_norm,Complex.normSq_apply,← sq,← sq]
  simp only [waveEnergy,jump,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,pow_zero,Complex.one_re,Complex.one_im,
    one_pow] at a b ⊢
  linarith only [a,b]

theorem jump_unit (V : Rot E) (pos : 0 < N) (t : 3*‖z‖^N + ‖z‖^2 ≤ 1) :
    ‖jump N V z‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  linarith only [wave_drop V pos t,jump_balance V N z]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Truncating the first-return identity costs only the final geometric tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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


variable [Nontrivial E]

theorem traceAt_series (V : Rot E) (N : ℕ) (z : ℂ) :
    (∑ i ∈ range N, (traceAt V i:ℂ)*z^i) + (traceAt V N:ℂ)*z^N = 1 + signal N V z := by
  rw [← sum_range_succ,sum_range_succ',add_comm]
  have a : traceAt V 0 = 1 := by rw [traceAt,pow_zero,map_one,tau_one]
  rw [a,Complex.ofReal_one,pow_zero,mul_one,signal,realPoly,poly,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  unfold traceAt coeff
  ring

theorem jump_short (V : Rot E) (N : ℕ) (u : ‖z‖ ≤ 1) :
    ‖jump N V z * (∑ j ∈ range N, (traceAt V j:ℂ)*z^j) - signal N V z‖ ≤
      (N:ℝ)^2*‖z‖^N := by
  rw [jump,sum_mul,← renew_low]
  simp only [Finset.mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum (g := fun _ => ‖z‖^N) ?_)).trans ?_)
  · intro j _
    split
    · rw [Complex.ofReal_mul,show i+j+1=i+1+j by omega,pow_add z (i+1) j]
      rw [show (visit V i:ℂ)*z^(i+1)*((traceAt V j:ℂ)*z^j) -
        (visit V i:ℂ)*traceAt V j * (z^(i+1)*z^j) = 0 by ring,norm_zero]
      positivity
    rw [sub_zero,mul_mul_mul_comm,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,← pow_add,norm_pow]
    exact (mul_le_of_le_one_left (by positivity)
      ((mul_le_of_le_one_right (abs_nonneg _) (traceAt_bound V j)).trans (visit_bound V i))).trans
        (pow_le_pow_of_le_one (norm_nonneg _) u (by omega))
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact (by ring : _ = (N:ℝ)^2*‖z‖^N).le

theorem jump_near (V : Rot E) (pos : 0 < N) (u : ‖z‖ ≤ 1)
    (t : 3*‖z‖^N + ‖z‖^2 ≤ 1) :
    ‖jump N V z * (1 + signal N V z) - signal N V z‖ ≤
      ((N:ℝ)^2+1)*‖z‖^N := by
  have b := jump_short V N u
  rw [← traceAt_series,mul_add,add_sub_right_comm,add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add b ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (jump_unit V pos t)).trans
    (mul_le_of_le_one_left (by positivity) (traceAt_bound V _))
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Exact quadrature for products of first-return polynomials on a longer grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Cancellation of the nonlinear remainder and conversion from real parts to moduli. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! On every phase the scalar signal lies in a half-plane and its nonlinear remainder can be removed at linear cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! A pointwise majorant with only a linear dependence on the global height. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Discarding the final powers gives a shorter polynomial on the same grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! A uniform charge estimate for the real part of the shorter polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! On each short block the Gram sum of the normalized operators is bounded by twice the number of shifts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Shift the long row for each short index. Its low-end correction uses only the short trace bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end
