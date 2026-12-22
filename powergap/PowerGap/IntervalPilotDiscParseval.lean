/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import PowerGap.IntervalPilotPairedErrors
public import PowerGap.PilotPrelude

/-! For short rows it suffices to retain a positive power saving after the rank contribution. The exceptional rank may exceed the square root of the dimension. -/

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
set_option exponentiation.threshold 1500000

variable {U : Rot E} {m L : ℕ}

theorem rank_allowance {i j s : ℕ} {d r : ℝ} (big : 6000001 ≤ t)
    (dim : power t i ≤ d) (rk : r ≤ power t j) (rp : 0 ≤ r) (room : j+j < s+i) :
    squareRank r d ≤ power t s := by
  have p := (power_pos big _).trans_le dim
  have h : r+1 ≤ 2*power t j := by linarith only [rk,power_one big j]
  rw [squareRank,← div_eq_mul_inv,div_le_iff₀ p]
  have u := power_gain big room (by norm_num : (16:ℝ) ≤ 6000001)
  rw [← power_mul,← power_mul] at u
  refine le_trans ?_ (u.trans (mul_le_mul_of_nonneg_left dim (power_pos big _).le))
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 2) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  ring

theorem room_for_loops (big : 6000001 ≤ t)
    {i s h u : ℕ} {d r : ℝ} (hi : power t i ≤ d) (lo : r ≤ power t u)
    (room : h*4+s*2+u < i) :
    ((power t s)^2*power t h) * (2*(2*(4*(power t h*(1024*power t h^2*(r+1)*d⁻¹))))) ≤
      1/2 := by
  have p := (power_pos big _).trans_le hi
  have room' : r+1 ≤ 2*power t u := by
    linarith only [lo,power_one big u]
  have hp := power_pos big h
  have sp := power_pos big s
  have a : (power t h)^4 = power t (h*4) := by simp only [power,Nat.cast_pow,pow_mul]
  have b : (power t s)^2 = power t (s*2) := by simp only [power,Nat.cast_pow,pow_mul]
  have w := power_gain big room (by norm_num : (65536:ℝ) ≤ 6000001)
  rw [← power_mul,← power_mul,← a,← b] at w
  apply le_of_mul_le_mul_right _ p
  simp only [mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  linarith only [w,hi,mul_le_mul_of_nonneg_left room'
    (show 0 ≤ 32768*(power t h)^4*(power t s)^2 by positivity)]

variable [Nontrivial E]

theorem relaxed_errors {i h l u : ℕ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*t^h+17 ≤ momentOrder t (finrank ℝ E))
    (hi : power t i ≤ dR E)
    (lo : squareRank (dR Q) (dR E) ≤ power t u)
    (room : h*4+l*2+u < i) :
    law.mean (scaledErrors t h l (units4 J K) X Z) ≤ 1/2 := by
  unfold scaledErrors
  rw [weighted_mean]
  refine le_trans ?_ (room_for_loops big hi lo room)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (power_pos big _).le)
  unfold bothErrors
  rw [Law.mean_add,rev,two_mul]
  have fit : (1:ℝ)^2 ≤ dR E := (one_pow _).le.trans ((power_one big _).trans hi)
  simpa only [inv_one,power] using add_le_add (fast_expectation big dim a s x z small le_rfl fit)
    (fast_expectation big dim a s z x small le_rfl fit)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A single sampled word with all the small errors, including the swapped equations for its inverse. -/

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

def GoodTrace (L : ℕ) (ε : ℝ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) : Prop :=
  ∀ m ≤ L, ∀ i, ∑ k ∈ range L, |coordinateError R X Z U m i k| ≤ ε*2^m

omit [FiniteDimensional ℝ E] in
theorem sum_abs_square (f : ℕ → ℝ) (L : ℕ) :
    (∑ k ∈ range L, |f k|)^2 ≤ (∑ k ∈ range L, (f k)^2) * (L:ℝ) := by
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq (range L) (fun k => |f k|) (fun _ => (1:ℝ))

theorem good_of_square (e : 0 ≤ ε) (a : sumErrors L R X Z U * (L:ℝ) ≤ ε^2) :
    GoodTrace L ε R X Z U := by
  intro m hm i
  have l : rowWeight m * (∑ k ∈ range L, (coordinateError R X Z U m i k)^2) ≤ sumErrors L R X Z U := by
    refine le_trans ?_ (single_le_sum
      (fun j _ => mul_nonneg (rowWeight_pos j).le
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
      (mem_range.mpr (Nat.lt_succ_of_le hm)))
    apply mul_le_mul_of_nonneg_left _ (rowWeight_pos m).le
    exact single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  exact le_of_sq_le_sq ((sum_abs_square _ _).trans
    (rowWeight_extract l (Nat.cast_nonneg L) a)) (by positivity)

theorem GoodTrace.partial (v : GoodTrace L ε R X Z U) (n : m ≤ L) (i : Fin 4) (p : k ≤ L) :
    ∑ j ∈ range k, |coordinateError R X Z U m i j| ≤ ε*2^m :=
  (sum_le_sum_of_subset_of_nonneg (range_mono p) (fun _ _ _ => abs_nonneg _)).trans (v m n i)

theorem read_errors {h l : ℕ} (big : 6000001 ≤ t) (b : scaledErrors t h l R X Z U ≤ 1) :
    GoodTrace (t^h) (power t l)⁻¹ R X Z U ∧ GoodTrace (t^h) (power t l)⁻¹ R Z X U⁻¹ := by
  have e := inv_nonneg.mpr (power_pos big l).le
  have v := read_price (s := l) (L := t^h) (u := bothErrors (t^h) R X Z U) big b
  refine ⟨good_of_square e (le_trans ?_ v),good_of_square e (le_trans ?_ v)⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sumErrors_nonneg _ _ _ _ _))
      (power_pos big _).le
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sumErrors_nonneg _ _ _ _ _))
    (power_pos big _).le

variable [Nontrivial E]

variable {A : Type} [Finite A] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
    {s : Finset A} {T : A → Rot E}

theorem Design.linear (a : Ready big i h s T J K) (d : Design law Q q t i h s T J K)
    (z : ‖Z‖ ≤ 1) (p : adjoint Z = Z) (y : ‖B‖ ≤ 1) :
    |law.mean (fun U => tau (B*spun Z U)) - tau B * tau Z| ≤ 64*(dR Q+1)*(dR E)⁻¹ :=
  symmetric_average big a.dim d.moments a.units z p y

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Two real traces combine into one complex number. The imaginary coordinate vanishes in the real case and on the quaternionic commutant. -/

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

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

def ctau (J X : E →L[ℝ] E) : ℂ := ⟨tau X,tau (adjoint J*X)⟩

theorem ctau_re (J X : E →L[ℝ] E) : (ctau J X).re = tau X := rfl
theorem ctau_im (J X : E →L[ℝ] E) : (ctau J X).im = tau (adjoint J*X) := rfl

theorem ctau_zero (X : E →L[ℝ] E) : ctau 0 X = (tau X:ℂ) := by
  apply Complex.ext <;> simp [ctau]

theorem ctau_adj (h : adjoint J = -J) (X : E →L[ℝ] E) :
    ctau J (adjoint X) = conj (ctau J X) := by
  apply Complex.ext
  · exact tau_adj _
  simp only [ctau_im,Complex.conj_im]
  rw [← tau_adj (adjoint J*adjoint X),transpose_mul,adjoint_adjoint,adjoint_adjoint,tau_comm,
    h,neg_mul,map_neg,neg_neg]

theorem ctau_cycle (c : J*X = X*J) (h : adjoint J = -J) (Y : E →L[ℝ] E) :
    ctau J (X*Y) = ctau J (Y*X) := by
  apply Complex.ext
  · exact tau_comm _ _
  simp only [ctau_im,h,neg_mul,map_neg]
  rw [← mul_assoc,c,mul_assoc,tau_comm X,← mul_assoc]

theorem ctau_spin (c : J*op U = op U*J) (h : adjoint J = -J) (Z : E →L[ℝ] E) :
    ctau J (spun Z U) = ctau J Z := by
  rw [spun,mul_assoc,ctau_cycle c h,mul_assoc,counit,← map_mul]
  change ctau J (Z*op (U⁻¹*U)) = _
  rw [inv_mul_cancel,map_one,mul_one]

theorem ctau_imaginary (h : Imaginary J) (X : E →L[ℝ] E) :
    ctau J (J*X) = Complex.I * ctau J X := by
  apply Complex.ext
  · rw [ctau_re,Complex.I_mul_re,ctau_im,h.skew,neg_mul,map_neg,neg_neg]
  rw [ctau_im,Complex.I_mul_im,ctau_re,← mul_assoc,h.gram,one_mul]

theorem tau_anticommute (j : Imaginary J) (h : S*J = -(J*S)) : tau S = 0 := by
  have e := tau_comm J (S*J)
  rw [h,mul_neg,← mul_assoc,j.square,neg_mul,one_mul,neg_neg,neg_mul,mul_assoc,
    h,mul_neg,← mul_assoc,j.square,neg_mul,one_mul,neg_neg,map_neg] at e
  linarith

theorem tau_invisible (j : Imaginary J) (h : S*J = -(J*S)) (c : J*M = M*J) :
    tau (S*M) = 0 := by
  apply tau_anticommute j
  rw [mul_assoc,← c,← mul_assoc,h,neg_mul,mul_assoc]

variable [Nontrivial E]

theorem ctau_one (h : adjoint J = -J) : ctau J 1 = 1 := by
  apply Complex.ext <;> simp [ctau,tau_one,tau_skew h]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The two trace coordinates of a contraction lie in the closed unit disk. -/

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

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

def scaleMatrix (J : E →L[ℝ] E) (z : ℂ) := z.re • (1 : E →L[ℝ] E) + z.im • J

theorem scale_adj (h : adjoint J = -J) (z : ℂ) :
    adjoint (scaleMatrix J z) = scaleMatrix J (conj z) := by
  simp [scaleMatrix,adj_id,h]

theorem scale_gram (h : Imaginary J) (z : ℂ) :
    adjoint (scaleMatrix J z)*scaleMatrix J z = ‖z‖^2 • (1 : E →L[ℝ] E) := by
  rw [scale_adj h.skew,Complex.sq_norm,Complex.normSq_apply]
  simp only [scaleMatrix,Complex.conj_re,Complex.conj_im,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,h.square]
  module

theorem scale_bound (h : J = 0 ∨ Imaginary J) (z : ℂ) :
    ‖scaleMatrix J z‖ ≤ ‖z‖ := by
  have n : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  rcases h with rfl|h
  · rw [scaleMatrix,smul_zero,add_zero,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) n).trans (Complex.abs_re_le_norm z)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_gram,scale_gram h,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) n

theorem trace_pairing (J M : E →L[ℝ] E) :
    tau (adjoint (scaleMatrix J (ctau J M))*M) = ‖ctau J M‖^2 := by
  rw [scaleMatrix,map_add,map_smulₛₗ,map_smulₛₗ,adj_id,add_mul,smul_mul_assoc,smul_mul_assoc,
    one_mul,map_add,map_smul,map_smul,Complex.sq_norm,Complex.normSq_apply]
  simp [ctau]

theorem ctau_bound (h : J = 0 ∨ Imaginary J) (X : E →L[ℝ] E) : ‖ctau J X‖ ≤ ‖X‖ := by
  by_cases zero : ‖ctau J X‖ = 0
  · rw [zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
  rw [← sq,← trace_pairing]
  refine (le_abs_self _).trans ((tau_bound _).trans ((norm_mul_le _ _).trans ?_))
  rw [adjoint.norm_map]
  exact mul_le_mul_of_nonneg_right (scale_bound h _) (norm_nonneg _)

theorem ctau_small (s : ScalarList J K) (x : ‖X‖ ≤ 1) : ‖ctau J X‖ ≤ 1 :=
  (ctau_bound (scalar_cases s).1 X).trans x

theorem ctau_conj_mul (h : J = 0 ∨ Imaginary J) (X : E →L[ℝ] E) :
    adjoint (scaleMatrix J (ctau J X))*scaleMatrix J (ctau J X) =
      ‖ctau J X‖^2 • (1 : E →L[ℝ] E) := by
  rcases h with rfl|h
  · rw [ctau_zero,scaleMatrix,Complex.ofReal_re,smul_zero,add_zero,map_smulₛₗ,adj_id,
      smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,sq]
    simp
  exact scale_gram h _

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! For a matrix commuting with the first imaginary unit only the first two scalar coordinates are needed. -/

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

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}
variable {B D : E →L[ℝ] E}

theorem missing_terms (s : ScalarList J K) (c : J*M = M*J) :
    tau (adjoint K*M) = 0 ∧ tau (adjoint (J*K)*M) = 0 := by
  have a := scalar_cases s
  have e : adjoint (J*K) = -(J*K) := unit_skew s 3 (by decide)
  rw [scalar_skew a.2.1,e,neg_mul,neg_mul,map_neg,map_neg,neg_eq_zero,neg_eq_zero]
  rcases s with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,b⟩
  · simp
  · simp
  exact ⟨tau_invisible j b c,tau_invisible j (by rw [mul_assoc,b,mul_neg]) c⟩

theorem complex_expand (s : ScalarList J K) (c : J*M = M*J) (e : J*B = B*J)
    (D : E →L[ℝ] E) :
    ∑ i, (tau (adjoint (units4 J K i)*M) : ℂ) * ctau J (B*units4 J K i*D) =
      ctau J M * ctau J (B*D) := by
  obtain ⟨h,w⟩ := missing_terms s c
  simp only [Fin.sum_univ_succ,units4,Matrix.cons_val_zero,Matrix.cons_val_succ,
    adj_id,one_mul,mul_one,h,w,Complex.ofReal_zero,zero_mul,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rcases (scalar_cases s).1 with rfl|j
  · simp [ctau_zero]
  rw [← e,mul_assoc J B D,ctau_imaginary j,← mul_assoc,← add_mul]
  have a : (tau M:ℂ) + (tau (adjoint J*M):ℂ)*Complex.I = ctau J M := by
    apply Complex.ext <;> simp [ctau]
  rw [a]

theorem pair_expand (s : ScalarList J K) (c : J*M = M*J) (e : J*B = B*J)
    (D : E →L[ℝ] E) :
    (⟨∑ i, tracePair (units4 J K i) B M D,
      ∑ i, tracePair (units4 J K i) (adjoint J*B) M D⟩ : ℂ) =
    ctau J M * ctau J (B*D) := by
  rw [← complex_expand s c e]
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,ctau_re,tracePair]
  simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,ctau_im,tracePair,mul_assoc]

theorem commute_adj (c : Commute J X) (h : adjoint J = -J) : Commute J (adjoint X) := by
  have a := congrArg adjoint c.eq
  rw [transpose_mul,transpose_mul,h,mul_neg,neg_mul,neg_inj] at a
  exact a.symm

theorem commute_spun (c : Commute J (op U)) (h : adjoint J = -J) (z : Commute J Z) :
    Commute J (spun Z U) :=
  (c.mul_right z).mul_right (commute_adj c h)

theorem ctau_swap (s : ScalarList J K) (x : Commute J X) (Y : E →L[ℝ] E) (k : ℕ) :
    ctau J ((Y*X)^k) = ctau J ((X*Y)^k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ (Y*X),← mul_assoc,← alt_reverse,← ctau_cycle x.eq
      (scalar_skew (scalar_cases s).1),alt_power]

theorem ctau_alt (s : ScalarList J K) (y : Commute J Y) (X : E →L[ℝ] E) (k : ℕ) :
    ctau J (altWord X Y k) = ctau J (Y*(Y*X)^k) := by
  rw [alt_reverse,← ctau_cycle y.eq (scalar_skew (scalar_cases s).1)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The two real residuals equal the real and imaginary parts of a convolution of scalar moments. -/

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

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

abbrev MomentGrid := ℕ → ℕ → ℂ

def momentsOf (J X Y : E →L[ℝ] E) : MomentGrid :=
  fun m k => ctau J (X^m * (X*Y)^k)

def convolutionTerm (A B : MomentGrid) (m i j : ℕ) : ℂ :=
  A 0 i * A m (j+1) - B 1 i * A (m+1) j

def loopDefect (A B : MomentGrid) (m k : ℕ) : ℂ :=
  ∑ i ∈ range (k+1), convolutionTerm A B m i (k-i)

def Meets (L : ℕ) (ε : ℝ) (A B : MomentGrid) : Prop :=
  ∀ m ≤ L, ∑ k ∈ range L, ‖loopDefect A B m k‖ ≤ ε*2^m

theorem loop_coordinate (s : ScalarList J K) (x : Commute J X) (y : Commute J Y)
    (m i j : ℕ) :
    (⟨∑ r, loopTerm (units4 J K r) (X^(m+1)) X Y i j,
      ∑ r, loopTerm (units4 J K r) (adjoint J*X^(m+1)) X Y i j⟩ : ℂ) =
      convolutionTerm (momentsOf J X Y) (momentsOf J Y X) m i j := by
  have a := pair_expand s ((y.mul_right x).pow_right i).eq (x.pow_right (m+1)).eq
    (altWord X Y j)
  have c : Commute J (altWord X Y i) := y.mul_right ((x.mul_right y).pow_right i)
  have v := pair_expand s c.eq (x.pow_right (m+1)).eq ((X*Y)^j)
  have e : X^(m+1)*altWord X Y j = X^m*(X*Y)^(j+1) := by
    rw [pow_succ X,mul_assoc,alt_power]
  rw [e,ctau_swap s x] at a
  rw [ctau_alt s y] at v
  simp only [convolutionTerm,momentsOf,pow_zero,one_mul,pow_one,← a,← v]
  apply Complex.ext <;> simp only [loopTerm,tracePair,sum_sub_distrib,Complex.sub_re,
    Complex.sub_im]

theorem loop_equation (s : ScalarList J K) (x : Commute J X) (y : Commute J Y) (m k : ℕ) :
    (⟨loopSum (units4 J K) (X^(m+1)) X Y k,
      loopSum (units4 J K) (adjoint J*X^(m+1)) X Y k⟩ : ℂ) =
      loopDefect (momentsOf J X Y) (momentsOf J Y X) m k := by
  unfold loopDefect
  simp_rw [← loop_coordinate s x y]
  apply Complex.ext <;> simp only [Complex.re_sum,Complex.im_sum,loopSum]

theorem GoodTrace.meets {ε : ℝ} (v : GoodTrace L ε (units4 J K) X Z U)
    (h : ScalarList J K) (x : Commute J X) (y : Commute J (spun Z U)) :
    Meets L (2*ε) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
  intro m a
  rw [two_mul,add_mul]
  refine le_trans ?_ (add_le_add (v m a 0) (v m a 1))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [← loop_equation h x y]
  simp only [coordinateError,units4,Matrix.cons_val_zero,Matrix.cons_val_one,adj_id,one_mul]
  exact Complex.norm_le_abs_re_add_abs_im _

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Reversibility gives the two convolution bounds for exactly the same pair of matrices. -/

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

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

theorem adj_op_inv (U : Rot E) : adjoint (op U) = op U⁻¹ := counit _

theorem spun_one (U : Rot E) : spun 1 U = 1 := by
  rw [spun,mul_one,adj_op_inv,← map_mul,mul_inv_cancel,map_one]

theorem spun_mul (X Y : E →L[ℝ] E) (U : Rot E) : spun (X*Y) U = spun X U*spun Y U := by
  have h : adjoint (op U)*op U = 1 := by rw [adj_op_inv,← map_mul,inv_mul_cancel,map_one]
  rw [spun,spun,spun,mul_assoc (op U*X),← mul_assoc (adjoint (op U)),
    ← mul_assoc (adjoint (op U)),h,one_mul]
  simp only [mul_assoc]

theorem spun_pow (X : E →L[ℝ] E) (U : Rot E) (m : ℕ) : spun (X^m) U = (spun X U)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,spun_one]
  | succ m ih => rw [pow_succ,spun_mul,ih,← pow_succ]

theorem spun_cancel (X : E →L[ℝ] E) (U : Rot E) : spun (spun X U⁻¹) U = X := by
  rw [spun,spun,adj_op_inv,adj_op_inv,inv_inv,← mul_assoc,← mul_assoc,
    ← map_mul,mul_inv_cancel,map_one,one_mul,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem moments_spin (s : ScalarList J K) (h : Commute J (op U)) (X Y : E →L[ℝ] E) :
    momentsOf J (spun X U) (spun Y U) = momentsOf J X Y := by
  funext i j
  rw [momentsOf,momentsOf,← spun_mul,← spun_pow,← spun_pow,← spun_mul,
    ctau_spin h.eq (scalar_skew (scalar_cases s).1)]

theorem reversed_equations {ε : ℝ} (s : ScalarList J K)
    (x : Commute J X) (z : Commute J Z) (h : Commute J (op U))
    (v : GoodTrace L ε (units4 J K) Z X U⁻¹) :
    Meets L (2*ε) (momentsOf J (spun Z U) X) (momentsOf J X (spun Z U)) := by
  have j := scalar_skew (scalar_cases s).1
  have c := commute_adj h j
  rw [adj_op_inv] at c
  have w := v.meets s z (commute_spun c j x)
  rw [← moments_spin s h Z (spun X U⁻¹),← moments_spin s h (spun X U⁻¹) Z,spun_cancel] at w
  exact w

theorem moments_zero (J X Y : E →L[ℝ] E) (k : ℕ) :
    momentsOf J X Y 0 k = ctau J ((X*Y)^k) := by rw [momentsOf,pow_zero,one_mul]

theorem moments_swap (s : ScalarList J K) (x : Commute J X) (Y : E →L[ℝ] E) (k : ℕ) :
    momentsOf J Y X 0 k = momentsOf J X Y 0 k := by
  rw [moments_zero,moments_zero,ctau_swap s x]

theorem moments_bound (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (m k : ℕ) :
    ‖momentsOf J X Y m k‖ ≤ 1 :=
  ctau_small s (mul_small (pow_small x m) (pow_small (mul_small x y) k))

theorem moments_base (J X Y : E →L[ℝ] E) (m : ℕ) :
    momentsOf J X Y m 0 = ctau J (X^m) := by rw [momentsOf,pow_zero,mul_one]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A truncated convolution bound and the finite triangular moment recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε : ℝ}

def triangle (p q : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (k+1), p i * q (k-i)

theorem triangle_succ (p q : ℕ → ℝ) (k : ℕ) :
    triangle p q (k+1) = triangle (fun i => p (i+1)) q k + p 0*q (k+1) := by
  rw [triangle,sum_range_succ',triangle]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

theorem triangle_series (p q : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ range (K+1), triangle p q k =
      p 0 * (∑ i ∈ range (K+1), q i) +
      ∑ k ∈ range K, triangle (fun i => p (i+1)) q k := by
  rw [sum_range_succ',sum_range_succ' q]
  simp_rw [triangle_succ]
  rw [sum_add_distrib,← mul_sum]
  have e : triangle p q 0 = p 0 * q 0 := by simp [triangle]
  rw [e]
  ring

theorem triangle_bound (p q : ℕ → ℝ) (a : ∀ i, 0 ≤ p i) (b : ∀ i, 0 ≤ q i) (K : ℕ) :
    ∑ k ∈ range K, triangle p q k ≤ (∑ i ∈ range K, p i) * ∑ j ∈ range K, q j := by
  induction K generalizing p with
  | zero => simp
  | succ K ih =>
    rw [triangle_series,sum_range_succ' p,add_comm _ (p 0),add_mul]
    refine add_le_add le_rfl ((ih _ (fun _ => a _)).trans
      (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => a _)))
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) fun _ _ _ => b _

def sizeTail (A : MomentGrid) (m K : ℕ) := ∑ j ∈ range K, ‖A m (j+1)‖

def firstSum (A B : MomentGrid) (m k : ℕ) :=
  ∑ i ∈ range (k+1), B 1 i * A (m+1) (k-i)

def tailSum (A : MomentGrid) (m k : ℕ) :=
  ∑ i ∈ range k, A 0 (i+1) * A m (k-i)

theorem recursion_eq (h : A 0 0 = 1) (B : MomentGrid) (m k : ℕ) :
    A m (k+1) = loopDefect A B m k + firstSum A B m k - tailSum A m k := by
  rw [loopDefect,firstSum,tailSum]
  simp only [convolutionTerm,sum_sub_distrib,sub_add_cancel]
  rw [sum_range_succ',Nat.sub_zero,h,one_mul,eq_sub_iff_add_eq,add_comm (A m (k+1))]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show k-(i+1)+1 = k-i from by have := mem_range.mp hi; omega]

theorem first_sum_bound (A B : MomentGrid) (m K : ℕ) :
    ∑ k ∈ range (K+1), ‖firstSum A B m k‖ ≤
      (‖B 1 0‖ + sizeTail B 1 K) * (‖A (m+1) 0‖ + sizeTail A (m+1) K) := by
  have h (k : ℕ) :
      ‖firstSum A B m k‖ ≤ triangle (fun i => ‖B 1 i‖) (fun i => ‖A (m+1) i‖) k := by
    unfold firstSum
    exact (norm_sum_le _ _).trans_eq (by simp only [triangle,norm_mul])
  refine (sum_le_sum fun k _ => h k).trans ((triangle_bound _ _
    (fun i => norm_nonneg _) (fun i => norm_nonneg _) _).trans_eq ?_)
  unfold sizeTail
  rw [sum_range_succ',sum_range_succ' (fun i => ‖A (m+1) i‖)]
  ring

theorem tail_sum_bound (A : MomentGrid) (m K : ℕ) :
    ∑ k ∈ range (K+1), ‖tailSum A m k‖ ≤ sizeTail A 0 K * sizeTail A m K := by
  have h (k : ℕ) :
      ‖tailSum A m (k+1)‖ ≤ triangle (fun i => ‖A 0 (i+1)‖) (fun i => ‖A m (i+1)‖) k := by
    unfold tailSum
    refine (norm_sum_le _ _).trans_eq ?_
    apply sum_congr rfl
    intro i e
    dsimp
    rw [norm_mul,show k+1-i=k-i+1 from by have := mem_range.mp e; omega]
  rw [sum_range_succ',show tailSum A m 0 = 0 from by simp [tailSum],norm_zero,add_zero]
  exact (sum_le_sum fun i _ => h i).trans (triangle_bound _ _
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) K)

theorem Meets.triangular (p : Meets L ε A B) (a : A 0 0 = 1) (i : m ≤ L) (r : k+1 ≤ L) :
    sizeTail A m (k+1) ≤ ε*2^m + (‖B 1 0‖ + sizeTail B 1 k) *
      (‖A (m+1) 0‖ + sizeTail A (m+1) k) + sizeTail A 0 k * sizeTail A m k := by
  have e : ∑ n ∈ range (k+1), ‖loopDefect A B m n‖ ≤ ε*2^m :=
    (sum_le_sum_of_subset_of_nonneg (range_mono r) (fun _ _ _ => norm_nonneg _)).trans (p m i)
  have h n : ‖A m (n+1)‖ ≤ ‖loopDefect A B m n‖ + ‖firstSum A B m n‖ + ‖tailSum A m n‖ := by
    rw [recursion_eq a B]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (sum_le_sum fun n _ => h n).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add e (first_sum_bound _ _ _ _)) (tail_sum_bound _ _ _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Simultaneous induction on the length in the two possible orders. Only the first two nonconstant moments need to start small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε : ℝ}

def headAllowance : ℕ → ℝ
  | 0 => 2/100
  | 1 => 6/100
  | _+2 => 1

def tailAllowance : ℕ → ℝ
  | 0 => 1/100
  | 1 => 3/100
  | j+2 => 1/10 * 2^j

def SmallStart (A : MomentGrid) := A 0 0 = 1 ∧ ∀ m, ‖A (m+1) 0‖ ≤ headAllowance m

def Within (A : MomentGrid) (L k : ℕ) :=
  ∀ m, m+k ≤ L+1 → sizeTail A m k ≤ tailAllowance m

theorem tail_pos (m : ℕ) : 0 ≤ tailAllowance m := by
  match m with
  | 0 | 1 => norm_num [tailAllowance]
  | j+2 => rw [tailAllowance]; positivity

theorem advance_allowance (m : ℕ) :
    1/1000 * 2^m + (headAllowance 0 + tailAllowance 1)*(headAllowance m + tailAllowance (m+1))
      + tailAllowance 0 * tailAllowance m ≤ tailAllowance m := by
  match m with
  | 0 | 1 => norm_num [headAllowance,tailAllowance]
  | j+2 =>
    have a : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    change _ + (headAllowance 0 + tailAllowance 1)*(headAllowance (j+2) + tailAllowance (j+1+2))
      + tailAllowance 0 * tailAllowance (j+2) ≤ _
    norm_num [headAllowance,tailAllowance,pow_succ]
    linarith

theorem tail_nonneg (A : MomentGrid) (m k : ℕ) : 0 ≤ sizeTail A m k :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem Within.step (p : Meets L ε A B) (q : ε ≤ 1/1000)
    (a : SmallStart A) (b : SmallStart B)
    (x : Within A L k) (y : Within B L k) (r : k+1 ≤ L) : Within A L (k+1) := by
  intro m u
  refine (p.triangular a.1 (by omega : m ≤ L) r).trans (le_trans ?_ (advance_allowance m))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right q (by positivity)) (mul_le_mul (add_le_add (b.2 0) (y 1 (by omega)))
    (add_le_add (a.2 m) (x (m+1) (by omega))) (add_nonneg (norm_nonneg _) (tail_nonneg _ _ _))
      (by norm_num [headAllowance,tailAllowance]))) ?_
  exact mul_le_mul (x 0 (by omega)) (x m (by omega)) (tail_nonneg _ _ _) (tail_pos _)

theorem within_zero (A : MomentGrid) (L : ℕ) : Within A L 0 := by
  intro m _
  simpa [sizeTail] using tail_pos m

theorem simultaneous_recursion (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : SmallStart A) (b : SmallStart B) (l : k ≤ L) : Within A L k ∧ Within B L k := by
  induction k with
  | zero => exact ⟨within_zero _ _,within_zero _ _⟩
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    exact ⟨Within.step p q a b x y l,Within.step r q b a y x l⟩

theorem moments_summable (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : SmallStart A) (b : SmallStart B) :
    ∑ k ∈ range L, ‖A 0 (k+1)‖ ≤ 1/100 :=
  (simultaneous_recursion p r q a b le_rfl).1 0 (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The second power of the first letter may have arbitrary trace. Use distinct bounds in the two orders of the recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L : ℕ} {ε : ℝ} {b : Bool}

def mixedHead (b : Bool) : ℕ → ℝ
  | 0 => 2/100
  | 1 => if b then 1 else 6/100
  | _+2 => 1

def mixedTail (b : Bool) : ℕ → ℝ
  | 0 => 1/100
  | 1 => if b then 6/100 else 2/100
  | j+2 => 12/100 * 2^j

def MixedStart (A : MomentGrid) (b : Bool) :=
  A 0 0 = 1 ∧ ∀ m, ‖A (m+1) 0‖ ≤ mixedHead b m

def MixedWithin (A : MomentGrid) (b : Bool) (L k : ℕ) :=
  ∀ m, m+k ≤ L+1 → sizeTail A m k ≤ mixedTail b m

theorem mixedTail_nonneg (b : Bool) (m : ℕ) : 0 ≤ mixedTail b m := by
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedTail]
  | j+2 => rw [mixedTail]; positivity

theorem mixed_advance (b : Bool) (m : ℕ) :
    1/1000 * 2^m + (mixedHead (!b) 0 + mixedTail (!b) 1)*(mixedHead b m + mixedTail b (m+1))
      + mixedTail b 0 * mixedTail b m ≤ mixedTail b m := by
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedHead,mixedTail]
  | j+2 =>
    have a : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    change _ + (mixedHead (!b) 0 + mixedTail (!b) 1)*(mixedHead b (j+2) + mixedTail b (j+1+2))
      + mixedTail b 0 * mixedTail b (j+2) ≤ _
    cases b <;> norm_num [mixedHead,mixedTail,pow_succ] <;> linarith

theorem MixedWithin.step (p : Meets L ε A B) (q : ε ≤ 1/1000)
    (a : MixedStart A b) (d : MixedStart B (!b))
    (x : MixedWithin A b L k) (y : MixedWithin B (!b) L k) (r : k+1 ≤ L) :
    MixedWithin A b L (k+1) := by
  intro m u
  refine (p.triangular a.1 (by omega : m ≤ L) r).trans (le_trans ?_ (mixed_advance b m))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right q (by positivity)) (mul_le_mul (add_le_add (d.2 0) (y 1 (by omega)))
    (add_le_add (a.2 m) (x (m+1) (by omega))) (add_nonneg (norm_nonneg _) (tail_nonneg _ _ _))
      (add_nonneg (by norm_num [mixedHead]) (mixedTail_nonneg _ _)))) ?_
  exact mul_le_mul (x 0 (by omega)) (x m (by omega)) (tail_nonneg _ _ _) (mixedTail_nonneg _ _)

theorem mixed_zero (A : MomentGrid) (b : Bool) (L : ℕ) : MixedWithin A b L 0 := by
  intro m _
  simpa [sizeTail] using mixedTail_nonneg b m

theorem asymmetric_recursion (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) (l : k ≤ L) :
    MixedWithin A true L k ∧ MixedWithin B false L k := by
  induction k with
  | zero => exact ⟨mixed_zero _ _ _,mixed_zero _ _ _⟩
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    exact ⟨MixedWithin.step p q a d x y l,MixedWithin.step r q d a y x l⟩

theorem asymmetric_summable (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) :
    ∑ k ∈ range L, ‖A 0 (k+1)‖ ≤ 1/100 :=
  (asymmetric_recursion p r q a d le_rfl).1 0 (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Finite Parseval quadrature will be used both for screened trace errors and for the real trace of the product. -/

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
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def root (N : ℕ) := Complex.exp (2*Real.pi*Complex.I/N)
def phase (N k : ℕ) := root N ^ k

theorem primitive (p : 0 < N) : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp N p.ne'

theorem phase_norm (p : 0 < N) (k : ℕ) : ‖phase N k‖ = 1 := by
  rw [phase,norm_pow,(primitive p).norm'_eq_one p.ne',one_pow]

theorem multiply_conj (x : ℂ) : x*conj x = (↑(‖x‖^2:ℝ):ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem unit_square (u : ‖z‖ = 1) : z*conj z = 1 := by
  rw [multiply_conj,u,one_pow,Complex.ofReal_one]

theorem phase_sum (hi : i < N) (hj : j < N) :
    ∑ k ∈ range N, phase N k^i * conj (phase N k^j) = if i=j then (N:ℂ) else 0 := by
  have p : 0 < N := by omega
  by_cases e : i=j
  · subst j
    have same (k : ℕ) : phase N k ^ i * conj (phase N k ^ i) = 1 :=
      unit_square (by rw [norm_pow,phase_norm p,one_pow])
    simp only [same,sum_const,card_range,nsmul_eq_mul,mul_one,ite_true]
  let x := root N ^ i * conj (root N ^ j)
  have unit : x ^ N = 1 := by
    unfold x
    rw [mul_pow,← map_pow,pow_right_comm,pow_right_comm _ j N,
      (primitive p).pow_eq_one,one_pow,one_pow,map_one,mul_one]
  have off : x ≠ 1 := by
    intro he
    have y : root N^i = root N^j := by
      have z := congrArg (fun a => a*root N^j) he
      change root N^i * conj (root N^j) * root N^j = 1*root N^j at z
      rw [mul_assoc,mul_comm (conj _),unit_square (show ‖root N ^ j‖ = 1 from phase_norm p j),mul_one,one_mul] at z
      exact z
    exact e ((primitive p).pow_inj hi hj y)
  rw [ite_eq_right e]
  have r (k : ℕ) : phase N k^i * conj (phase N k^j) = x^k := by
    rw [phase,pow_right_comm,pow_right_comm _ k j]
    simp only [x,mul_pow,map_pow]
  simp_rw [r]
  exact (mul_eq_zero.mp ((geom_sum_mul x N).trans (by rw [unit,sub_self]))).resolve_right
    (sub_ne_zero.mpr off)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Orthogonality on the phases takes squared norm of a polynomial to the energy of its coefficients. -/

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
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def poly (n : ℕ) (f : ℕ → ℂ) (z : ℂ) := ∑ j ∈ range n, f j * z^j

theorem phase_monomial (hi : i < N) (hj : j < N) (a b : ℂ) :
    ∑ k ∈ range N, a*phase N k^i * conj (b*phase N k^j) =
      if i=j then (N:ℂ)*(a*conj b) else 0 := by
  have r (k : ℕ) : a*phase N k^i * conj (b*phase N k^j) =
      a*conj b*(phase N k^i * conj (phase N k^j)) := by rw [map_mul]; ring
  simp_rw [r]
  rw [← mul_sum,phase_sum hi hj]
  split <;> ring

theorem parseval (len : n ≤ N) (f : ℕ → ℂ) :
    ∑ k ∈ range N, ‖poly n f (phase N k)‖^2 = (N:ℝ)*∑ j ∈ range n, ‖f j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,← multiply_conj]
  simp only [poly,map_sum,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · simpa only [ite_true] using phase_monomial ((mem_range.mp hi).trans_le len)
      ((mem_range.mp hi).trans_le len) (f i) (f i)
  intro j hj h
  exact (phase_monomial ((mem_range.mp hi).trans_le len) ((mem_range.mp hj).trans_le len)
    (f i) (f j)).trans (ite_eq_right (Ne.symm h))

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
