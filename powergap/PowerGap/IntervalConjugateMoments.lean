/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalFirstMoment
public import PowerGap.PilotPrelude
public import PowerGap.WeightedRows

/-! One support point with simultaneous control of the residuals in both orientations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

def coordinateError (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E)
    (m : ℕ) (i : Fin 4) (k : ℕ) : ℝ :=
  loopSum R (adjoint (R i)*X^(m+1)) X (spun Z U) k

def sumErrors (L : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :=
  ∑ m ∈ range (L+1), rowWeight m * ∑ i, ∑ k ∈ range L, (coordinateError R X Z U m i k)^2

theorem sumErrors_nonneg (L : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :
    0 ≤ sumErrors L R X Z U :=
  sum_nonneg fun m _ => mul_nonneg (rowWeight_pos m).le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem atom_witness {f : Rot E → ℝ} (h : law.mean f ≤ ε) :
    ∃ x ∈ law.atoms, f x.2 ≤ ε := by
  have ne : law.atoms.Nonempty := by
    by_contra! e
    have u := law.total
    simp [e] at u
  obtain ⟨x,a,b⟩ := exists_min_image law.atoms (fun y => f y.2) ne
  refine ⟨x,a,le_trans ?_ h⟩
  conv_lhs => rw [← law.mean_const (f x.2)]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (b y hy) (law.pos y hy)

variable [Nontrivial E]

theorem error_expectation (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E)) :
    law.mean (sumErrors L (units4 J K) X Z) ≤
      2*(4*(L*(1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹))) := by
  have aux (m : ℕ) (i : Fin 4) (k : ℕ) (u : k ∈ range L) :
      law.mean (fun U => (coordinateError (units4 J K) X Z U m i k)^2) ≤
        1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹ := by
    have l := mem_range.mp u
    have r := mul_small ((adjoint.norm_map _).le.trans (units4_bound s i)) (pow_small x (m+1))
    refine (trace_residual_square (k := k) big dim a s x z r (by omega)).trans ?_
    have h := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have b := dR_nonneg E
    gcongr
    exact_mod_cast l
  unfold sumErrors
  simp_rw [expect_sum,weighted_mean,expect_sum]
  apply rowWeight_bound
  · have := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have := dR_nonneg E
    positivity
  intro m
  refine (sum_le_sum fun i _ =>
    sum_le_sum fun k hk => aux m i k hk).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

theorem sample_errors (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E)) :
    ∃ u ∈ law.atoms,
      sumErrors L (units4 J K) X Z u.2 + sumErrors L (units4 J K) Z X u.2⁻¹ ≤
        2*(2*(4*(L*(1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+1)*(dR E)⁻¹)))) := by
  apply atom_witness (f := fun U => sumErrors L (units4 J K) X Z U +
    sumErrors L (units4 J K) Z X U⁻¹)
  rw [Law.mean_add,rev,two_mul]
  exact add_le_add (error_expectation big dim a s x z small)
    (error_expectation big dim a s z x small)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Apply the collective bound to the weighted variance and allow a saving in each precision budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem discounted_cost (big : 6000001 ≤ t)
    {i s h l : ℕ} {d r : ℝ} (hi : power t i ≤ d) (lo : r ≤ (power t l)⁻¹)
    (room : h*4+s*2 < i+l) :
    ((power t s)^2*power t h) * (2*(2*(4*(power t h*(1024*power t h^2*
      (r+(power t l)⁻¹)*d⁻¹))))) ≤ 1/2 := by
  have p := (power_pos big _).trans_le hi
  have lp := power_pos big l
  have u : (r+(power t l)⁻¹)*power t l ≤ 2 := by
    rw [add_mul,inv_mul_cancel₀ lp.ne']
    have e := mul_le_mul_of_nonneg_right lo lp.le
    rw [inv_mul_cancel₀ lp.ne'] at e
    linarith only [e]
  have hp := power_pos big h
  have sp := power_pos big s
  have a : (power t h)^4 = power t (h*4) := by simp only [power,Nat.cast_pow,pow_mul]
  have b : (power t s)^2 = power t (s*2) := by simp only [power,Nat.cast_pow,pow_mul]
  have w := power_gain big room (by norm_num : (65536:ℝ) ≤ 6000001)
  rw [← power_mul,← a,← b,← power_mul] at w
  apply le_of_mul_le_mul_right _ p
  simp only [mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  apply le_of_mul_le_mul_right _ lp
  linarith only [w,mul_le_mul_of_nonneg_right hi lp.le,mul_le_mul_of_nonneg_left u
    (show 0 ≤ 32768*(power t h)^4*(power t s)^2 by positivity)]

variable [Nontrivial E]

theorem fast_expectation {c : ℝ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c^2 ≤ dR E) :
    law.mean (sumErrors L (units4 J K) X Z) ≤
      2*(4*(L*(1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+c⁻¹)*(dR E)⁻¹))) := by
  have cp' := zero_lt_one.trans_le cp
  have aux (m : ℕ) (i : Fin 4) (k : ℕ) (u : k ∈ range L) :
      law.mean (fun U => (coordinateError (units4 J K) X Z U m i k)^2) ≤
        1024*(L:ℝ)^2*(squareRank (dR Q) (dR E)+c⁻¹)*(dR E)⁻¹ := by
    have l := mem_range.mp u
    have r := mul_small ((adjoint.norm_map _).le.trans (units4_bound s i)) (pow_small x (m+1))
    refine (sharp_loop_square (k := k) big dim a s x z r (by omega) cp fit).trans ?_
    have h := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have b := dR_nonneg E
    gcongr
    exact_mod_cast l
  unfold sumErrors
  simp_rw [expect_sum,weighted_mean,expect_sum]
  apply rowWeight_bound
  · have := squareRank_nonneg (r := dR Q) (dR_nonneg E)
    have := dR_nonneg E
    positivity
  intro m
  refine (sum_le_sum fun i _ =>
    sum_le_sum fun k hk => aux m i k hk).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The aggregate error up to the adaptive degree and the first moment get separate precision budgets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t : ℕ} {d r : ℝ}

theorem test_orders (big : 6000001 ≤ t) (d : ℕ) :
    10*t^(powerLength t d+6) + 17 ≤ momentOrder t d := by
  have p : 1 ≤ t^(powerLength t d+6) := Nat.one_le_pow _ _ (by omega)
  have e : 27*t^(powerLength t d+6) ≤ t^(powerLength t d+6+1) := by
    rw [pow_succ' t (powerLength t d+6)]
    exact Nat.mul_le_mul_right _ (by omega)
  exact le_trans (by omega : 10*t^(powerLength t d+6) + 17 ≤ 27*t^(powerLength t d+6))
    (e.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem square_loss {l : ℝ} :
    2*(2*(4*(l*(1024*l^2*(r+1)*d⁻¹)))) * l ≤
      16384*l^4*(r+1)*d⁻¹ := by
  exact le_of_eq (by ring)

theorem moment_sample_cost (big : 6000001 ≤ t)
    {i s h : ℕ} {d r : ℝ} (hi : power t i ≤ d) (lo : r ≤ power t 0)
    (room : h*4+s*2 < i) :
    ((power t s)^2*power t h) * (2*(2*(4*(power t h*(1024*power t h^2*(r+1)*d⁻¹))))) ≤
      1/2 := by
  have p := (power_pos big _).trans_le hi
  have u : r+1 ≤ 2 := by
    simp only [power,pow_zero,Nat.cast_one] at lo
    linarith only [lo]
  have hp := power_pos big h
  have sp := power_pos big s
  have a : (power t h)^4 = power t (h*4) := by simp only [power,Nat.cast_pow,pow_mul]
  have b : (power t s)^2 = power t (s*2) := by simp only [power,Nat.cast_pow,pow_mul]
  have w := power_gain big room (by norm_num : (65536:ℝ) ≤ 6000001)
  rw [← power_mul,← a,← b] at w
  apply le_of_mul_le_mul_right _ p
  simp only [mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  linarith only [w,hi,mul_le_mul_of_nonneg_left u
    (show 0 ≤ 32768*(power t h)^4*(power t s)^2 by positivity)]

theorem read_price (big : 6000001 ≤ t) {u : ℝ} {s L : ℕ}
    (h : ((power t s)^2*(L:ℝ))*u ≤ 1) :
    u*(L:ℝ) ≤ ((power t s)⁻¹)^2 := by
  rw [inv_pow,← one_div,le_div_iff₀ (pow_pos (power_pos big _) 2)]
  exact le_trans (le_of_eq (by ring)) h

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Control both orientations at each scale and select the same word at two scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

def bothErrors (L : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :=
  sumErrors L R X Z U + sumErrors L R Z X U⁻¹

def scaledErrors (t h s : ℕ) (R : Fin 4 → E →L[ℝ] E) (X Z : E →L[ℝ] E) (U : Rot E) :=
  ((power t s)^2*power t h)*bothErrors (t^h) R X Z U

theorem scaledErrors_nonneg (big : 6000001 ≤ t) (h s : ℕ) :
    0 ≤ scaledErrors t h s R X Z U :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (power_pos big _).le)
    (add_nonneg (sumErrors_nonneg _ _ _ _ _) (sumErrors_nonneg _ _ _ _ _))

variable [Nontrivial E]

theorem scaledErrors_mean {i h l u : ℕ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*t^h+17 ≤ momentOrder t (finrank ℝ E))
    (hi : power t i ≤ dR E) (fit : (power t u)^2 ≤ dR E)
    (lo : squareRank (dR Q) (dR E) ≤ (power t u)⁻¹)
    (room : h*4+l*2 < i+u) :
    law.mean (scaledErrors t h l (units4 J K) X Z) ≤ 1/2 := by
  unfold scaledErrors
  rw [weighted_mean]
  refine le_trans ?_ (discounted_cost big hi lo room)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (power_pos big _).le)
  unfold bothErrors
  rw [Law.mean_add,rev,two_mul]
  exact add_le_add (fast_expectation big dim a s x z small (power_one big _) fit)
    (fast_expectation big dim a s z x small (power_one big _) fit)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem one_atom_pair {f g : Rot E → ℝ}
    (u : ∀ x, 0 ≤ f x) (v : ∀ x, 0 ≤ g x)
    (hf : law.mean f ≤ 1/2) (hg : law.mean g ≤ 1/2) :
    ∃ a ∈ law.atoms, f a.2 ≤ 1 ∧ g a.2 ≤ 1 := by
  have z := add_le_add hf hg
  rw [← Law.mean_add] at z
  obtain ⟨a,b,h⟩ := atom_witness z
  exact ⟨a,b,by linarith only [h,v a.2],by linarith only [h,u a.2]⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! For short rows it suffices to retain a positive power saving after the rank contribution. The exceptional rank may exceed the square root of the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
set_option exponentiation.threshold 25000000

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

theorem relaxed_errors {i h l u : ℕ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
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
end BGT.Gap.Power.Rotations.Interval
end

/-! A single sampled word with all the small errors, including the swapped equations for its inverse. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
set_option exponentiation.threshold 25000000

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
end BGT.Gap.Power.Rotations.Interval
end

/-! Two real traces combine into one complex number. The imaginary coordinate vanishes in the real case and on the quaternionic commutant. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The two trace coordinates of a contraction lie in the closed unit disk. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! For a matrix commuting with the first imaginary unit only the first two scalar coordinates are needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The two real residuals equal the real and imaginary parts of a convolution of scalar moments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Reversibility gives the two convolution bounds for exactly the same pair of matrices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end
