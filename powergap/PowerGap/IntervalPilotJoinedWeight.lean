/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDiscAdvance
public import PowerGap.IntervalPilotDiscParseval
public import PowerGap.IntervalPilotDiscReturnTail
public import PowerGap.IntervalPilotPairedErrors
public import PowerGap.IntervalPilotProjectionCapture
public import PowerGap.IntervalPilotScreenTerm
public import PowerGap.IntervalPilotSkewExpect
public import PowerGap.PilotPrelude

/-! Sum the other factors in the convolution before adding up the rank errors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε δ : ℝ}

theorem small_tail_one (a : ∀ m i, ‖A m i‖ ≤ 1) (m : ℕ) (h : k ≤ 1) :
    sizeTail A m k ≤ 2^m := by
  refine le_trans ?_ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  interval_cases k
  · simp [sizeTail]
  simpa [sizeTail] using a m 1

theorem small_rows (a : ∀ m i, ‖A m i‖ ≤ 1) (b : ∀ m i, ‖B m i‖ ≤ 1)
    (m : ℕ) (h : k ≤ 1) : TightRows A B m k :=
  ⟨by simpa using small_tail_one a 0 h,by simpa using small_tail_one b 1 h,
   small_tail_one a m h,small_tail_one a (m+1) h⟩

theorem head_tail (a : ∀ m i, ‖A m i‖ ≤ 1) (m : ℕ) (h : n ≤ k) :
    ∑ j ∈ range (n+1), ‖A m j‖ ≤ sizeTail A m k + 1 := by
  rw [sum_range_succ']
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => norm_nonneg _)) (a _ _)

theorem screen_row (a : ∀ m i, ‖A m i‖ ≤ 1) (b : ∀ m i, ‖B m i‖ ≤ 1)
    (row : TightRows A B m k) (h : n ≤ k) (fee : (↑(n+1:ℕ):ℝ)*ε ≤ 1) :
    ∑ i ∈ range (n+1), loopPrice A B ε m i (n-i) ≤ 12*2^m := by
  have u := sum_range_reflect (fun i => ‖A m (i+1)‖) (n+1)
  have v := sum_range_reflect (fun i => ‖A (m+1) i‖) (n+1)
  rw [Nat.add_sub_cancel] at u v
  have w : ∑ i ∈ range (n+1), ‖A m (i+1)‖ ≤ sizeTail A m k + 1 := by
    rw [sum_range_succ]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun _ _ _ => norm_nonneg _)) (a _ _)
  simp only [loopPrice,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [u,v]
  obtain ⟨e,f,g,k'⟩ := row
  rw [pow_succ] at k'
  linarith only [w,head_tail a 0 h,head_tail b 1 h,head_tail a (m+1) h,e,f,g,k',fee,
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Convert the projected error estimate to the usual scalar traces on each controlled prefix. -/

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

variable {δ : ℝ}

theorem screened_coordinate (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε)
    (ep : 0 ≤ ε) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (cx : Commute J X)
    (cy : Commute J (spun Z U)) (v : GoodTrace L η (screen P (units4 J K)) X Z U)
    (cost : (L:ℝ)*ε ≤ 1) (sum : η+96*((L:ℝ)*ε) ≤ δ)
    (hm : m ≤ L) (hk : k < L)
    (h : k ≤ 1 ∨ TightRows (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) m k)
    {w : Fin 4} (lo : w = 0 ∨ w = 1) :
    ∑ j ∈ range (k+1), |coordinateError (units4 J K) X Z U m w j| ≤ δ*2^m := by
  have y := spun_small z U
  have a := moments_bound s x y
  have b := moments_bound s y x
  have row := h.elim (small_rows a b m) id
  have gr (j : ℕ) (hj : j ≤ k) : (↑(j+1:ℕ):ℝ)*ε ≤ L*ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ep
  have aux (j : ℕ) (hj : j ∈ range (k+1)) :
      |coordinateError (units4 J K) X Z U m w j| ≤
        |coordinateError (screen P (units4 J K)) X Z U m w j| + 96*ε*2^m := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have l := (screen_loop s p t ep x y cx cy lo m j).trans
      (mul_le_mul_of_nonneg_left (screen_row a b row hj' ((gr _ hj').trans cost))
        (by positivity : (0:ℝ) ≤ 8*ε))
    have c := abs_sub_abs_le_abs_sub (coordinateError (units4 J K) X Z U m w j)
      (coordinateError (screen P (units4 J K)) X Z U m w j)
    exact sub_le_iff_le_add'.mp ((c.trans l).trans_eq (by ring))
  refine (sum_le_sum aux).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  refine (add_le_add (v.partial hm w hk) le_rfl).trans ?_
  have f := (add_le_add_right (mul_le_mul_of_nonneg_left (gr k le_rfl)
    (by norm_num : (0:ℝ) ≤ 96)) η).trans sum
  linarith only [mul_le_mul_of_nonneg_right f (show 0 ≤ (2:ℝ)^m by positivity)]

theorem screened_meets (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε)
    (ep : 0 ≤ ε) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (cx : Commute J X)
    (cy : Commute J (spun Z U)) (v : GoodTrace L η (screen P (units4 J K)) X Z U)
    (cost : (L:ℝ)*ε ≤ 1) (sum : η+96*((L:ℝ)*ε) ≤ δ) :
    StepMeets L (2*δ) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
  intro m a k hk h
  rw [two_mul,add_mul]
  refine le_trans ?_ (add_le_add
    (screened_coordinate s p t ep x z cx cy v cost sum a hk h (Or.inl rfl : (0:Fin 4) = 0 ∨ (0:Fin 4) = 1))
    (screened_coordinate s p t ep x z cx cy v cost sum a hk h (Or.inr rfl : (1:Fin 4) = 0 ∨ (1:Fin 4) = 1)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← loop_equation s cx cy]
  simp only [coordinateError,units4,Matrix.cons_val_zero,Matrix.cons_val_one,adj_id,one_mul]
  exact Complex.norm_le_abs_re_add_abs_im _

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A pair of screened tests at the longer length gives both the short recursions and a certificate for squared trace energy. -/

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

structure Certified (M L : ℕ) (δ : ℝ) (A B : MomentGrid) : Prop where
  early : StepMeets L δ A B
  reverse : StepMeets L δ B A
  light : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (J : E →L[ℝ] E) (V : Rot E), MixedStart A true → MixedStart B false →
      (∀ i, A 0 i = traces J V i) → Light M V

theorem certify (w : Window N M₀ L h ε) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Z‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Z) (c : Commute J (op U))
    (v : GoodTrace N η (screen P (units4 J K)) X Z U)
    (r : GoodTrace N η (screen P (units4 J K)) Z X U⁻¹) (e : η ≤ tol)
    (cost : (L:ℝ)*ε ≤ 1) (fee : η+96*((L:ℝ)*ε) ≤ δ) (small : 2*δ ≤ 1/1000) :
    Certified M₀ L (2*δ) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
  have j := scalar_skew (scalar_cases s).1
  have b := commute_adj c j
  rw [adj_op_inv] at b
  have le := w.short.trans w.long
  have v' : GoodTrace L η (screen P (units4 J K)) X Z U :=
    fun _ a i => v.partial (a.trans le) i le
  have r' : GoodTrace L η (screen P (units4 J K)) Z X U⁻¹ :=
    fun _ a i => r.partial (a.trans le) i le
  have g := screened_meets s p t ep x y cx (commute_spun c j cy) v' cost fee
  have z := screened_meets s p t ep y x cy (commute_spun b j cx) r' cost fee
  rw [← moments_spin s c Z (spun X U⁻¹),← moments_spin s c (spun X U⁻¹) Z,spun_cancel] at z
  refine ⟨g,z,?_⟩
  intro E' _ _ _ _ J' V' a d f
  exact w.estimate (moments_bound s x (spun_small y U)) (moments_bound s (spun_small y U) x)
    a d f (orders_cost w.length p t ep s x y cx cy c v r e) (tiny_of_step g z small a d f)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control a product with a conjugate of a second word. Only that second word needs a bound for its second power trace. -/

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

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

abbrev mixGrid (J : E →L[ℝ] E) (V W U : Rot E) :=
  momentsOf J (op V) (spun (op W) U)

abbrev flipGrid (J : E →L[ℝ] E) (V W U : Rot E) :=
  momentsOf J (spun (op W) U) (op V)

theorem mix_row (J : E →L[ℝ] E) (V W U : Rot E) (m : ℕ) :
    mixGrid J V W U 0 m = traces J (V*U*W*U⁻¹) m := by
  rw [mixGrid,moments_zero,spun,adj_op_inv,traces,map_mul,map_mul,map_mul,
    mul_assoc,mul_assoc,mul_assoc]

theorem flip_col (s : ScalarList J K) (c : Commute J (op U)) (V W : Rot E) (m : ℕ) :
    flipGrid J V W U m 0 = traces J W m := by
  rw [flipGrid,moments_base,← spun_pow,ctau_spin c.eq (scalar_skew (scalar_cases s).1)]
  rfl

variable [Nontrivial E]

theorem mix_start (s : ScalarList J K) (v : bias J V ≤ 1/100) (W U : Rot E) :
    MixedStart (mixGrid J V W U) true := by
  constructor
  · rw [mixGrid,moments_base,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]
  intro m
  rw [mixGrid,moments_base]
  match m with
  | 0 =>
    rw [show 0+1 = 1 by rfl,pow_one]
    exact v.trans (by norm_num [mixedHead])
  | 1 | _+2 => exact ctau_small s (pow_small (norm_op _) _)

theorem flip_start (s : ScalarList J K) (c : Commute J (op U)) (w : TwoTraces J W) (V : Rot E) :
    MixedStart (flipGrid J V W U) false := by
  constructor
  · rw [flip_col s c,traces,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]
  intro m
  rw [flip_col s c]
  match m with
  | 0 =>
    rw [show 0+1 = 1 by rfl,traces_first]
    exact w.1
  | 1 => exact w.2
  | _+2 => exact ctau_small s (pow_small (norm_op _) _)

theorem mixed_product (s : ScalarList J K) (c : Commute J (op U)) (l : 1 ≤ L)
    (e : ε ≤ 1/1000) (p : Meets L ε (mixGrid J V W U) (flipGrid J V W U))
    (r : Meets L ε (flipGrid J V W U) (mixGrid J V W U))
    (v : bias J V ≤ 1/100) (w : TwoTraces J W) :
    ‖ctau J (op (V*U*W*U⁻¹)) - ctau J (op W) * ctau J (op V)‖ ≤ ε ∧
      ShortTail L J (V*U*W*U⁻¹) := by
  have a := mix_start s v W U
  have b := flip_start s c w V
  constructor
  · have h := p.first a.1 l
    rw [mix_row,traces_first,flip_col s c,traces_first,mixGrid,moments_base,pow_one] at h
    exact h
  simpa only [ShortTail,mix_row] using asymmetric_summable p r e a b

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use the first two equations unconditionally. Longer traces only need the induction hypotheses. -/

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

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

variable [Nontrivial E]

theorem small_mix {A : MomentGrid} (a : SmallStart A) (b : Bool) : MixedStart A b := by
  refine ⟨a.1,fun m => (a.2 m).trans ?_⟩
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedHead,headAllowance]
  | _+2 => exact le_rfl

theorem local_commutator_tail (s : ScalarList J K) (u : Commute J (op U)) (e : ε ≤ 1/1000)
    (p : StepMeets L ε (startGrid J V U) (endGrid J V U))
    (r : StepMeets L ε (endGrid J V U) (startGrid J V U)) (v : TwoTraces J V) :
    ShortTail L J ⁅V,U⁆ := by
  have a : SmallStart (startGrid J V U) := by
    apply both_start (start_init s _ _) _ _ (fun m => start_bound s _ _ m 0)
    · rw [start_col,traces_first]; exact v.1
    rw [start_col]; exact v.2
  have b : SmallStart (endGrid J V U) := by
    apply both_start (end_init s _ _) _ _ (fun m => end_bound s _ _ m 0)
    · rw [end_col_norm s u,traces_first]; exact v.1
    rw [end_col_norm s u]; exact v.2
  simpa only [ShortTail,start_row] using local_summable p r e (small_mix a true) (small_mix b false)

theorem local_commutator_step (s : ScalarList J K) (u : Commute J (op U)) (l : 2 ≤ L)
    (e : ε ≤ 1/1000) (p : StepMeets L ε (startGrid J V U) (endGrid J V U))
    (r : StepMeets L ε (endGrid J V U) (startGrid J V U)) :
    SquaresBias L ε J V ⁅V,U⁆ := by
  have h := commutator_first s u (by decide : 1 ≤ 2) (p.early l)
  refine ⟨h,?_,fun v => (local_commutator_tail s u e p r v).light⟩
  intro v
  have a := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at a
  have b : ‖ctau J (op ⁅V,U⁆)‖ ≤ 2/100 := by
    have n : 0 ≤ bias J V := norm_nonneg _
    nlinarith
  refine ⟨b,?_⟩
  rw [← start_row]
  apply (p.early l).second (start_init s _ _) le_rfl e _ _ _ (start_bound s _ _ _ _) (end_bound s _ _ _ _)
  · rw [start_col,traces_first]; exact v
  · rw [end_col_norm s u,traces_first]; exact v
  rw [start_row,traces_first]; exact b

theorem local_mixed_product (s : ScalarList J K) (c : Commute J (op U)) (l : 2 ≤ L)
    (e : ε ≤ 1/1000) (p : StepMeets L ε (mixGrid J V W U) (flipGrid J V W U))
    (r : StepMeets L ε (flipGrid J V W U) (mixGrid J V W U))
    (v : bias J V ≤ 1/100) (w : TwoTraces J W) :
    ‖ctau J (op (V*U*W*U⁻¹)) - ctau J (op W) * ctau J (op V)‖ ≤ ε ∧
      ShortTail L J (V*U*W*U⁻¹) := by
  have a := mix_start s v W U
  have b := flip_start s c w V
  constructor
  · have h := (p.early l).first a.1 (by decide)
    rw [mix_row,traces_first,flip_col s c,traces_first,mixGrid,moments_base,pow_one] at h
    exact h
  simpa only [ShortTail,mix_row] using local_summable p r e a b

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Read real trace energy from the commutator and mixed-product grids. -/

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

open scoped commutatorElement
variable [Nontrivial E]

theorem Certified.commutator (s : ScalarList J K) (u : Commute J (op U))
    (t : Certified M₀ L δ (startGrid J V U) (endGrid J V U)) (v : TwoTraces J V) :
    Light M₀ ⁅V,U⁆ := by
  have a : SmallStart (startGrid J V U) := by
    apply both_start (start_init s _ _) _ _ (fun m => start_bound s _ _ m 0)
    · rw [start_col,traces_first]; exact v.1
    rw [start_col]; exact v.2
  have b : SmallStart (endGrid J V U) := by
    apply both_start (end_init s _ _) _ _ (fun m => end_bound s _ _ m 0)
    · rw [end_col_norm s u,traces_first]; exact v.1
    rw [end_col_norm s u]; exact v.2
  exact t.light E J _ (small_mix a true) (small_mix b false) (start_row J V U)

theorem Certified.mixed (s : ScalarList J K) (u : Commute J (op U))
    (t : Certified M₀ L δ (mixGrid J V W U) (flipGrid J V W U))
    (v : bias J V ≤ 1/100) (w : TwoTraces J W) : Light M₀ (V*U*W*U⁻¹) :=
  t.light E J _ (mix_start s v W U) (flip_start s u w V) (mix_row J V W U)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A finite radius retaining at least half of every required moment while damping the discarded degrees. -/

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

set_option exponentiation.threshold 1200000
variable {t L M : ℕ}

theorem radial_point (p : 0 < M) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧ ρ^(2*M) ≤ 1/2 := by
  let x := 1/(2*(M:ℝ))
  have m : (1:ℝ) ≤ M := by exact_mod_cast p
  have q : 0 < x := by unfold x; positivity
  have b : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h : (M:ℝ)*x=1/2 := by unfold x; field_simp
  refine ⟨1-x,by linarith,by linarith,?_,?_⟩
  · have a := one_add_mul_le_pow (show -2 ≤ -x by linarith) M
    rw [sub_eq_add_neg]
    linarith only [a,h]
  have a : 2 ≤ (1+x)^(2*M) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ x) (2*M))
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h]
  have r : 0 ≤ 1-x := by linarith
  have v := mul_le_mul_of_nonneg_left a (pow_nonneg r (2*M))
  rw [← mul_pow] at v
  have k : (1-x)*(1+x) ≤ 1 := by nlinarith
  linarith only [v,pow_le_one₀ (mul_nonneg r (by positivity)) k (n := 2*M)]

theorem radius_tail (p : 0 < M) (q : (100000000:ℕ) ≤ 2^h)
    (n : N ≤ 2^h) (r : (2*M)*(3*h) ≤ N) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧ (N:ℝ)^2*ρ^N ≤ tol := by
  obtain ⟨a,u,v,l,k⟩ := radial_point p
  refine ⟨a,u,v,l,?_⟩
  have b : (N:ℝ) ≤ 2^h := by exact_mod_cast n
  have c : (100000000:ℝ) ≤ 2^h := by exact_mod_cast q
  have d : a^N ≤ (1/2)^(3*h) := by
    refine (pow_le_pow_of_le_one u v r).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) k _
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) b 2) d (by positivity) (by positivity)).trans ?_
  rw [Nat.mul_comm 3,pow_mul,div_pow,one_pow,div_pow,one_pow,tol,mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 100000000),one_mul]
  exact (mul_le_mul_of_nonneg_left c (by positivity)).trans_eq (pow_succ _ _).symm

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An explicit damping and height budget for the first-return argument. -/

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

variable {H : ℝ}

theorem quiet_size (pos : 0 < m) (room : (h+1)*m < N) (extra : m+m < N)
    (long : K ≤ m) (low : 0 ≤ ρ) (hi : ρ ≤ 1)
    (mid : ρ^(2*K) ≤ 1/2) (tail : (N:ℝ)^3 * ρ^m ≤ tol)
    (tall : H ≤ 45*N) (grid : 100000000*(N:ℝ) ≤ 2^h) :
    Quiet N m h ρ H := by
  have x : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have y : (m:ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
  have z : (K:ℝ) ≤ N := by exact_mod_cast (by omega : K ≤ N)
  have b : (m:ℝ)^2 + 1 ≤ 2*(N:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) y 2,one_le_pow₀ x (n := 2)]
  have l : (N:ℝ)^2*ρ^m ≤ tol :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ x (by decide : 2 ≤ 3)) (by positivity)).trans tail
  have f : (N:ℝ)*ρ^m ≤ tol :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ x (by decide : 2 ≠ 0)) (by positivity)).trans l
  have a := mul_le_mul_of_nonneg_right b (pow_nonneg low m)
  have c : (2*H+1)*((m:ℝ)^2+1) ≤ (91*(N:ℝ))*(2*(N:ℝ)^2) :=
    mul_le_mul (by linarith only [tall,x]) b (by positivity) (by positivity)
  unfold tol at tail l f
  refine ⟨pos,room,extra,?_,by linarith only [f],?_,by linarith only [a,l],by linarith only [tall,grid,x]⟩
  · have s := one_add_mul_le_pow (show -2 ≤ ρ-1 by linarith) (2*K)
    rw [show 1 + (ρ-1) = ρ by ring, Nat.cast_mul,Nat.cast_ofNat] at s
    have r := mul_le_mul_of_nonneg_right z (show 0 ≤ 1-ρ by linarith)
    have p : 3*ρ^m + ρ ≤ 1 := by
      apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le x)
      linarith only [f,s,mid,r]
    nlinarith only [p,mul_le_of_le_one_right low hi]
  linarith only [mul_le_mul_of_nonneg_right c (pow_nonneg low m),tail]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Choose a radius that damps the shorter truncation and retains the desired moments. -/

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

theorem return_radius (p : 0 < K) (d : K ≤ m) (x : (h+1)*m < N)
    (y : m+m < N) (n : 100000000*N ≤ 2^h) (r : (2*K)*(4*h) ≤ m) (l : 0 < b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^K ∧ (N:ℝ)^2*ρ^N ≤ tol ∧
      Quiet N m h ρ (45*(N:ℝ)/b) := by
  obtain ⟨a,u,v,k,o⟩ := radial_point p
  have w : 100000000*(N:ℝ) ≤ 2^h := by exact_mod_cast n
  have s : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have f : (N:ℝ) ≤ 2^h := by linarith only [s,w]
  have g : 100000000 ≤ (2:ℝ)^h := by linarith only [s,w]
  have j : a^m ≤ (1/2)^(4*h) := by
    refine (pow_le_pow_of_le_one u v r).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) o _
  have t : (N:ℝ)^3*a^m ≤ tol := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) f 3) j (by positivity) (by positivity)).trans ?_
    rw [Nat.mul_comm 4,pow_mul,div_pow,one_pow,div_pow,one_pow,tol,mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 100000000),one_mul]
    exact (mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (pow_succ _ _).symm
  refine ⟨a,u,v,k,?_,quiet_size (p.trans_le d) x y d u v o t
    (div_le_self (by positivity) (by exact_mod_cast l)) w⟩
  exact (mul_le_mul (pow_le_pow_right₀ s (by decide : 2 ≤ 3))
    (pow_le_pow_of_le_one u v (by omega : m ≤ N)) (by positivity) (by positivity)).trans t

set_option exponentiation.threshold 1200000
theorem return_scale {t : ℕ} (big : 6000001 ≤ t) (high : m+8 ≤ t) (b : ℕ) (l : 0 < b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^(t^m) ∧ (↑(t^(m+6):ℕ):ℝ)^2*ρ^(t^(m+6)) ≤ tol ∧
      Quiet (t^(m+6)) (t^(m+3)) (t^2) ρ (45*(↑(t^(m+6):ℕ):ℝ)/b) := by
  have p : 0 < t := by omega
  refine return_radius (by positivity) (Nat.pow_le_pow_right p (by omega)) ?_ ?_ ?_ ?_ l
  · have a : t^2+1 < t^3 := by
      have h := Nat.mul_le_mul_right (t^2) (show 3 ≤ t by omega)
      rw [pow_succ' t 2]
      have v : 0 < t^2 := by positivity
      omega
    rw [show m+6=3+(m+3) by omega,pow_add t 3]
    exact Nat.mul_lt_mul_of_pos_right a (by positivity)
  · rw [show m+6=3+(m+3) by omega,pow_add t 3,← two_mul]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by omega : 2 < t) (Nat.le_self_pow (by decide) _))
      (by positivity)
  · have k : 100000000 ≤ t^2 := by
      exact le_trans (by decide) (Nat.pow_le_pow_left big 2)
    have u : t^(m+6+2) ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    rw [mul_comm]
    refine (Nat.mul_le_mul_left _ k).trans ?_
    rwa [← pow_add]
  rw [pow_add t m 3,pow_succ' t 2]
  exact (le_of_eq (by ring : 2*t^m*(4*t^2)=t^m*(8*t^2))).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A prefix slightly beyond the square root pays for every nonlinear phase correction. -/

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

set_option exponentiation.threshold 1200000
variable {t L : ℕ}

theorem return_limit (p : 0 < L) (e : 0 ≤ ε) (l : (L:ℝ)*ε ≤ 1)
    (r : 10^30*((h:ℝ)+1)^4*(N:ℝ) ≤ (L:ℝ)^2) :
    45*(N:ℝ)/L * (2*(h:ℝ)+2) * (144*arcDebit h N ε) ≤ (N:ℝ)/5000 := by
  have f : 0 < (L:ℝ) := by positivity
  have u := mul_le_mul r l (by positivity) (by positivity)
  have v := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) N)
  unfold arcDebit firstRate tol
  field_simp
  apply le_of_mul_le_mul_right _ f
  have k : 0 ≤ ((h:ℝ)+1)^4*(N:ℝ)^2*L*ε := by positivity
  have j : 0 ≤ (N:ℝ)*(L:ℝ)^2 := by positivity
  linarith only [v,k,j]

theorem return_room (big : 6000001 ≤ t) (r : n + 16 ≤ 2*m) :
    10^30*((↑(t^2:ℕ):ℝ)+1)^4*(↑(t^n:ℕ):ℝ) ≤ (↑(t^m:ℕ):ℝ)^2 := by
  have p : 6000001 ≤ (t:ℝ) := by exact_mod_cast big
  have f : 16*10^30 ≤ (t:ℝ)^8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) p 8)
  have h : (t:ℝ)^2 + 1 ≤ 2*t^2 := by linarith only [one_le_pow₀ (by linarith : (1:ℝ) ≤ t) (n := 2)]
  simp only [Nat.cast_pow]
  have l : ((t:ℝ)^2+1)^4 ≤ (2*(t:ℝ)^2)^4 := pow_le_pow_left₀ (by positivity) h 4
  have g : 10^30*((t:ℝ)^2+1)^4 ≤ (t:ℝ)^16 := by
    linarith only [l,mul_le_mul_of_nonneg_right f (show 0 ≤ (t:ℝ)^8 by positivity)]
  refine (mul_le_mul_of_nonneg_right g (by positivity)).trans ?_
  rw [← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A prefix of order one half in logarithmic scale suffices for the nonexceptional trace conclusion at the full order. -/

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

set_option exponentiation.threshold 1200000
variable {t L M : ℕ}

def prefixDegree (m : ℕ) := m/2+14

theorem window_powers (big : 6000001 ≤ t) (low : 100 ≤ m) (high : m+8 ≤ t)
    (e : 0 ≤ ε) (l : power t (prefixDegree m)*ε ≤ 1) :
    Window (t^(m+6)) (t^m) (t^(prefixDegree m)) (t^2) ε := by
  have p : 0 < t := by omega
  have u : t^(m+6) ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  have q : prefixDegree m ≤ m := by unfold prefixDegree; omega
  have d : 0 < t^(prefixDegree m) := by positivity
  refine ⟨le_trans (by omega : 12 ≤ t) (Nat.le_self_pow (by omega) _),u,
    Nat.pow_le_pow_right p (by omega),Nat.pow_le_pow_right p q,
    pow_dvd_pow _ (by omega),d,return_limit d e l (return_room big (by unfold prefixDegree; omega)),?_⟩
  exact ⟨t^(m+3),Nat.pow_le_pow_right p (by omega),return_scale big high _ d⟩

theorem within_tol (big : 6000001 ≤ t) : (power t 2)⁻¹ ≤ tol := by
  rw [← one_div,tol]
  apply one_div_le_one_div_of_le (by norm_num)
  unfold power
  rw [Nat.cast_pow]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show (6000001:ℝ) ≤ t by exact_mod_cast big) 2)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Compute the matrix obtained by weighting each skew generator by its inserted trace. -/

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

theorem trace_unit_adjoint (M : E →L[ℝ] E) :
    ∑ i, ∑ j, realTr (M * rankOne ℝ (b i) (b j)) • rankOne ℝ (b i) (b j) =
      adjoint M := by
  have a := transpose_units b M
  simp only [rank_sandwich] at a
  simpa only [mul_rank,realTr_rank] using a

theorem trace_unit_direct (M : E →L[ℝ] E) :
    ∑ i, ∑ j, realTr (M * rankOne ℝ (b j) (b i)) • rankOne ℝ (b i) (b j) = M := by
  have a := trace_unit_adjoint b (adjoint M)
  simpa only [mul_rank,realTr_rank,adjoint_inner_right,real_inner_comm (M _),
    adjoint_adjoint] using a

theorem trace_cross_vector (M : E →L[ℝ] E) :
    ∑ i, ∑ j, realTr (M * crossGen (b i) (b j)) • crossGen (b i) (b j) =
      (1/2:ℝ) • (adjoint M - M) := by
  have a := sum_comm.trans (trace_unit_adjoint b M)
  have d := sum_comm.trans (trace_unit_direct b M)
  have v (A B : E →L[ℝ] E) :
      realTr (M * ((1/2:ℝ) • (A-B))) • ((1/2:ℝ) • (A-B)) =
        (1/4:ℝ) • ((realTr (M*A) • A-realTr (M*A) • B)-
          (realTr (M*B) • A-realTr (M*B) • B)) := by
    rw [mul_smul_comm,mul_sub,map_smul,map_sub,smul_eq_mul]
    module
  simp only [crossGen,v,sum_sub_distrib,← Finset.smul_sum,trace_unit_adjoint,
    trace_unit_direct,a,d]
  module

theorem trace_cross_thin [Nontrivial E] (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    Thin (∑ i, ∑ j, tau (X*crossGen (b i) (b j)*Y) • crossGen (b i) (b j)) (dR E)⁻¹ := by
  simp_rw [tau_comm (_ * _) Y,← mul_assoc Y X,tau_eq,mul_smul,← Finset.smul_sum,trace_cross_vector]
  have a : Thin (Y*X) 1 := fun _ h => trace_small h (mul_small y x)
  have z := ((a.adj.sub a).scale (1/2)).scale (dR E)⁻¹
  rw [abs_of_pos (inv_pos.mpr dR_pos),abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at z
  norm_num at z
  exact z

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! After the integration identities have been summed, only the absolute value of the sum of the errors is needed. -/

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

def tiltLinear (R : Fin 4 → E →L[ℝ] E) (P : E →L[ℝ] E) :
    (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun H := tiltGen R P H
  map_add' H G := by simp only [tiltGen,mul_add,add_mul,sum_add_distrib,smul_add]
  map_smul' c H := by
    simp only [tiltGen,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _

variable [Nontrivial E]

theorem tilted_trace_thin (r : ∀ i, ‖R i‖ ≤ 1) (p : ‖P‖ ≤ 1) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    Thin (∑ i, ∑ j, tau (X*crossGen (b i) (b j)*Y) •
      tiltGen R P (crossGen (b i) (b j))) (dR E)⁻¹ := by
  have h := tiltGen_thin r p (trace_cross_thin b x y)
  change Thin (tiltLinear R P _) _ at h
  simp only [map_sum,map_smul] at h
  exact h

theorem joined_double (law : Law E) (f : Rot E → ℝ)
    (g : I → I → Rot E → ℝ)
    (a : ∀ i j, |law.mean (fun U => g i j U + f U *
      localDiff R P B X (spun Z U) k (crossGen (b i) (b j)))| ≤ ε)
    (cost : ∀ U, |∑ i, ∑ j, g i j U| ≤ η) :
    |law.mean (fun U => f U * fullDiff b R P B X (spun Z U) k)| ≤
      8*dR E*ε + 8*(dR E)⁻¹*η := by
  have h := expect_double b law _ a
  have l : |law.mean (fun U => (-8*(dR E)⁻¹) * ∑ i, ∑ j, g i j U)| ≤ 8*(dR E)⁻¹*η := by
    apply expect_le_abs
    intro U
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (inv_pos.mpr dR_pos)]
    exact mul_le_mul_of_nonneg_left (cost U)
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (dR_nonneg E)))
  simp only [sum_add_distrib,mul_add,Law.mean_add,← mul_sum] at h
  have p := (abs_sub _ _).trans (add_le_add h l)
  rw [add_sub_cancel_left] at p
  simp only [fullDiff,mul_left_comm (f _) (-8*(dR E)⁻¹)] at p ⊢
  exact p

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use one weighted sum of the derivatives in all skew directions. The coefficients may depend on the point where the derivatives are evaluated. -/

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
  {I : Type} [Fintype I] {V : I → I → Rot E} {A : I → I → Rot E → ℝ}
  {m n t : ℕ} {C D : ℝ} {u v : Rot E → ℝ}

def Joined (V : I → I → Rot E) (A : I → I → Rot E → ℝ) (t m : ℕ) (D : ℝ)
    (f : Rot E → ℝ) :=
  ∃ v : I → I → Rot E → ℝ, (∀ i j, RealWord (V i j) t m f (v i j)) ∧
    ∀ U, |∑ i, ∑ j, v i j U * A i j U| ≤ D

theorem Joined.weaken (p : Joined V A t m C u) (l : m ≤ n) (c : C ≤ D) :
    Joined V A t n D u := by
  obtain ⟨w,h,b⟩ := p
  exact ⟨w,fun i j => (h i j).weaken l,fun U => (b _).trans c⟩

theorem joined_const {a : ℝ} (ha : |a| ≤ 1) :
    Joined V A t 0 0 (fun _ => a) := by
  have h := ha.trans (wordBudget_one t 0)
  exact ⟨fun _ _ _ => 0,fun _ _ => ⟨PolyTest.const _ h,Jet.const (by rwa [Real.norm_eq_abs])⟩,
    fun _ => by simp⟩

theorem Joined.mul (p : Joined V A t m C u) (q : Joined V A t n D v)
    (big : 6000001 ≤ t) (a : ∀ U, |u U| ≤ 1) (b : ∀ U, |v U| ≤ 1) :
    Joined V A t (m+n+1) (C+D) (fun U => u U*v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  refine ⟨fun i j U => w i j U*v U+u U*z i j U,
    fun i j => (h i j).mul (k i j) big,fun U => ?_⟩
  simp only [add_mul,sum_add_distrib,mul_right_comm (w _ _ U) (v U),
    mul_assoc (u U),← sum_mul,← mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b _)).trans (c _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (a _)).trans (d _)

theorem Joined.sub (p : Joined V A t m C u) (q : Joined V A t m D v)
    (big : 6000001 ≤ t) : Joined V A t (m+1) (C+D) (fun U => u U-v U) := by
  obtain ⟨w,h,c⟩ := p
  obtain ⟨z,k,d⟩ := q
  refine ⟨fun i j U => w i j U-z i j U,fun i j => (h i j).sub (k i j) big,fun U => ?_⟩
  simp only [sub_mul,sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add (c _) (d _))

theorem joined_sum {R : Type} (a : Finset R) {x : R → Rot E → ℝ}
    (p : ∀ r ∈ a, Joined V A t m C (x r)) (c : (a.card:ℝ) ≤ tower t 4) :
    Joined V A t (m+1) (a.card*C) (fun U => ∑ r ∈ a, x r U) := by
  choose! w h b using p
  refine ⟨fun i j U => ∑ r ∈ a, w r i j U,fun i j =>
    real_word_sum a (fun r hr => h r hr i j) c,fun U => ?_⟩
  simp only [sum_mul]
  simp_rw [sum_comm (s := univ) (t := a)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum fun i hi => b i hi U).trans_eq (by simp)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
