/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctConjugateMoments
public import PowerGap.SuccinctDiscComplex
public import PowerGap.SuccinctDiscReturnStart
public import PowerGap.SuccinctFirstMoment
public import PowerGap.SuccinctProjectedSkew
public import PowerGap.SuccinctScreenRow
public import PowerGap.SuccinctShieldedRule

/-! Convert the projected error estimate to the usual scalar traces on each controlled prefix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! A pair of screened tests at the longer length gives both the short recursions and a certificate for squared trace energy. -/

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

variable {A₀ B₀ : MomentGrid} {M₀ : ℕ} {δ : ℝ}

structure Certified (N M L L₂ : ℕ) (δ : ℝ) (A B : MomentGrid) : Prop where
  early : StepMeets L δ A B
  reverse : StepMeets L δ B A
  light : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (J : E →L[ℝ] E) (V : Rot E), MixedStart A true → MixedStart B false →
      (∀ i, A 0 i = traces J V i) → Strong N M L₂ V

theorem certify {L₂ : ℕ} (w : Window N M₀ L h ε) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Z‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Z) (c : Commute J (op U))
    (v : GoodTrace N η (screen P (units4 J K)) X Z U)
    (r : GoodTrace N η (screen P (units4 J K)) Z X U⁻¹) (e : η ≤ tol)
    (cost : (L:ℝ)*ε ≤ 1) (fee : η+96*((L:ℝ)*ε) ≤ δ) (small : 2*δ ≤ 1/1000)
    (fee₂ : (N:ℝ)*(1/2:ℝ)^h + (2*(h:ℝ)+2)*(144*arcDebit h N ε) ≤ (L₂:ℝ)) :
    Certified N M₀ L L₂ (2*δ) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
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
  exact w.strong (moments_bound s x (spun_small y U)) (moments_bound s (spun_small y U) x)
    a d f (orders_cost w.length p t ep s x y cx cy c v r e) (tiny_of_step g z small a d f) fee₂

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Control a product with a conjugate of a second word. Only that second word needs a bound for its second power trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Use the first two equations unconditionally. Longer traces only need the induction hypotheses. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Read real trace energy from the commutator and mixed-product grids. -/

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

variable {A₀ B₀ : MomentGrid} {M₀ : ℕ} {δ : ℝ}

open scoped commutatorElement
variable [Nontrivial E] {L₂ : ℕ}

theorem Certified.commutator (s : ScalarList J K) (u : Commute J (op U))
    (t : Certified N M₀ L L₂ δ (startGrid J V U) (endGrid J V U)) (v : TwoTraces J V) :
    Strong N M₀ L₂ ⁅V,U⁆ := by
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
    (t : Certified N M₀ L L₂ δ (mixGrid J V W U) (flipGrid J V W U))
    (v : bias J V ≤ 1/100) (w : TwoTraces J W) : Strong N M₀ L₂ (V*U*W*U⁻¹) :=
  t.light E J _ (mix_start s v W U) (flip_start s u w V) (mix_row J V W U)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Compute the matrix obtained by weighting each skew generator by its inserted trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! After the integration identities have been summed, only the absolute value of the sum of the errors is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Use one weighted sum of the derivatives in all skew directions. The coefficients may depend on the point where the derivatives are evaluated. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! The derivative of an alternating trace is linear in its skew direction, so its weighted sum has the same trace bound as one direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

open Submodule
variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P X Y Z B S : E →L[ℝ] E} {H : I → I → E →L[ℝ] E}
  {k : ℕ} {ε : ℝ} {law : Law E}

def insertLinear (X Y B : E →L[ℝ] E) (k : ℕ) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun H := tau (B*insertions X Y H k)
  map_add' H G := by
    simp only [insertions,insertTerm,mul_add,add_mul,add_sub_add_comm,sum_add_distrib,map_add]
  map_smul' c H := by
    simp only [insertions,insertTerm,mul_smul_comm,smul_mul_assoc,← smul_sub,
      ← Finset.smul_sum,map_smul,RingHom.id_apply]

variable [Nontrivial E]

theorem joined_trace (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (k : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*altWord X (spun Z U) k)) := by
  refine ⟨fun i j U => tau (B*insertions X (spun Z U) (H i j) k),
    fun i j => (h i j).trace big dim x z b k,fun U => ?_⟩
  have t₀ := (l U).insert x (spun_small z U) b k
  change |insertLinear X (spun Z U) B k _| ≤ _ at t₀
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm (A _ _ U)] at t₀
  exact t₀

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Both orders of multiplication give the same bound on the weighted derivative of a power. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

open Submodule
variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P X Y Z B S : E →L[ℝ] E} {H : I → I → E →L[ℝ] E}
  {k : ℕ} {ε : ℝ} {law : Law E}

variable [Nontrivial E]

theorem joined_power_right (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (k : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(X*Sketch.spun Z U)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (joined_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [← alt_power,← mul_assoc B X]
    exact (joined_trace h big dim x z (mul_small b x) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

theorem joined_power_left (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (k : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*(Sketch.spun Z U*X)^k)) := by
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (joined_const ((tau_bound _).trans b)).weaken (by omega) (by positivity)
  | succ k =>
    simp_rw [tau_reverse_succ]
    exact (joined_trace h big dim x z (mul_small x b) l k).weaken (by omega)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Keep the coefficients common to all terms in the differentiated trace recurrence. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

open Submodule
variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P X Y Z B S : E →L[ℝ] E} {H : I → I → E →L[ℝ] E}
  {k : ℕ} {ε : ℝ} {law : Law E}

set_option exponentiation.threshold 25000000
variable [Nontrivial E]

theorem joined_loop_term (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (s : ‖S‖ ≤ 1) (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (i j : ℕ) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*(i+j)+10) ((i+j+2:ℝ)*(4*ε))
      (fun U => loopTerm S B X (Sketch.spun Z U) i j) := by
  have a := (adjoint.norm_map _).le.trans s
  have c := mul_small b s
  have p := (joined_power_left h big dim x z a e l i).mul (joined_trace h big dim x z c l j) big
    (fun U => trace_small a (pow_small (mul_small (spun_small z U) x) i))
    (fun U => trace_small c (alt_small x (spun_small z U) j))
  have q := (joined_trace h big dim x z a l i).mul (joined_power_right h big dim x z c e l j) big
    (fun U => trace_small a (alt_small x (spun_small z U) i))
    (fun U => trace_small c (pow_small (mul_small x (spun_small z U)) j))
  exact (p.sub q big).weaken (by omega) (le_of_eq (by ring))

theorem joined_loop_weight (h : ∀ i j, Tangent Q J K (H i j)) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (r : ∀ i, ‖R i‖ ≤ 1) (e : 0 ≤ ε) (l : ∀ U, Thin (∑ i, ∑ j, A i j U • H i j) ε) (small : k+1 ≤ momentOrder t (finrank ℝ E)) :
    Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+12) ((k+1:ℝ)*(k+2)*16*ε)
      (fun U => loopSum R B X (Sketch.spun Z U) k) := by
  have d : (↑(range (k+1)).card:ℝ) ≤ tower t 4 := by
    rw [card_range]
    exact strong_dim big ((small.trans (moment_order_le big _)).trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
  have c : (↑(univ : Finset (Fin 4)).card:ℝ) ≤ tower t 4 := by
    simpa using four_cost big
  have p (i : ℕ) (hi : i ∈ range (k+1)) (j : Fin 4) (_ : j ∈ (univ : Finset (Fin 4))) :
      Joined (fun i j => (h i j).cayley (stride t)) A t (5*k+10) ((k+2:ℝ)*(4*ε))
        (fun U => loopTerm (R j) B X (Sketch.spun Z U) i (k-i)) := by
    have u : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have a := joined_loop_term h big dim x z b (r j) e l i (k-i)
    rw [Nat.add_sub_of_le u,Nat.cast_sub u,add_sub_cancel] at a
    exact a
  have w := joined_sum (range (k+1)) (fun i hi => joined_sum univ (p i hi) c) d
  exact w.weaken le_rfl (le_of_eq (by simp only [card_range,card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A signed summation of the differentiated tests removes the square root loss in the ambient dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

variable [Nontrivial E] {c : ℝ}

set_option maxHeartbeats 1000000 in
theorem joined_collected (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 0 < c) (fit : c ≤ dR E) :
    |law.mean (fun U => loopSum (screen P (units4 J K)) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E*(tower t 465610)⁻¹ + 8*(dR E)⁻¹*((k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E/c)) := by
  let T (i j : I) := crossGen (b i) (b j)
  let H (i j : I) := tiltGen (units4 J K) P (T i j)
  let A (i j : I) (U : Rot E) := tau (B*T i j*altWord X (spun Z U) k)
  have tc (i j : I) : ‖T i j‖ ≤ 1 := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have tan (i j : I) : Tangent Q J K (H i j) := p.tangent s (cross_skew _ _) (tc i j)
  have thin (U : Rot E) : Thin (∑ i, ∑ j, A i j U • H i j) (dR E)⁻¹ :=
    tilted_trace_thin b (units4_bound s) p.bound y (alt_small x (spun_small z U) k)
  obtain ⟨v,u,w⟩ := joined_loop_weight (k := k) tan big dim x z y
    (screen_bound p.bound (units4_bound s)) (inv_nonneg.mpr (dR_nonneg E)) thin (by omega)
  refine joined_double b law _ (fun i j U => v i j U * A i j U) ?_ ?_
  · intro i j
    exact ((u i j).mul ((tan i j).trace big dim x z (mul_small y (tc i j)) k) big).mean big a
      ((tan i j).admissible _) (by omega)
  intro U
  have dp := dR_pos (E := E)
  exact (w U).trans (le_mul_of_one_le_right (by positivity) ((one_le_div cp).mpr fit))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
