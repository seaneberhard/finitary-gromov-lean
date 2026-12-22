/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotDiscOrders
public import PowerGap.IntervalPilotDiscParseval
public import PowerGap.PilotPrelude

/-! The first and second equations applied before the summability induction. The rough bound on the second moment uses only the unitarity bounds on the mixed moments. -/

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

theorem Meets.single (p : Meets L ε A B) (a : m ≤ L) (u : k < L) :
    ‖loopDefect A B m k‖ ≤ ε*2^m :=
  le_trans (single_le_sum (f := fun n => ‖loopDefect A B m n‖)
    (fun _ _ => norm_nonneg _) (mem_range.mpr u)) (p _ a)

theorem Meets.first (p : Meets L ε A B) (a : A 0 0 = 1) (u : 1 ≤ L) :
    ‖A 0 1 - B 1 0 * A 1 0‖ ≤ ε := by
  simpa [loopDefect,convolutionTerm,a] using p.single (Nat.zero_le _) (by omega : 0 < L)

theorem degree_two (a : A 0 0 = 1) (B : MomentGrid) :
    A 0 2 = loopDefect A B 0 1 + B 1 0 * A 1 1 + B 1 1 * A 1 0 - A 0 1 * A 0 1 := by
  simp [loopDefect,sum_range_succ,convolutionTerm,a]
  ring

theorem Meets.second (p : Meets L ε A B) (a : A 0 0 = 1) (u : 2 ≤ L)
    (e : ε ≤ 1/1000) (x : ‖A 1 0‖ ≤ 1/100) (y : ‖B 1 0‖ ≤ 1/100)
    (z : ‖A 0 1‖ ≤ 2/100) (r : ‖A 1 1‖ ≤ 1) (s : ‖B 1 1‖ ≤ 1) :
    ‖A 0 2‖ ≤ 6/100 := by
  have d := p.single (Nat.zero_le _) (by omega : 1 < L)
  rw [pow_zero,mul_one] at d
  rw [degree_two a B]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (d.trans e)
      ((norm_mul_le _ _).trans (mul_le_mul y r (norm_nonneg _) (by norm_num)))))
        ((norm_mul_le _ _).trans (mul_le_mul s x (norm_nonneg _) (by norm_num)))))
          ((norm_mul_le _ _).trans (mul_le_mul z z (norm_nonneg _) (by norm_num)))).trans ?_)
  norm_num

theorem both_start (a : A 0 0 = 1) (x : ‖A 1 0‖ ≤ 2/100) (y : ‖A 2 0‖ ≤ 6/100)
    (h : ∀ m, ‖A m 0‖ ≤ 1) : SmallStart A := by
  refine ⟨a,?_⟩
  rintro (_ | _ | m)
  · exact x
  · exact y
  exact h _

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The two orders for a group commutator. The initial column is the sequence of power traces or its complex conjugate. -/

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

def traces (J : E →L[ℝ] E) (V : Rot E) (m : ℕ) := ctau J ((op V)^m)

def bias (J : E →L[ℝ] E) (V : Rot E) := ‖ctau J (op V)‖

def startGrid (J : E →L[ℝ] E) (V U : Rot E) :=
  momentsOf J (op V) (spun (adjoint (op V)) U)

def endGrid (J : E →L[ℝ] E) (V U : Rot E) :=
  momentsOf J (spun (adjoint (op V)) U) (op V)

theorem traces_first (J : E →L[ℝ] E) (V : Rot E) : traces J V 1 = ctau J (op V) := by
  rw [traces,pow_one]

theorem start_row (J : E →L[ℝ] E) (V U : Rot E) (m : ℕ) :
    startGrid J V U 0 m = traces J ⁅V,U⁆ m := by
  rw [startGrid,moments_zero,spun,adj_op_inv,adj_op_inv,traces,commutatorElement_def,
    map_mul,map_mul,map_mul,mul_assoc,mul_assoc,mul_assoc]

theorem start_col (J : E →L[ℝ] E) (V U : Rot E) (m : ℕ) :
    startGrid J V U m 0 = traces J V m := moments_base _ _ _ _

theorem end_col (s : ScalarList J K) (u : Commute J (op U)) (V : Rot E) (m : ℕ) :
    endGrid J V U m 0 = conj (traces J V m) := by
  have h := scalar_skew (scalar_cases s).1
  rw [endGrid,moments_base,← spun_pow,ctau_spin u.eq h,traces,← ctau_adj h,
    adj_op_inv,← map_pow,← map_pow,adj_op_inv,inv_pow]

theorem end_col_norm (s : ScalarList J K) (u : Commute J (op U)) (V : Rot E) (m : ℕ) :
    ‖endGrid J V U m 0‖ = ‖traces J V m‖ := by rw [end_col s u,Complex.norm_conj]

theorem start_bound (s : ScalarList J K) (V U : Rot E) (m k : ℕ) :
    ‖startGrid J V U m k‖ ≤ 1 :=
  moments_bound s (norm_op V) (spun_small (by rw [adj_op_inv]; exact norm_op _) U) _ _

theorem end_bound (s : ScalarList J K) (V U : Rot E) (m k : ℕ) :
    ‖endGrid J V U m k‖ ≤ 1 :=
  moments_bound s (spun_small (by rw [adj_op_inv]; exact norm_op _) U) (norm_op V) _ _

variable [Nontrivial E]

theorem start_init (s : ScalarList J K) (V U : Rot E) : startGrid J V U 0 0 = 1 := by
  rw [start_col,traces,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]

theorem end_init (s : ScalarList J K) (V U : Rot E) : endGrid J V U 0 0 = 1 := by
  rw [endGrid,moments_base,pow_zero,ctau_one (scalar_skew (scalar_cases s).1)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! On each good phase the real trace generating function is small. The zeroth moment is omitted. -/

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

variable {A₀ B₀ : MomentGrid}

def coeff (V : Rot E) (j : ℕ) := tau (op (V^(j+1)))
def signal (N : ℕ) (V : Rot E) (z : ℂ) := z*realPoly N (coeff V) z

theorem coeff_le (V : Rot E) (J : E →L[ℝ] E) (j : ℕ) :
    |coeff V j| ≤ ‖traces J V (j+1)‖ := by
  rw [coeff,traces,← map_pow op]
  exact Complex.abs_re_le_norm (ctau J (op (V^(j+1))))

theorem coeff_dom (r : ∀ i, A₀ 0 i = traces J V i) :
    dominated (coeff V) (fun j => A₀ 0 (j+1)) := by
  intro c n
  simp_rw [r,traces,← map_pow op]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp [coeff,Complex.re_sum,ctau]

theorem signal_control (r : ∀ i, A₀ 0 i = traces J V i) (f : Bounded A₀)
    (v : Both N A₀ true z) (d : ‖z‖^N ≤ tol) :
    ‖signal N V z‖ ≤ 1/40 := by
  have aux {u : ℂ} (w : Round N A₀ true u) (p : ‖u‖^N ≤ tol) :
      ‖u‖*‖poly N (fun j => A₀ 0 (j+1)) u‖ ≤ 1/80 := by
    rw [← norm_mul,← rowNext,endpoint]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow]
    refine (add_le_add (w 0 (by omega))
      ((mul_le_of_le_one_left (by positivity) (f 0 N)).trans p)).trans ?_
    norm_num [mixedTail,tol]
  rw [signal,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((coeff_dom r).bound N z) (norm_nonneg _)).trans ?_
  have d' := aux v.2 (by rw [Complex.norm_conj]; exact d)
  rw [Complex.norm_conj] at d'
  rw [mul_add]
  exact (add_le_add (aux v.1 d) d').trans (by norm_num)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The radial bootstrap succeeds simultaneously on all phases outside an exceptional set of known weight. -/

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

variable {A₀ B₀ : MomentGrid}

theorem small_inside (p : 1 ≤ N) (r : ‖z‖ ≤ ρ) (d : (N:ℝ)^2*ρ^N ≤ tol) :
    (N:ℝ)^2*‖z‖^N ≤ tol ∧ ‖z‖^N ≤ tol := by
  have l : 1 ≤ (N:ℝ) := by exact_mod_cast p
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) r N)
    (sq_nonneg (N:ℝ))).trans d
  exact ⟨h,(le_mul_of_one_le_left (by positivity) (one_le_pow₀ l)).trans h⟩

theorem good_signal (p : 12 ≤ N) (f : Bounded A₀) (g : Bounded B₀)
    (a : MixedStart A₀ true) (d : MixedStart B₀ false) (r : ∀ i, A₀ 0 i = traces J V i)
    (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : (N:ℝ)^2*ρ^N ≤ tol) (unit : ‖w‖ = 1)
    (reg : ∀ z, OnRadius w z → ordered N A₀ B₀ z) :
    ‖signal N V (ρ*w)‖ ≤ 1/40 := by
  have m : ‖(ρ:ℂ)*w‖ = ρ := by rw [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
  have u := (small_inside (by omega) m.le k).2
  refine signal_control r f (travel p f g a d e j (m ▸ u) unit ?_) u
  intro z hz s
  have t := (small_inside (by omega) s k).1
  exact ⟨(reg z hz).1 t,(reg z hz).2 t⟩

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Recover a square-sum estimate on a shorter prefix by finite Parseval quadrature. -/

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

omit [FiniteDimensional ℝ E] in
theorem power_eval (N : ℕ) (V : Rot E) (ρ : ℝ) (z : ℂ) :
    signal N V (ρ*z) = z * poly N (fun i => (↑(ρ^(i+1)*coeff V i):ℂ)) z := by
  unfold signal realPoly poly
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,pow_succ]
  ring

omit [FiniteDimensional ℝ E] in
theorem signal_energy (N : ℕ) (V : Rot E) (ρ : ℝ) :
    ∑ k ∈ range N, ‖signal N V (ρ*phase N k)‖^2 =
      (N:ℝ)*∑ i ∈ range N, (ρ^(i+1)*coeff V i)^2 := by
  have r := parseval (N := N) le_rfl (fun i => (↑(ρ^(i+1)*coeff V i):ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at r
  refine Eq.trans (sum_congr rfl fun k hk => ?_) r
  rw [power_eval,norm_mul,phase_norm ((Nat.zero_le k).trans_lt (mem_range.mp hk)),one_mul]

def Light (L : ℕ) (V : Rot E) := ∑ i ∈ range L, coeff V i ^ 2 ≤ 1/100

omit [FiniteDimensional ℝ E] in
theorem signal_light (p : 0 < N) (d : L ≤ N) (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : 1/2 ≤ ρ^L)
    (small : ∑ i ∈ range N, ‖signal N V (ρ*phase N i)‖^2 ≤ (N:ℝ)/400) :
    Light L V := by
  rw [signal_energy] at small
  have a : ∑ i ∈ range N, (ρ^(i+1)*coeff V i)^2 ≤ 1/400 := by
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
    exact small.trans_eq (by ring)
  have b := (sum_le_sum_of_subset_of_nonneg (range_mono d) (fun _ _ _ => sq_nonneg _)).trans a
  have c (i : ℕ) (hi : i ∈ range L) :
      (1/2:ℝ)^2 * coeff V i ^ 2 ≤ (ρ^(i+1)*coeff V i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (k.trans (pow_le_pow_of_le_one e j (mem_range.mp hi))) 2) (sq_nonneg _)
  have h := (sum_le_sum c).trans b
  rw [← mul_sum] at h
  unfold Light
  linarith only [h]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One commutator squares the bias up to a small complex error. Further conclusions hold if the first one or two traces start small. -/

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

def TwoTraces (J : E →L[ℝ] E) (V : Rot E) : Prop :=
  bias J V ≤ 2/100 ∧ ‖traces J V 2‖ ≤ 6/100

def ShortTail (L : ℕ) (J : E →L[ℝ] E) (V : Rot E) : Prop :=
  ∑ k ∈ range L, ‖traces J V (k+1)‖ ≤ 1/100

theorem ShortTail.light (h : ShortTail L J V) : Disc.Light L V := by
  refine (sum_le_sum ?_).trans (show ∑ k ∈ range L, ‖traces J V (k+1)‖ ≤ 1/100 from h)
  intro k _
  have g : |Disc.coeff V k| ≤ 1 := (tau_bound _).trans (norm_op _)
  rw [← sq_abs,sq]
  exact (mul_le_of_le_one_left (abs_nonneg _) g).trans (Disc.coeff_le V J k)

structure SquaresBias (L : ℕ) (ε : ℝ) (J : E →L[ℝ] E) (V W : Rot E) : Prop where
  first : ‖ctau J (op W) - ((bias J V)^2:ℝ)‖ ≤ ε
  second : bias J V ≤ 1/100 → TwoTraces J W
  tail : TwoTraces J V → Disc.Light L W

theorem SquaresBias.upper (p : SquaresBias L ε J V W) :
    bias J W ≤ (bias J V)^2 + ε := by
  have a := (norm_sub_norm_le _ _).trans p.first
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at a
  exact (sub_le_iff_le_add'.mp a)

theorem SquaresBias.real (p : SquaresBias L ε J V W) :
    (bias J V)^2 - ε ≤ tau (op W) := by
  have a := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans p.first)
  rw [Complex.sub_re,Complex.ofReal_re,ctau_re] at a
  linarith

theorem real_le_bias (J : E →L[ℝ] E) (V : Rot E) : tau (op V) ≤ bias J V :=
  (le_abs_self _).trans (Complex.abs_re_le_norm (ctau J (op V)))

theorem SquaresBias.lower (p : SquaresBias L ε J V W) :
    (bias J V)^2 - ε ≤ bias J W := p.real.trans (real_le_bias _ _)

variable [Nontrivial E]

theorem commutator_first (s : ScalarList J K) (u : Commute J (op U)) (l : 1 ≤ L)
    (p : Meets L ε (startGrid J V U) (endGrid J V U)) :
    ‖ctau J (op ⁅V,U⁆) - ((bias J V)^2:ℝ)‖ ≤ ε := by
  have a := p.first (start_init s _ _) l
  rw [start_row,end_col s u,start_col,traces_first,traces_first,mul_comm,
    Complex.mul_conj,← Complex.sq_norm] at a
  exact a

theorem commutator_tail (s : ScalarList J K) (u : Commute J (op U)) (e : ε ≤ 1/1000)
    (p : Meets L ε (startGrid J V U) (endGrid J V U))
    (r : Meets L ε (endGrid J V U) (startGrid J V U)) (v : TwoTraces J V) :
    ShortTail L J ⁅V,U⁆ := by
  have a : SmallStart (startGrid J V U) := by
    apply both_start (start_init s _ _) _ _ (fun m => start_bound s _ _ m 0)
    · rw [start_col,traces_first]; exact v.1
    rw [start_col]; exact v.2
  have b : SmallStart (endGrid J V U) := by
    apply both_start (end_init s _ _) _ _ (fun m => end_bound s _ _ m 0)
    · rw [end_col_norm s u,traces_first]; exact v.1
    rw [end_col_norm s u]; exact v.2
  simpa only [ShortTail,start_row] using moments_summable p r e a b

theorem commutator_step (s : ScalarList J K) (u : Commute J (op U)) (l : 2 ≤ L)
    (e : ε ≤ 1/1000) (p : Meets L ε (startGrid J V U) (endGrid J V U))
    (r : Meets L ε (endGrid J V U) (startGrid J V U)) :
    SquaresBias L ε J V ⁅V,U⁆ := by
  have h := commutator_first s u (by omega : 1 ≤ L) p
  refine ⟨h,?_,fun v => (commutator_tail s u e p r v).light⟩
  intro v
  have a := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at a
  have b : ‖ctau J (op ⁅V,U⁆)‖ ≤ 2/100 := by
    have n : 0 ≤ bias J V := norm_nonneg _
    nlinarith
  refine ⟨b,?_⟩
  rw [← start_row]
  apply p.second (start_init s _ _) l e _ _ _ (start_bound s _ _ _ _) (end_bound s _ _ _ _)
  · rw [start_col,traces_first]; exact v
  · rw [end_col_norm s u,traces_first]; exact v
  rw [start_row,traces_first]; exact b

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Normalized Hilbert-Schmidt coordinates and the trace description of their inner product. -/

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

open TensorProduct

def frame (X : E →L[ℝ] E) : E ⊗[ℝ] E := (√(dR E))⁻¹ • vec X

theorem vec_trace (X Y : E →L[ℝ] E) :
    ⟪vec X,vec Y⟫ = realTr (adjoint X*Y) := by
  let b := stdOrthonormalBasis ℝ E
  rw [pair_inner b,mat_vec,mat_vec,realTr_basis b]
  apply sum_congr rfl
  intro i _
  change _ = ⟪adjoint X (Y (b i)),b i⟫
  rw [adjoint_inner_left,real_inner_comm]

theorem vec_square (X : E →L[ℝ] E) :
    ‖vec X‖^2 = realTr (adjoint X*X) := by
  rw [← real_inner_self_eq_norm_sq,vec_trace]

theorem frame_inner (X Y : E →L[ℝ] E) :
    ⟪frame X,frame Y⟫ = tau (adjoint X*Y) := by
  unfold frame
  erw [real_inner_smul_left (vec X) _ (√(dR E))⁻¹,real_inner_smul_right (vec X) (vec Y),vec_trace,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt (dR_nonneg E),tau_eq]

theorem frame_square (X : E →L[ℝ] E) : ‖frame X‖^2 = tau (adjoint X*X) := by
  rw [← real_inner_self_eq_norm_sq,frame_inner]

theorem frame_sub (X Y : E →L[ℝ] E) : frame (X-Y) = frame X - frame Y := by
  rw [frame,frame,frame,vec_sub,smul_sub]

theorem frame_small (X : E →L[ℝ] E) : ‖frame X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frame_square,sq]
  refine (le_abs_self _).trans ((tau_bound _).trans ((norm_mul_le _ _).trans ?_))
  rw [adjoint.norm_map]

theorem frame_pair (U V : Rot E) :
    ⟪frame (op U),frame (op V)⟫ = tau (op (U⁻¹*V)) := by
  rw [frame_inner,adj_op_inv,map_mul op]

variable [Nontrivial E]

theorem frame_unit (U : Rot E) : ‖frame (op U)‖ = 1 := by
  have a : ‖frame (op U)‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,frame_pair,inv_mul_cancel,map_one,tau_one]
  nlinarith [norm_nonneg (frame (op U))]

theorem vec_to_frame (X : E →L[ℝ] E) : vec X = √(dR E) • frame X := by
  rw [frame,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos_of_pos dR_pos).ne',one_smul]

theorem frame_large (X : E →L[ℝ] E) : ‖X‖ ≤ √(dR E)*‖frame X‖ := by
  have m := mat_op (vec X)
  rw [mat_vec,vec_to_frame,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at m
  exact m

theorem vec_scale (X : E →L[ℝ] E) : ‖vec X‖^2 = dR E*‖frame X‖^2 := by
  rw [vec_to_frame,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (dR_nonneg _)]

omit [Nontrivial E] in
theorem frame_left (U : Rot E) (X : E →L[ℝ] E) : ‖frame (op U * X)‖ = ‖frame X‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [frame_square,frame_square,transpose_mul,mul_assoc,← mul_assoc (adjoint (op U)),
      adj_op_inv,← map_mul op,inv_mul_cancel,map_one,one_mul]

omit [Nontrivial E] in
theorem frame_right (U : Rot E) (X : E →L[ℝ] E) : ‖frame (X * op U)‖ = ‖frame X‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [frame_square,frame_square,transpose_mul,mul_assoc,tau_comm (adjoint (op U)),
      mul_assoc,mul_assoc,adj_op_inv,← map_mul op,mul_inv_cancel,map_one,mul_one]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First returns of the normalized identity to its own span. -/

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


def away (V : Rot E) : ℕ → E →L[ℝ] E
  | 0 => 1
  | n+1 => op V*away V n - tau (op V*away V n) • (1 : E →L[ℝ] E)

def visit (V : Rot E) (n : ℕ) := tau (op V*away V n)

variable [Nontrivial E]

theorem away_trace (V : Rot E) (n : ℕ) : tau (away V (n+1)) = 0 := by
  rw [away,map_sub,map_smul,tau_one,smul_eq_mul,mul_one,sub_self]

theorem split_frame (C : E →L[ℝ] E) :
    ‖frame (C - tau C • (1 : E →L[ℝ] E))‖^2 + (tau C)^2 = ‖frame C‖^2 := by
  have a : frame (tau C • (1 : E →L[ℝ] E)) = tau C • frame (1 : E →L[ℝ] E) := by
    rw [frame,vec_smul,smul_comm,← frame]
  rw [frame_sub,a,norm_sub_sq_real]
  erw [real_inner_smul_right (frame C) (frame (1:E →L[ℝ] E)),real_inner_comm,frame_inner,
    adjoint_one,one_mul]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,frame_square (1 : E →L[ℝ] E),adjoint_one,one_mul,tau_one]
  ring

theorem away_square (V : Rot E) (n : ℕ) :
    ‖frame (away V (n+1))‖^2 + (visit V n)^2 = ‖frame (away V n)‖^2 := by
  rw [away,visit,split_frame,frame_left]

theorem away_norm (V : Rot E) (n : ℕ) : ‖frame (away V n)‖ ≤ 1 := by
  induction n with
  | zero =>
    simpa only [away,map_one] using (frame_unit (1 : Rot E)).le
  | succ n ih =>
    have a := pow_le_pow_left₀ (norm_nonneg _) ih 2
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
      ((away_square V n).le.trans a)) zero_le_one

theorem visit_bound (V : Rot E) (n : ℕ) : |visit V n| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans ((away_square V n).le.trans
    (pow_le_pow_left₀ (norm_nonneg _) (away_norm V n) _))
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First-return convolution by telescoping one matrix power at a time. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An exact identity for shifted real coefficient lists. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! For a complex radius the two real coefficient lists rotate together. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The last coefficient costs less than the decrease from multiplying by the radius. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The first-return series takes the truncated radial circle to the closed unit disk. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Truncating the first-return identity costs only the final geometric tail. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end
