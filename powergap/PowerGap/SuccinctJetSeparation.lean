/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctJointCluster

/-! Either a relative letter has controlled first and second traces, or a word of length two has bias separated from both zero and one. -/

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

set_option exponentiation.threshold 25000000
variable {t n d : ℕ}

variable [DecidableEq (Rot E)] {D : Finset (Rot E)}
  {i h q : ℕ} {big : 6000001 ≤ t} {I : Type} [Finite I]
  {s₀ : Finset I} {R : I → Rot E} {law : Law E} {Q : Submodule ℝ E}

def StartAt (t b : ℕ) (J : E →L[ℝ] E) (D : Finset (Rot E)) : Prop :=
  (∃ V ∈ D^2, 1/100 < bias J V ∧ invPower t ((b+100)+(b+100)) ≤ 1-bias J V) ∨
  ∃ V ∈ D, invPower t b ≤ |tau (op V)| ∧ TwoTraces J V


abbrev HigherStart (t ℓ : ℕ) (J : E →L[ℝ] E) (D : Finset (Rot E)) := StartAt t (ℓ+4) J D

variable {b : ℕ}

theorem near_or_low (one : 1 ∈ D) (bad : ¬ StartAt t b J D)
    (v : V ∈ D) (hi : invPower t b ≤ |tau (op V)|) :
    1-bias J V ≤ invPower t ((b+100)+(b+100)) ∨
      bias J V ≤ 1/100 ∧ 1-bias J (V*V) ≤ invPower t ((b+100)+(b+100)) := by
  by_cases h : bias J V ≤ 1/100
  · refine Or.inr ⟨h,?_⟩
    by_contra! l
    have y : 1/100 < bias J (V*V) := by
      by_contra! z
      refine bad (Or.inr ⟨V,v,hi,by linarith only [h],?_⟩)
      rw [traces,sq]
      exact z.trans (by norm_num)
    exact bad (Or.inl ⟨V*V,by rw [sq]; exact mul_mem_mul v v,y,l.le⟩)
  refine Or.inl (le_of_not_gt fun l => bad (Or.inl ⟨V,?_,lt_of_not_ge h,l.le⟩))
  rw [sq]
  simpa using mul_mem_mul v one

theorem phase_bad [Nontrivial E] (big : 6000001 ≤ t) (p : ScalarList J K) (one : 1 ∈ D)
    (bad : ¬ StartAt t b J D) (v : V ∈ D) (hi : invPower t b ≤ |tau (op V)|) :
    PhaseClose J V (invPower t (b+100)) := by
  have r := near_or_low one bad v hi
  apply phase_close p (invPower_pos big _).le
  rw [sq,invPower_mul]
  exact r.imp_right And.right

theorem phase_filter [Nontrivial E] {z l : ℕ} (fit : (z+1)*4+(l+4) < (l+4+100)) (big : 6000001 ≤ t) (p : ScalarList J K) (one : 1 ∈ D)
    (bad : ¬ StartAt t (l+4) J D) (c : Commute J (op U)) (d : Commute J (op V))
    (u : PhaseClose J U (invPower t (l+4+100))) (v : PhaseClose J V (invPower t (l+4+100)))
    (e : ‖rotTrace J (V*V)-rotTrace J (U*U)‖ ≤ invPower t (l+4+100))
    (mem : U⁻¹*V ∈ D)
    (lo : invPower t (l+4) ≤ |tau (op (U⁻¹*V))|)
    (det : invPower t (z+1)^finrank ℝ E < ⟪blade U,blade V⟫^2) :
    1-bias J (U⁻¹*V) ≤ invPower t ((l+4+100)+(l+4+100)) := by
  rcases near_or_low one bad mem lo with a | a
  · exact a
  refine (det.not_ge (phase_excluded p c d u v (phase_bad big p one bad mem lo) e
    ((invPower_pos big _).trans_le lo) ((real_le_bias J _).trans (a.1.trans (by norm_num)))
    (invPower_pos big _) ((invPower_tiny big (by omega)).trans (by norm_num)) ?_)).elim
  exact (phase_slack big fit).trans
    (mul_le_mul_of_nonneg_left lo (pow_nonneg (invPower_pos big _).le _))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Conjugation on Hilbert-Schmidt coordinates has trace equal to the square of the ordinary real trace. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

def adRot : Rot E →* Rot (E ⊗[ℝ] E) where
  toFun V := congrIsometry V V
  map_one' := congrIsometry_refl_refl
  map_mul' V U := by
    ext x
    apply mat_injective
    change mat (congrIsometry (V*U) (V*U) x) =
      mat (congrIsometry V V (congrIsometry U U x))
    rw [mat_act,mat_act,mat_act,act_mul]

theorem ad_vec (V : Rot E) (X : E →L[ℝ] E) :
    adRot V (vec X) = vec (act V X) := by
  apply mat_injective
  change mat (congrIsometry V V (vec X)) = _
  rw [mat_act,mat_vec,mat_vec]

theorem ad_frame (V : Rot E) (X : E →L[ℝ] E) :
    adRot V (frame X) = frame (act V X) := by
  rw [frame,frame,map_smul,ad_vec]

theorem ad_word (V U : Rot E) :
    adRot V (frame (op U)) = frame (op (V*U*V⁻¹)) := by
  rw [ad_frame,act,map_mul op,map_mul op]

theorem ad_trace (V : Rot E) : realTr (op (adRot V)) = realTr (op V)^2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis (b.tensorProduct b),realTr_basis b,sq,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply']
  change ⟪congrIsometry V V (b i ⊗ₜ[ℝ] b j),b i ⊗ₜ[ℝ] b j⟫ = _
  rw [congrIsometry_apply,congr_tmul,inner_tmul]
  rfl

theorem ad_pair (V U : Rot E) :
    realTr (adjoint (op (adRot V))*op (adRot U)) = realTr (op (V⁻¹*U))^2 := by
  rw [adj_op_inv,← map_mul op,← map_inv adRot,← map_mul adRot,ad_trace]

theorem ad_pair_symm (V U : Rot E) :
    realTr (op (V⁻¹*U))^2 = realTr (op (U⁻¹*V))^2 := by
  rw [← realTr_adj,adj_op_inv,mul_inv_rev,inv_inv]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Summing the two triangles of the Gram matrix of consecutive conjugation operators costs at most twice the diagonal. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

def adCorrelation (V : Rot E) (i j : ℕ) := realTr (op ((V^i)⁻¹*V^j))^2

theorem ad_diag (V : Rot E) (i : ℕ) : adCorrelation V i i = dR E^2 := by
  rw [adCorrelation,inv_mul_cancel,map_one,realTr_one]

theorem ad_flip (V : Rot E) (i j : ℕ) :
    adCorrelation V i j = adCorrelation V j i := ad_pair_symm _ _

omit [FiniteDimensional ℝ E] in
theorem ad_diagonal (V : Rot E) (i j : ℕ) (p : i < j) :
    adCorrelation V i j = realTr (op (V^(j-1-i+1)))^2 := by
  have e : (V^i)⁻¹*V^j = V^(j-1-i+1) := by
    rw [inv_mul_eq_iff_eq_mul,← pow_add,show i+(j-1-i+1)=j by omega]
  rw [adCorrelation,e]

variable [Nontrivial E]

theorem ad_entry (V : Rot E) (k : ℕ) :
    realTr (op (V^(k+1)))^2 = dR E^2*Disc.coeff V k^2 := by
  rw [Disc.coeff,tau_eq,← mul_pow,mul_inv_cancel_left₀ dR_pos.ne']

theorem Disc.Light.column (h : Disc.Light L V) (n : ℕ) (l : n ≤ L) :
    ∑ i ∈ range n, adCorrelation V i n ≤ dR E^2*(1/100) := by
  have t := (sum_le_sum_of_subset_of_nonneg (range_mono l)
    (fun _ _ _ => sq_nonneg _)).trans (show ∑ k ∈ range L, Disc.coeff V k^2 ≤ _ from h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (sq_nonneg _))
  rw [mul_sum,← sum_range_reflect (fun k => dR E^2*Disc.coeff V k^2) n]
  apply sum_le_sum
  intro i hi
  rw [ad_diagonal _ _ _ (mem_range.mp hi)]
  exact (ad_entry _ _).le

theorem Disc.Light.pairs (h : Disc.Light L V) (l : n ≤ L) :
    ∑ i ∈ range n, ∑ j ∈ range n, adCorrelation V i j ≤ 2*(n:ℝ)*dR E^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := h.column n (by omega)
    have b : ∑ j ∈ range n, adCorrelation V n j ≤ dR E^2*(1/100) := by
      exact (sum_congr rfl fun j _ => ad_flip V n j).le.trans a
    rw [sum_range_succ,sum_range_succ,ad_diag]
    simp only [sum_range_succ (fun j => adCorrelation V _ j) n,sum_add_distrib,
      Nat.cast_succ]
    linarith only [a,b,ih (by omega),sq_nonneg (dR E)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The trace bound for the Gram matrix of the average of the first L conjugations. It is expressed on the real tensor square, including in the complex and quaternionic cases. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

def adSum (V : Rot E) (L : ℕ) := ∑ j ∈ range L, op (adRot (V^j))

def adAverage (V : Rot E) (L : ℕ) := (L:ℝ)⁻¹ • adSum V L

theorem adSum_square (V : Rot E) (L : ℕ) :
    realTr (adjoint (adSum V L)*adSum V L) =
      ∑ i ∈ range L, ∑ j ∈ range L, adCorrelation V i j := by
  unfold adSum
  simp only [map_sum,sum_mul,mul_sum,ad_pair,adCorrelation]
  exact sum_comm

theorem realTr_scale_square (X : E →L[ℝ] E) (c : ℝ) :
    realTr (adjoint (c • X)*(c • X)) = c^2 * realTr (adjoint X*X) := by
  rw [map_smulₛₗ,starRingEnd_apply,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,
    map_smul,smul_eq_mul,sq]

theorem adAverage_square (V : Rot E) (L : ℕ) :
    realTr (adjoint (adAverage V L)*adAverage V L) =
      ((L:ℝ)⁻¹)^2 * ∑ i ∈ range L, ∑ j ∈ range L, adCorrelation V i j := by
  rw [adAverage,realTr_scale_square,adSum_square]

theorem Disc.Light.trace_bound [Nontrivial E] (h : Disc.Light L V) (l : 0 < L) :
    realTr (adjoint (adAverage V L)*adAverage V L) ≤ 2 * dR E^2 / (L:ℝ) := by
  rw [adAverage_square]
  refine (mul_le_mul_of_nonneg_left (h.pairs le_rfl) (sq_nonneg _)).trans_eq ?_
  have p : 0 < (L:ℝ) := by positivity
  field_simp

theorem adAverage_bound (V : Rot E) (L : ℕ) : ‖adAverage V L‖ ≤ 1 := by
  rw [adAverage,norm_smul,Real.norm_of_nonneg (by positivity)]
  have b : ‖adSum V L‖ ≤ (L:ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ))
      (fun _ _ => norm_op _)).trans_eq ?_)
    simp
  rcases Nat.eq_zero_or_pos L with rfl|p
  · simp
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq
    (inv_mul_cancel₀ (by positivity))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Use the same integer scale for the number of separated infinitesimal directions and for the cost of the approximate centralizer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e d : ℕ}

/-- An integer exponent locating the dimension to within a factor of t. -/
structure BlockScale (t d e : ℕ) : Prop where
  lo : 2122995 ≤ e
  hi : e ≤ 3000001
  lower : t^e ≤ d
  upto : d ≤ t^(e+1)
  log_eq : Nat.log t d = e

theorem locate_block (big : 6000001 ≤ t)
    (small : t^2122995 ≤ d) (large : d ≤ t^3000001) :
    ∃ e, BlockScale t d e := by
  have h : 1 < t := by omega
  have p : 0 < d := lt_of_lt_of_le (pow_pos (by omega : 0 < t) _) small
  refine ⟨Nat.log t d, Nat.le_log_of_pow_le h small, ?_, Nat.pow_log_le_self t p.ne',
    (Nat.lt_pow_succ_log_self h d).le,rfl⟩
  exact (Nat.log_mono_right large).trans_eq (Nat.log_pow h _)

theorem BlockScale.split_eq (s : BlockScale t d e) : splitSize t d = Rotations.Succinct.splitAt e := by
  rw [splitSize,s.log_eq]

theorem BlockScale.remaining (s : BlockScale t d e) : splitSize t d + 2046 ≤ e := by
  have h := s.lo
  rw [s.split_eq]
  unfold Rotations.Succinct.splitAt
  split <;> omega

theorem scale_sum (a : 2122995 ≤ e) (b : e ≤ 3000001) :
    (3000042-e)+(2*e+2-70200)+1 = e+2929845 := by omega

theorem scale_power (big : 6000001 ≤ t) (a : 2122995 ≤ e) (b : e ≤ 3000001) :
    t^(3000042-e)*(8*t^(2*e+2-70200)) ≤ t^(e+2929845) := by
  rw [Nat.mul_left_comm,← pow_add,← scale_sum a b,pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! One positive trace word and one low-dimensional subspace that captures all its approximate commutants. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

theorem ad_size (big : 6000001 ≤ t) {e : ℕ} (a : 2122995 ≤ e) (n : ℕ)
    {d : ℝ} (p : 0 ≤ d) (u : d ≤ power t (e+1)) :
    2*d^2 / power t (powerLength t n) ≤ (↑(8*t^(2*e+2-(powerLength t n)):ℕ):ℝ)*(1/2)^2 := by
  have := powerLength_hi t n
  rw [div_le_iff₀ (power_pos big _),Nat.cast_mul,Nat.cast_ofNat]
  change 2*d^2 ≤ 8*power t (2*e+2-(powerLength t n))*(1/2)^2*power t (powerLength t n)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p u 2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [mul_assoc (8*power t _),mul_comm (((1:ℝ)/2)^2) (power t (powerLength t n)),
    ← mul_assoc (8*power t _),mul_assoc (8:ℝ),power_mul,
    sq (power t (e+1)),power_mul,
    show 2*e+2-(powerLength t n)+(powerLength t n)=e+1+(e+1) by omega]
  ring

def SparseAd (t e : ℕ) (W : Rot E) (P : Submodule ℝ (E ⊗[ℝ] E)) : Prop :=
  invPower t 623124 ≤ tau (op W) ∧ finrank ℝ P ≤ 8*t^(2*e+2-(powerLength t (finrank ℝ E))) ∧
    ‖adAverage W (t^(powerLength t (finrank ℝ E)))*Pᗮ.starProjection‖ ≤ 1/2

theorem BiasedWord.cut [Nontrivial E] (big : 6000001 ≤ t) {e : ℕ} (d : BlockScale t (finrank ℝ E) e)
    (a : BiasedWord t (powerLength t (finrank ℝ E)) J W) : ∃ P, SparseAd t e W P := by
  have h := a.2.1.trace_bound (pow_pos (by omega : 0 < t) _)
  have dim : dR E ≤ power t (e+1) := by unfold dR power; exact_mod_cast d.upto
  obtain ⟨P,k,p⟩ := small_singular (k := 8*t^(2*e+2-(powerLength t (finrank ℝ E)))) (by norm_num : (0:ℝ) < 1/2)
    (h.trans (ad_size big d.lo (finrank ℝ E) (dR_nonneg E) dim))
  exact ⟨P,a.1,k,p⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A vector moved by at most delta under one rotation moves by at most L times delta under the average of its first L powers. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem iterate_motion (h : ‖U x-x‖ ≤ δ) (n : ℕ) :
    ‖(U^n) x-x‖ ≤ (n:ℝ)*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
    change ‖(U^n) (U x)-x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((U^n) x) _).trans (add_le_add ?_ ih)
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact h

omit [FiniteDimensional ℝ E] in
theorem motion_mean (l : 0 < L) (h : ‖U x-x‖ ≤ δ) :
    ‖((L:ℝ)⁻¹ • ∑ k ∈ range L, op (U^k)) x-x‖ ≤ (L:ℝ)*δ := by
  have lp : (0:ℝ) < L := by positivity
  have p : 0 ≤ δ := (norm_nonneg _).trans h
  have g : ∑ _ ∈ range L, x = (L:ℝ) • x := by
    rw [sum_const,card_range,Nat.cast_smul_eq_nsmul]
  have e : (L:ℝ)⁻¹ • (∑ _ ∈ range L, x) = x := by
    rw [g,smul_smul,inv_mul_cancel₀ lp.ne',one_smul]
  rw [smul_apply,sum_apply]
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ lp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range L, (L:ℝ)*δ := by
      apply sum_le_sum
      intro i hi
      exact (iterate_motion h i).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (mem_range.mp hi).le) p)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem ad_motion {v : E ⊗[ℝ] E} (l : 0 < L) (h : ‖adRot V v-v‖ ≤ δ) :
    ‖adAverage V L v-v‖ ≤ (L:ℝ)*δ := by
  simpa only [adAverage,adSum,map_pow adRot] using motion_mean l h

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A packing estimate for approximate fixed points of a contraction with a controlled large singular subspace. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

theorem detected_size (small : ‖X‖ ≤ 1) (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2) (z : E) :
    ‖X z‖ ≤ ‖P.starProjection z‖ + ‖z‖/2 := by
  have a : X z = X (P.starProjection z) + X (Pᗮ.starProjection z) := by
    rw [← map_add,starProjection_add_starProjection_orthogonal]
  rw [a]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (X.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  exact ((X*Pᗮ.starProjection).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right cut (norm_nonneg _)).trans_eq (by ring))

theorem project_separate (small : ‖X‖ ≤ 1) (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2)
    (left : ‖X x-x‖ ≤ ε) (right : ‖X y-y‖ ≤ ε)
    (room : 8*ε ≤ r) (apart : r ≤ ‖x-y‖) :
    r/4 ≤ ‖P.orthogonalProjectionOnto x - P.orthogonalProjectionOnto y‖ := by
  have a : ‖(x-y)-X (x-y)‖ ≤ ε+ε := by
    rw [norm_sub_rev,map_sub,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add left right)
  have b := norm_le_norm_add_norm_sub (X (x-y)) (x-y)
  rw [norm_sub_rev (X (x-y))] at b
  have c := detected_size small cut (x-y)
  rw [map_sub P.starProjection] at c
  change r/4 ≤ ‖P.starProjection x - P.starProjection y‖
  linarith only [a,b,c,room,apart]

theorem almost_fixed_count {I : Type} {s : Finset I} {f : I → E} {l : ℕ}
    (small : ‖X‖ ≤ 1) (cut : ‖X*Pᗮ.starProjection‖ ≤ 1/2)
    (p : 0 < r) (fit : 1+r/8 ≤ 2^l*(r/8)) (room : 8*ε ≤ r)
    (unit : ∀ i ∈ s, ‖f i‖ ≤ 1) (moved : ∀ i ∈ s, ‖X (f i)-f i‖ ≤ ε)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ‖f i-f j‖) :
    s.card ≤ 2^(l*finrank ℝ P) := by
  refine ball_count s (fun i => P.orthogonalProjectionOnto (f i))
    (by positivity : 0 < r/8) fit ?_ ?_
  · intro i hi
    exact (P.norm_starProjection_apply_le _).trans (unit i hi)
  intro i hi j hj ne
  exact le_trans (by linarith : r/8+r/8 ≤ r/4)
    (project_separate small cut (moved i hi) (moved j hj) room (apart i hi j hj ne).le)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The normalized Hilbert-Schmidt distance is bi-invariant. Near equality of conjugates is exactly a small displacement under conjugation. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

def point (U : Rot E) := frame (op U)

def separation (U V : Rot E) := ‖point U - point V‖

def turn (W U : Rot E) := U*W*U⁻¹

theorem separation_eq (U V : Rot E) : separation U V = ‖frame (op U-op V)‖ := by
  rw [separation,point,point,frame_sub]

theorem separation_symm (U V : Rot E) : separation U V = separation V U := norm_sub_rev _ _

theorem separation_tri (U V W : Rot E) :
    separation U W ≤ separation U V + separation V W :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem separation_left (U V W : Rot E) :
    separation (U*V) (U*W) = separation V W := by
  rw [separation_eq,map_mul op,map_mul op,← mul_sub,frame_left,separation_eq]

theorem separation_right (U V W : Rot E) :
    separation (V*U) (W*U) = separation V W := by
  rw [separation_eq,map_mul op,map_mul op,← sub_mul,frame_right,separation_eq]

theorem separation_turn (U V W : Rot E) :
    separation (turn V U) (turn W U) = separation V W := by
  rw [turn,turn,separation_right,separation_left]

omit [FiniteDimensional ℝ E] in
theorem turn_inv (U V : Rot E) : turn (turn V U) U⁻¹ = V := by
  rw [turn,turn,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

omit [FiniteDimensional ℝ E] in
theorem turn_mul (U V W : Rot E) : turn (turn W V) U = turn W (U*V) := by
  rw [turn,turn,turn,mul_inv_rev]
  simp only [mul_assoc]

theorem turn_relative (U V W : Rot E) :
    ‖adRot W (point (U⁻¹*V))-point (U⁻¹*V)‖ = separation (turn W U) (turn W V) := by
  rw [point,ad_word]
  change separation (W*(U⁻¹*V)*W⁻¹) (U⁻¹*V) = _
  rw [← separation_right W,mul_assoc _ W⁻¹,inv_mul_cancel,mul_one,
    ← separation_right ((U⁻¹*V)⁻¹),mul_assoc W,mul_inv_cancel,mul_one]
  change separation W (turn W (U⁻¹*V)) = _
  rw [← separation_turn U W,turn_mul,mul_inv_cancel_left]

theorem separation_le (U V : Rot E) : separation U V ≤ ‖op U-op V‖ := by
  rw [separation_eq]
  exact frame_small _

theorem op_le_separation [Nontrivial E] (U V : Rot E) :
    ‖op U-op V‖ ≤ √(dR E)*separation U V := by
  rw [separation_eq]
  exact frame_large _

omit [FiniteDimensional ℝ E] in
theorem trace_turn (W U : Rot E) : tau (op (turn W U)) = tau (op W) := by
  rw [turn,map_mul op,tau_comm,← map_mul op,inv_mul_cancel_left]

theorem point_unit [Nontrivial E] (U : Rot E) : ‖point U‖ = 1 := frame_unit _

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Finite separated nets at normalized Hilbert-Schmidt resolution. The centers also belong to the family, so that they can be used in word and conjugation bounds. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

def Apart (a : Finset (Rot E)) (r : ℝ) : Prop :=
  ∀ U ∈ a, ∀ V ∈ a, U ≠ V → r < separation U V

structure Net (a : Finset (Rot E)) (r : ℝ) (b : Finset (Rot E)) : Prop where
  subset : b ⊆ a
  apart : Apart b r
  covers : ∀ U ∈ a, ∃ V ∈ b, separation U V ≤ r

theorem rot_net (a : Finset (Rot E)) (p : 0 ≤ r) : ∃ b, Net a r b := by
  obtain ⟨b,k,g,w⟩ := net_exists a point p
  exact ⟨b,k,g,w⟩

theorem Net.nonempty (h : Net a r b) (ne : a.Nonempty) : b.Nonempty := by
  obtain ⟨U,u⟩ := ne
  obtain ⟨V,v,_⟩ := h.covers U u
  exact ⟨V,v⟩

theorem Net.assign (h : Net a r b) :
    ∃ f : Rot E → Rot E, ∀ U ∈ a, f U ∈ b ∧ separation U (f U) ≤ r := by
  have w (U : Rot E) : ∃ V, U ∈ a → V ∈ b ∧ separation U V ≤ r := by
    classical
    by_cases u : U ∈ a
    · obtain ⟨V,v,g⟩ := h.covers U u
      exact ⟨V,fun _ => ⟨v,g⟩⟩
    exact ⟨U,fun k => (u k).elim⟩
  exact Classical.axiomOfChoice w

theorem Apart.restrict (h : Apart a r) (s : b ⊆ a) : Apart b r :=
  fun U u V v => h U (s u) V (s v)

theorem Apart.image [DecidableEq (Rot E)] {I : Type} {s : Finset I} {f : I → Rot E}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < separation (f i) (f j)) :
    Apart (s.image f) r := by
  intro U u V v ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp u
  obtain ⟨j,hj,rfl⟩ := mem_image.mp v
  exact h i hi j hj (fun e => ne (congrArg f e))

theorem Apart.card_image [DecidableEq (Rot E)] {I : Type} {s : Finset I} {f : I → Rot E}
    (p : 0 ≤ r) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < separation (f i) (f j)) :
    (s.image f).card = s.card := by
  apply card_image_of_injOn
  intro i hi j hj e
  by_contra ne
  have a := h i hi j hj ne
  rw [e,separation,sub_self,norm_zero] at a
  exact p.not_gt a

theorem Apart.mono (h : Apart a r) (e : δ ≤ r) : Apart a δ :=
  fun U u V v ne => e.trans_lt (h U u V v ne)

theorem Apart.right (h : Apart a r) (W : Rot E) :
    ∀ U ∈ a, ∀ V ∈ a, U ≠ V → r < separation (U*W) (V*W) := by
  intro U u V v ne
  rw [separation_right]
  exact h U u V v ne

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! First-order addition of small rotations in operator norm, with a quadratic error in the total length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

def offset (U : Rot E) := op U - 1

structure RotJet (U : Rot E) (A : E →L[ℝ] E) (r : ℝ) : Prop where
  length : ‖offset U‖ ≤ r
  error : ‖offset U - A‖ ≤ r^2

theorem jet_one : RotJet (1 : Rot E) 0 0 := by
  constructor <;> simp [offset]

theorem jet_letter (a : ‖offset U‖ ≤ r) : RotJet U (offset U) r :=
  ⟨a, by rw [sub_self,norm_zero]; exact sq_nonneg _⟩

theorem RotJet.mul (u : RotJet U A r) (v : RotJet V B s) : RotJet (U*V) (A+B) (r+s) := by
  constructor
  · have e : offset (U*V) = op U * offset V + offset U := by
      rw [offset,offset,offset,map_mul,mul_sub,mul_one]; abel
    rw [e,add_comm r s]
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans v.length)) u.length)
  have e : offset (U*V) - (A+B) =
      (offset U - A) + (offset V - B) + offset U * offset V := by
    simp only [offset,map_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add u.error v.error)) ((norm_mul_le _ _).trans
      (mul_le_mul u.length v.length (norm_nonneg _) ((norm_nonneg _).trans u.length)))).trans ?_)
  linarith only [mul_nonneg ((norm_nonneg _).trans u.length) ((norm_nonneg _).trans v.length)]

theorem RotJet.pow (u : RotJet U A r) (n : ℕ) : RotJet (U^n) ((n:ℝ) • A) (n*r) := by
  induction n with
  | zero => simpa using (jet_one (E := E))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
    exact ih.mul u

theorem RotJet.extend (u : RotJet U A r) (rs : r ≤ s) : RotJet U A s :=
  ⟨u.length.trans rs,u.error.trans (pow_le_pow_left₀ ((norm_nonneg _).trans u.length) rs _)⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Changing the last exponent by any nonzero integer moves the linear term outside the earlier span. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

theorem gap_integer {a b : ℕ} (ne : a ≠ b) : 1 ≤ |(a:ℝ)-b| := by
  rcases lt_or_gt_of_ne ne with h|h
  · have p : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    linarith only [p,neg_le_abs ((a:ℝ)-b)]
  have p : (b:ℝ)+1 ≤ a := by exact_mod_cast h
  linarith only [p,le_abs_self ((a:ℝ)-b)]

def OutsideSpan (H : Submodule ℝ (E →L[ℝ] E)) (X : E →L[ℝ] E) (ε : ℝ) :=
  ∀ A ∈ H, ε < ‖X-A‖

variable {X : E →L[ℝ] E}

theorem OutsideSpan.digit (h : OutsideSpan H X ε) (a : A ∈ H) (b : B ∈ H)
    (ne : n ≠ m) : ε < ‖((n:ℝ) • X + A) - ((m:ℝ) • X + B)‖ := by
  let c := (n:ℝ)-m
  have p : 1 ≤ |c| := gap_integer ne
  have nz : c ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one p)
  have e : (n:ℝ) • X + A - ((m:ℝ) • X + B) = c • (X - c⁻¹ • (B-A)) := by
    rw [smul_sub,smul_inv_smul₀ nz,show c=(n:ℝ)-m from rfl,sub_smul]
    abel
  rw [e,norm_smul,Real.norm_eq_abs]
  exact (h _ (H.smul_mem _ (H.sub_mem b a))).trans_le (le_mul_of_one_le_left (norm_nonneg _) p)

theorem RotJet.apart (u : RotJet U A r) (v : RotJet V B r)
    (g : ε < ‖A-B‖) (room : δ + 2*r^2 ≤ ε) : δ < ‖op U-op V‖ := by
  have h : A-B = (op U-op V) - ((offset U-A)-(offset V-B)) := by
    unfold offset; abel
  rw [h] at g
  have p := g.trans_le ((norm_sub_le _ _).trans
    (add_le_add le_rfl (norm_sub_le_of_le u.error v.error)))
  linarith only [p,room]

theorem rot_shift_le (W U V : Rot E) : ‖op U - op V‖ ≤ ‖op (W*U) - op (W*V)‖ := by
  have e : op W⁻¹ * (op (W*U) - op (W*V)) = op U - op V := by
    rw [mul_sub,← map_mul,← map_mul,inv_mul_cancel_left,inv_mul_cancel_left]
  exact e.symm ▸ (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_op _))

theorem OutsideSpan.extend [FiniteDimensional ℝ E] (h : OutsideSpan H X ε)
    (e : 0 ≤ ε) (k : finrank ℝ H ≤ n) :
    finrank ℝ (H ⊔ ℝ ∙ X : Submodule ℝ (E →L[ℝ] E)) ≤ n+1 := by
  have nz : X ≠ 0 := by
    have q := e.trans_lt (h _ H.zero_mem)
    rwa [sub_zero,norm_pos_iff] at q
  have w := finrank_sup_add_finrank_inf_eq H (ℝ ∙ X)
  rw [finrank_span_singleton nz] at w
  omega

variable [DecidableEq (Rot E)]

structure JetTable {I : Type} (f : I → Rot E)
    (P : Finset (Rot E)) (H : Submodule ℝ (E →L[ℝ] E)) (r δ : ℝ) : Prop where
  mem : ∀ i, f i ∈ P
  approx : ∀ i, ∃ A ∈ H, RotJet (f i) A r
  apart : ∀ i j, i ≠ j → δ < ‖op (f i)-op (f j)‖

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
