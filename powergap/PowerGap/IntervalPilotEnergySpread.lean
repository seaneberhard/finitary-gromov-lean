/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotPairSmallCost
public import PowerGap.IntervalPilotProjectionCapture
public import PowerGap.IntervalPilotRecord
public import PowerGap.IntervalPilotRegroupSlot
public import PowerGap.PilotPrelude

/-! Two successive harmonic projections for which the product of the losses is small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}


variable {m : ℝ}

structure TwiceSpread (L : Submodule ℝ (E ⊗[ℝ] F)) (l m : ℝ) (r : ℕ) : Prop where
  spread : Spread L l
  protect : ∀ P : Submodule ℝ E, finrank ℝ P ≤ r →
    ∀ H ∈ L, m*‖firstOp P.starProjection H‖ ≤ ‖H‖/20
  large : 100 ≤ m
  positive : 1 ≤ l
  square : l ≤ m^2
  thin : 40*m*√(r:ℝ) ≤ √(finrank ℝ E:ℝ)

theorem cut_inner (P : Submodule ℝ E) (T W : E ⊗[ℝ] F) :
    ⟪firstOp P.starProjection T,W⟫ =
    ⟪firstOp P.starProjection T,firstOp P.starProjection W⟫ := by
  have a : P.starProjection*P.starProjection = P.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem x)
  rw [← first_move P (firstOp P.starProjection T),← first_mul,a]

theorem TwiceSpread.pair (a : TwiceSpread L l m r) (rank : finrank ℝ P ≤ r)
    (hz : Z ∈ Lᗮ) (hw : W = firstOp Pᗮ.starProjection Z) (hh : H = L.starProjection W) :
    m*‖H‖ ≤ ‖firstOp P.starProjection Z‖/20 := by
  have h : H ∈ L := hh.symm ▸ L.starProjection_apply_mem W
  have q := a.protect P rank H h
  by_cases z : H = 0
  · rw [z,norm_zero,mul_zero]
    positivity
  have v : ‖H‖^2 ≤ ‖firstOp P.starProjection H‖*‖firstOp P.starProjection Z‖ := by
    rw [projection_pair hz P hw hh,cut_inner]
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm (𝕜 := ℝ) (firstOp P.starProjection H) (firstOp P.starProjection Z)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  have p : 0 ≤ m := (by norm_num : (0:ℝ) ≤ 100).trans a.large
  linarith only [mul_le_mul_of_nonneg_right q (norm_nonneg (firstOp P.starProjection Z)),
    mul_le_mul_of_nonneg_left v p]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Every low-rank projection is small after one flat cut and one harmonic projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}


variable {m : ℝ}

theorem TwiceSpread.low_rank (a : TwiceSpread L l m r) (bound : finrank ℝ Q ≤ r)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2) :
    m*‖firstOp Q.starProjection W‖ ≤ 1/20 := by
  have p : 0 ≤ m := (by norm_num : (0:ℝ) ≤ 100).trans a.large
  refine (mul_le_mul_of_nonneg_left (first_rank Q W) p).trans ?_
  have k := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr bound))
    (by positivity : 0 ≤ 40*m)).trans a.thin
  linarith only [mul_le_mul_of_nonneg_right k (norm_nonneg (mat W)),flat]

theorem TwiceSpread.initial (a : TwiceSpread L l m r) (rank : finrank ℝ P ≤ r)
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1) (hw : W = firstOp Pᗮ.starProjection Z)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2)
    (bound : finrank ℝ Q ≤ r) :
    ‖L.starProjection W‖ ≤ 1/1000 ∧
    m*‖firstOp Q.starProjection (Lᗮ.starProjection W)‖ ≤ 1/10 := by
  have p : 0 ≤ m := (by norm_num : (0:ℝ) ≤ 100).trans a.large
  have y := a.pair rank hz hw rfl
  have k : m*‖L.starProjection W‖ ≤ 1/20 :=
    y.trans (div_le_div_of_nonneg_right ((first_contract P Z).trans norm) (by norm_num))
  constructor
  · linarith only [k,mul_le_mul_of_nonneg_right a.large (norm_nonneg (L.starProjection W))]
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,first_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) p).trans ?_
  rw [mul_add]
  exact (add_le_add (a.low_rank bound flat)
    ((mul_le_mul_of_nonneg_left (first_contract _ _) p).trans k)).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! After two cuts the operator norm of the harmonic projection has the required bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}


variable {m : ℝ}

theorem TwiceSpread.final_projection (a : TwiceSpread L l m r) (rank : finrank ℝ Q ≤ r)
    (hz : Z ∈ Lᗮ) (small : m*‖firstOp Q.starProjection Z‖ ≤ 1/10)
    (hw : W = firstOp Qᗮ.starProjection Z)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2) :
    ‖firstOp Q.starProjection Z‖ ≤ 1/100 ∧ ‖L.starProjection W‖ ≤ 1/100 ∧
      √(finrank ℝ E:ℝ)*‖mat (Lᗮ.starProjection W)‖ ≤ 8/5 := by
  have p : 0 ≤ m := (by norm_num : (0:ℝ) ≤ 100).trans a.large
  have k : l * ‖L.starProjection W‖ ≤ 1/100 := by
    have y := mul_le_mul_of_nonneg_left (a.pair rank hz hw rfl) p
    linarith only [y,small,mul_le_mul_of_nonneg_right a.square (norm_nonneg (L.starProjection W))]
  refine ⟨?_,(le_mul_of_one_le_left (norm_nonneg _) a.positive).trans k,?_⟩
  · linarith only [small,mul_le_mul_of_nonneg_right a.large (norm_nonneg (firstOp Q.starProjection Z))]
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,map_sub]
  have v := (a.spread (L.starProjection W) (L.orthogonalProjectionOnto W).prop).trans k
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add flat v).trans (by norm_num)

theorem twice_restore (L : Submodule ℝ (E ⊗[ℝ] F)) (Q : Submodule ℝ E)
    (hw : Z = Lᗮ.starProjection W) (hy : T = firstOp Qᗮ.starProjection Z)
    (a : ‖L.starProjection W‖ ≤ 1/1000) (b : ‖firstOp Q.starProjection Z‖ ≤ 1/100)
    (c : ‖L.starProjection T‖ ≤ 1/100) (d : ‖Lᗮ.starProjection T‖ ≤ 3/5) :
    ‖W‖ ≤ 2/3 := by
  have j := norm_le_norm_sub_add W (L.starProjection W)
  have k := norm_le_norm_sub_add Z (firstOp Q.starProjection Z)
  have m := norm_le_norm_sub_add T (L.starProjection T)
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply] at hw d
  rw [← hw] at j
  rw [← first_orth,← hy] at k
  linarith only [j,k,m,a,b,c,d]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Uniform linear bounds on the changing rank at a selected block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

theorem rank_lines {t d : ℕ} (h : 287396 ≤ Nat.log t d) :
    splitSize t d + 2047 ≤ Nat.log t d ∧
    3 * splitSize t d ≤ Nat.log t d + 570298 := by
  unfold splitSize Rotations.Interval.Pilot.splitAt
  generalize Nat.log t d = e at h ⊢
  split <;> omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Adapt the order, sample size and refinement price to the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 1500000
variable {t d : ℕ}

def powerLength (t d : ℕ) : ℕ :=
  2*min 9000 (max 1700 (2*(Nat.log t d-285999)/3))

def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def listOrder (t d : ℕ) : ℕ := 287319 - powerLength t d

theorem powerLength_lo (t d : ℕ) : 2000 ≤ powerLength t d := by
  unfold powerLength
  omega

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 18000 := by
  unfold powerLength
  omega

theorem upper_band (big : 6000001 ≤ t) {e h : ℕ} (lo : t^e ≤ d) (cut : ¬ t^h ≤ d) : e < h :=
  lt_of_not_ge fun w => cut ((Nat.pow_le_pow_right (by omega) w).trans lo)

theorem projected_band (big : 6000001 ≤ t) {e : ℕ} (top : e ≤ 300001) (lo : t^e ≤ d) :
    2*e+2-powerLength t d+1 ≤ e+285199 := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

theorem projected_level (big : 6000001 ≤ t) {e i : ℕ} (top : e < 300002) (lo : t^e ≤ d)
    (fit : i+2 ≤ 4490) (rank : 287399+3*i ≤ max 290429 (e+900)) :
    2*e+2-powerLength t d+1 ≤ e+(286699-i) := by
  by_cases hi : i ≤ 1010
  · exact (projected_band big (by omega) lo).trans (Nat.add_le_add_left (by omega) _)
  have h : 287399+3*i ≤ e+900 := (le_max_iff.mp rank).resolve_left (by omega)
  clear rank
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The selected orders pay for both the number of tests and their variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 1500000
variable {t d : ℕ}

theorem moment_order_le (big : 6000001 ≤ t) (d : ℕ) :
    momentOrder t d ≤ t^20530 :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

theorem moment_order_base (big : 6000001 ≤ t) (d : ℕ) :
    t^65 ≤ momentOrder t d :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_lo t d; omega)

theorem spread_degree_sq (t d : ℕ) :
    (power t (spreadDegree t d))^2 = power t (powerLength t d+40) := by
  rw [sq,power_mul]
  unfold spreadDegree powerLength
  congr 1
  omega

theorem wide_fee (big : 6000001 ≤ t) {j : ℕ} (ord : j ≤ momentOrder t d) :
    j*t^(listOrder t d) ≤ t^287339 := by
  refine (Nat.mul_le_mul_right _ ord).trans ?_
  unfold momentOrder listOrder
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A second output cut squares only a polynomial displacement factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000

variable {t d : ℕ}

def halfDegree (t d : ℕ) := powerLength t d / 4 + 20

theorem twice_price (big : 6000001 ≤ t) (rank : t^287396 ≤ d) :
    4000*(power t (halfDegree t d))^2*power t (splitSize t d) ≤ (d:ℝ) := by
  rw [mul_assoc,sq,power_mul,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 287396).trans_le rank
  refine (power_gain big ?_ (by norm_num)).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))
  unfold halfDegree powerLength
  obtain ⟨s₁,s₂⟩ := rank_lines h
  have lo := splitSize_lo t d
  omega

theorem twice_room (big : 6000001 ≤ t) (rank : t^287396 ≤ d) :
    (power t (spreadDegree t d))^2 ≤ √(d:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [spread_degree_sq,sq,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 287396).trans_le rank
  refine (power_mono big ?_).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))
  unfold powerLength
  omega

theorem twice_budget (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    4*(1+8*(d:ℝ)^4)^2 ≤ tower t 5 := by
  let B := tower t 4
  have p : 1 ≤ B := tower_one _ _
  have q : 324 ≤ B := (by norm_num : (324:ℝ) ≤ 80000).trans (tower_big big 4 (by decide))
  have k : (d:ℝ)^4 ≤ B^4 :=
    pow_le_pow_left₀ (by positivity) (projected_dim big dim 4 (by decide)) _
  have u : 1+8*(d:ℝ)^4 ≤ 9*B^4 := by linarith only [k,one_le_pow₀ p (n := 4)]
  refine le_trans ?_ (tower_raise big (by decide : 4 < 5) (by omega : 9 ≤ t))
  change _ ≤ B^9
  rw [pow_succ' B 8]
  linarith only [pow_le_pow_left₀ (by positivity) u 2,mul_le_mul_of_nonneg_right q
    (show 0 ≤ B^8 by positivity)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Inserting an invariant pair intertwines the tensor rotations in the two orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

theorem mat_basis_ext {A : Type} [Fintype A] (d : OrthonormalBasis A ℝ F) {T W : E ⊗[ℝ] F}
    (h : ∀ x, mat T (d x) = mat W (d x)) : T = W := by
  rw [← rebuild d T,← rebuild d W]
  exact sum_congr rfl fun i _ => by rw [h i]

theorem slice_insert (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) :
    slice (splitAt j D) b (tails j D) (insertVec b j M X) = M ⊗ₜ[ℝ] X := by
  apply mat_basis_ext (tails j D)
  intro y
  rw [slice,pack_at,mat_pure,InnerProductSpace.rankOne_apply]
  apply mat_basis_ext b
  intro a
  rw [reframe,pack_at,insertVec,map_smul,smul_apply]
  have e : (splitAt j D).symm (a,y) j = a :=
    congrArg Prod.fst ((splitAt j D).apply_symm_apply (a,y))
  rw [e,Equiv.apply_symm_apply]

theorem insert_mono (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) (z : I → E) :
    mat (insertPair b c j M X) (mono b c z) =
      ⟪X,mono b (tails j D) (fun i => z i)⟫ • mat M (z j) := by
  change mat (pack c (insertVec b j M X)) _ = _
  rw [eval_pack,← eval_slice j b (tails j D),slice_insert,mat_pure,
    InnerProductSpace.rankOne_apply,map_smul,smul_apply]

variable [DecidableEq D]

theorem insert_rotate (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) (V : Rot E) :
    rotateFirst b c V (insertPair b c j M X) =
      insertPair b c j (congrIsometry V V M) (liftRot b (tails j D) V X) := by
  apply mat_basis_ext (c.map (liftRot b c V))
  intro x
  rw [OrthonormalBasis.map_apply,rotateFirst,mat_action,insert_entry,lift_basis,insert_mono,
    mat_action,map_smul]
  have e := lift_basis b (tails j D) V (splitAt j D x).2
  change liftRot b (tails j D) V _ =
    mono b (tails j D) (fun i => V (b (x i))) at e
  rw [← e,LinearIsometryEquiv.inner_map_map]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A Parseval estimate against tests that ignore the paired coordinate. It controls both the operator norm and mixed pair overlaps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

omit [FiniteDimensional ℝ E] in
theorem parse_sq {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ E) (x : E) :
    ∑ i, ⟪x,b i⟫^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm (b i),sq]

theorem adjoint_sq {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ F)
    (M : F →L[ℝ] E) (x : E) :
    ∑ i, ⟪M (b i),x⟫^2 = ‖adjoint M x‖^2 := by
  rw [← parse_sq b (adjoint M x)]
  exact sum_congr rfl fun i _ => by rw [adjoint_inner_left,real_inner_comm]

theorem slot_test (j : I) (M : E ⊗[ℝ] E) (X : Tail j D)
    (w : ({i // i ≠ j} → D) → E) {r : ℝ} (n : ∀ y, ‖w y‖ ≤ r) :
    ∑ x, ⟪mat (insertPair b c j M X) (c x),w (splitAt j D x).2⟫^2 ≤
      (‖X‖ * (‖mat M‖*r))^2 := by
  rw [← (splitAt j D).symm.sum_comp,Fintype.sum_prod_type,sum_comm,mul_pow,← parse_sq (tails j D) X,sum_mul]
  refine sum_le_sum fun y _ => ?_
  have e (a : D) : (splitAt j D).symm (a,y) j = a :=
    congrArg Prod.fst ((splitAt j D).apply_symm_apply (a,y))
  simp only [insert_entry,Equiv.apply_symm_apply,e,real_inner_smul_left,mul_pow]
  rw [← mul_sum,adjoint_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ((adjoint (mat M)).le_opNorm _).trans (by
    rw [adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left (n y) (norm_nonneg _))

theorem insert_flat (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) :
    ‖mat (insertPair b c j M X)‖ ≤ ‖X‖ * ‖mat M‖ := by
  rw [← adjoint.norm_map (mat _)]
  apply opNorm_le_bound _ (by positivity)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [← adjoint_sq c,mul_assoc ‖X‖]
  exact slot_test b c j M X (fun _ => x) (fun _ => le_rfl)

theorem tail_duplication (j : I) (X : Tail j D) :
    ∑ x, ⟪X,tails j D (splitAt j D x).2⟫^2 = (Fintype.card D:ℝ)*‖X‖^2 := by
  rw [← (splitAt j D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,parse_sq,sum_const,card_univ,nsmul_eq_mul]

theorem slot_cross {j k : I} (h : k ≠ j) (M N : E ⊗[ℝ] E) (X : Tail j D) (Y : Tail k D) :
    |⟪insertPair b c j M X,insertPair b c k N Y⟫| ≤
      (√(Fintype.card D:ℝ)*‖Y‖) * (‖X‖ * (‖mat M‖ * ‖mat N‖)) := by
  have tst := slot_test b c j M X (fun y => mat N (b (y ⟨k,h⟩))) (r := ‖mat N‖)
    fun _ => ((mat N).le_opNorm _).trans_eq (by rw [b.orthonormal.norm_eq_one,mul_one])
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,pair_inner c,mul_pow,mul_pow (√_),sq_sqrt (by positivity),← tail_duplication k Y]
  simp only [insert_entry b c k,real_inner_smul_right]
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  exact tst

theorem unit_cross {j k : I} (h : k ≠ j) (jk : ScalarList J K)
    (u v : UnitIndex J K) (X : Tail j D) (Y : Tail k D) :
    √(finrank ℝ E:ℝ)*|⟪insertPair b c j (unitTensor J K u) X,
      insertPair b c k (unitTensor J K v) Y⟫| ≤ ‖X‖ * ‖Y‖ := by
  have e := slot_cross b c h (unitTensor J K u) (unitTensor J K v) X Y
  rw [← Module.finrank_eq_card_basis b.toBasis] at e
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  calc
    _ = (‖X‖ * ‖Y‖) * ((√(finrank ℝ E:ℝ)*‖mat (unitTensor J K u)‖)*
        (√(finrank ℝ E:ℝ)*‖mat (unitTensor J K v)‖)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (by positivity) (unit_flat jk _)).trans (unit_flat jk _))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Average over the value of a slot by swapping it with an independent coordinate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

omit [Fintype I] [Fintype D] in
def exchangeEntry (j : I) (D : Type) : (I → D) × D ≃ (I → D) × D where
  toFun p := (Function.update p.1 j p.2,p.1 j)
  invFun p := (Function.update p.1 j p.2,p.1 j)
  left_inv p := by simp
  right_inv p := by simp

theorem updating_sum (j : I) (f : (I → D) → ℝ) :
    ∑ x, ∑ a, f (Function.update x j a) = (Fintype.card D:ℝ) * ∑ x, f x := by
  have h := (exchangeEntry j D).sum_comp (fun p => f p.1)
  simpa only [Fintype.sum_prod_type,exchangeEntry,Equiv.coe_fn_mk,sum_const,
    card_univ,nsmul_eq_mul,← mul_sum] using h

def tailEntry (j : I) (X : Tail j D) (x : I → D) :=
  ⟪X,tails j D (splitAt j D x).2⟫

theorem tail_update (j : I) (X : Tail j D) (x : I → D) (a : D) :
    tailEntry j X (Function.update x j a) = tailEntry j X x := by
  have h : (splitAt j D (Function.update x j a)).2 = (splitAt j D x).2 := by
    funext l
    exact Function.update_of_ne l.prop a x
  rw [tailEntry,tailEntry,h]

def tailColumn (k : I) (X : Tail j D) (x : I → D) :=
  ∑ a, tailEntry j X (Function.update x k a) • b a

omit [FiniteDimensional ℝ E] in
theorem fiber_tail_energy (k : I) (X : Tail j D) :
    ∑ x, ‖tailColumn b k X x‖^2 = (Fintype.card D:ℝ)^2 * ‖X‖^2 := by
  have e (x : I → D) (u : D) :
      ⟪tailColumn b k X x,b u⟫ = tailEntry j X (Function.update x k u) := by
    simp only [tailColumn,sum_inner,real_inner_smul_left]
    rw [sum_eq_single_of_mem u (mem_univ u)]
    · rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one]
    intro v _ h
    rw [b.orthonormal.2 h,mul_zero]
  simp_rw [← parse_sq b (tailColumn b k X _),e]
  rw [updating_sum k (fun x => tailEntry j X x ^ 2)]
  unfold tailEntry
  rw [tail_duplication j X,sq (Fintype.card D:ℝ),mul_assoc]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Contract the two free slots before applying Cauchy–Schwarz. This avoids the dimension factor from repeating a tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

theorem update_twice (j k : I) (f : (I → D) → ℝ) :
    ∑ x, ∑ a, ∑ z, f (Function.update (Function.update x j a) k z) =
      (Fintype.card D:ℝ)^2 * ∑ x, f x := by
  rw [updating_sum j (fun x => ∑ z, f (Function.update x k z)),updating_sum k f,sq,mul_assoc]

theorem fiber_gram (h : k ≠ j) (M N : E ⊗[ℝ] E) (X : Tail j D) (Y : Tail k D) :
    ∑ x, ⟪mat M (tailColumn b j Y x),mat N (tailColumn b k X x)⟫ =
      (Fintype.card D:ℝ)^2 * ⟪insertPair b c j M X,insertPair b c k N Y⟫ := by
  let f := fun x => ⟪mat (insertPair b c j M X) (c x),mat (insertPair b c k N Y) (c x)⟫
  rw [pair_inner c,← update_twice j k f]
  apply sum_congr rfl
  intro x _
  simp only [tailColumn,map_sum,map_smul,sum_inner,inner_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro z _
  have u : tailEntry j X (Function.update (Function.update x j a) k z) =
      tailEntry j X (Function.update x k z) := by
    rw [Function.update_comm h.symm,tail_update]
  unfold f
  rw [insert_entry,insert_entry]
  unfold tailEntry at u
  rw [u, Function.update_of_ne h.symm,Function.update_self,Function.update_self]
  change ⟪_ • _, _ • _⟫ = ⟪_ • _,tailEntry k Y (Function.update (Function.update x j a) k z) • _⟫
  rw [tail_update]
  simp only [real_inner_smul_right,real_inner_smul_left,tailEntry]
  ring

omit [FiniteDimensional ℝ E] in
theorem column_gram_bound {A : Type} [Fintype A] (X Y : A → E)
    (M N : E →L[ℝ] E) (u v : ℝ) (up : 0 ≤ u) (vp : 0 ≤ v)
    (q : ∑ i, ‖X i‖^2 ≤ u^2) (r : ∑ i, ‖Y i‖^2 ≤ v^2) :
    |∑ i, ⟪M (X i),N (Y i)⟫| ≤ u*v*(‖M‖*‖N‖) := by
  have h (i : A) : |⟪M (X i),N (Y i)⟫| ≤ (‖X i‖*‖Y i‖)*(‖M‖*‖N‖) := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (M.le_opNorm _) (N.le_opNorm _)
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul q r (by positivity) (sq_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The norm of the cross contraction is at most the product of the two operator norms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

theorem exact_slot_cross (pos : 0 < finrank ℝ E) (h : k ≠ j)
    (M N : E ⊗[ℝ] E) (X : Tail j D) (Y : Tail k D) :
    |⟪insertPair b c j M X,insertPair b c k N Y⟫| ≤
      ‖X‖*‖Y‖*(‖mat M‖*‖mat N‖) := by
  have dp : 0 < Fintype.card D := by rwa [← Module.finrank_eq_card_basis b.toBasis]
  have l := column_gram_bound (tailColumn b j Y) (tailColumn b k X)
    (mat M) (mat N) (Fintype.card D*‖Y‖) (Fintype.card D*‖X‖)
    (by positivity) (by positivity)
    (by rw [fiber_tail_energy,mul_pow]) (by rw [fiber_tail_energy,mul_pow])
  rw [fiber_gram b c h M N X Y,abs_mul,abs_of_nonneg (sq_nonneg _)] at l
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (Fintype.card D:ℝ)^2 by positivity)
  exact l.trans_eq (by ring)

theorem project_insert (P : Submodule ℝ E) (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) :
    firstOp P.starProjection (insertPair b c j M X) =
      insertPair b c j (firstOp P.starProjection M) X := by
  apply mat_injective
  apply ContinuousLinearMap.ext
  intro x
  rw [← c.sum_repr x]
  simp only [map_sum,map_smul,first_apply,insert_entry]

theorem projected_norm (P : Submodule ℝ E)
    (M : E ⊗[ℝ] E) : ‖mat (firstOp P.starProjection M)‖ ≤ ‖mat M‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [first_apply]
  exact (P.norm_starProjection_apply_le _).trans ((mat M).le_opNorm _)

theorem projected_piece (pos : 0 < finrank ℝ E) (h : k ≠ j) (jk : ScalarList J K)
    (P : Submodule ℝ E) (u v : UnitIndex J K) (X : Tail j D) (Y : Tail k D) :
    (finrank ℝ E:ℝ)*|⟪firstOp P.starProjection (insertPair b c j (unitTensor J K u) X),
      firstOp P.starProjection (insertPair b c k (unitTensor J K v) Y)⟫| ≤ ‖X‖*‖Y‖ := by
  rw [project_insert,project_insert]
  refine (mul_le_mul_of_nonneg_left (exact_slot_cross b c pos h _ _ _ _) (by positivity)).trans ?_
  have a (i : UnitIndex J K) := (mul_le_mul_of_nonneg_left (projected_norm P (unitTensor J K i))
    (Real.sqrt_nonneg (finrank ℝ E:ℝ))).trans (unit_flat jk i)
  rw [mul_left_comm]
  refine mul_le_of_le_one_right (by positivity) ?_
  have g := mul_le_mul (a u) (a v) (by positivity) zero_le_one
  rw [one_mul] at g
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)] at g
  exact g

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Assemble all pair insertions at the distinguished slot. Each input norm is bounded by twice the norm of the sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}
omit [FiniteDimensional ℝ E] in

theorem incoherent {A : Type} [Fintype A] {X : A → E} {r : ℝ} (p : 0 < r)
    (small : 2*(Fintype.card A:ℝ) ≤ r)
    (cross : ∀ i j, i ≠ j → r*|⟪X i,X j⟫| ≤ ‖X i‖*‖X j‖) (k : A) :
    ‖X k‖ ≤ 2*‖∑ j, X j‖ := by
  classical
  obtain ⟨i,_,maxi⟩ := exists_max_image univ (fun i => ‖X i‖) ⟨k,mem_univ _⟩
  refine (maxi k (mem_univ _)).trans ?_
  by_cases z : X i = 0
  · rw [z,norm_zero]; positivity
  have n := norm_pos_iff.mpr z
  have t (j) (_ : j ∈ univ) :
      (if j = i then r*‖X i‖^2 else 0) ≤ r*⟪X i,X j⟫ + ‖X i‖^2 := by
    split
    next e =>
      subst j
      rw [real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖X i‖]
    next e =>
      have h := (cross i j (Ne.symm e)).trans
        (mul_le_mul_of_nonneg_left (maxi j (mem_univ _)) n.le)
      linarith only [h,mul_le_mul_of_nonneg_left (neg_le_abs ⟪X i,X j⟫) p.le]
  have s := sum_le_sum t
  rw [sum_ite_eq',ite_eq_left (mem_univ _),sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum,← inner_sum] at s
  apply le_of_mul_le_mul_left _ (mul_pos p n)
  linarith only [s,mul_le_mul_of_nonneg_right small (sq_nonneg ‖X i‖),
    mul_le_mul_of_nonneg_left (real_inner_le_norm (X i) (∑ j, X j)) p.le]

abbrev Pieces (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] (J K : E →L[ℝ] E) :=
  (p : I × UnitIndex J K) → Tail p.1 D

def assemble (J K : E →L[ℝ] E) : Pieces I D J K →ₗ[ℝ] E ⊗[ℝ] F where
  toFun X := ∑ p, insertPair b c p.1 (unitTensor J K p.2) (X p)
  map_add' := by intro x y; simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' := by intro k x; simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sum]

def inserts (J K : E →L[ℝ] E) := LinearMap.range (assemble b c J K)

variable {X : Pieces I D J K} {r : ℝ} {H : E ⊗[ℝ] F}

theorem piece_cross (jk : ScalarList J K) (X : Pieces I D J K)
    (p q : I × UnitIndex J K) (diff : p ≠ q) :
    √(finrank ℝ E:ℝ)*|⟪insertPair b c p.1 (unitTensor J K p.2) (X p),
      insertPair b c q.1 (unitTensor J K q.2) (X q)⟫| ≤ ‖X p‖ * ‖X q‖ := by
  obtain ⟨j,u⟩ := p
  obtain ⟨k,v⟩ := q
  by_cases eq : k = j
  · subst k
    have h : u ≠ v := fun e => diff (by rw [e])
    simp only [insert_inner,unit_inner,ite_eq_right h,mul_zero,abs_zero]
    positivity
  exact unit_cross b c eq jk _ _ _ _

theorem part_norm (jk : ScalarList J K) (X : Pieces I D J K)
    (pos : 0 < finrank ℝ E) (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (p : I × UnitIndex J K) :
    ‖X p‖ ≤ 2*‖assemble b c J K X‖ := by
  let Y : I × UnitIndex J K → E ⊗[ℝ] F := fun a =>
    insertPair b c a.1 (unitTensor J K a.2) (X a)
  have n (a) : ‖Y a‖ = ‖X a‖ := by rw [show Y a = insertPair _ _ _ _ _ from rfl,
    insert_norm,unit_norm,mul_one]
  rw [← n p]
  exact incoherent (X := Y) (by positivity) small
    (fun i j h => by rw [n,n]; exact piece_cross b c jk X i j h) p

theorem assembly_spread (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ r) : Spread (inserts b c J K) r := by
  rintro H ⟨X,rfl⟩
  let m := √(finrank ℝ E:ℝ)
  change m*‖mat (∑ p, insertPair b c p.1 (unitTensor J K p.2) (X p))‖ ≤ _
  rw [map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold m; positivity)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _ : I × UnitIndex J K, 2*‖assemble b c J K X‖ := by
      refine sum_le_sum fun p _ => ?_
      apply (mul_le_mul_of_nonneg_left (insert_flat _ _ _ _ _) (by unfold m; positivity)).trans
      rw [mul_left_comm]
      exact (mul_le_of_le_one_right (norm_nonneg _) (unit_flat jk _)).trans
        (part_norm b c jk X pos small p)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_comm _ (2:ℝ)]
      exact mul_le_mul_of_nonneg_right size (norm_nonneg _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The sum of the norms of incoherent pieces loses only a square root of their count. This improves the flatness estimate used after a spectral cut. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}
omit [FiniteDimensional ℝ E] in

theorem incoherent_energy {A : Type} [Fintype A] {X : A → E} {r l : ℝ} (p : 0 < r)
    (small : 2*(Fintype.card A:ℝ) ≤ r) (lp : 0 < l) (size : 2*(Fintype.card A:ℝ) ≤ l^2)
    (cross : ∀ i j, i ≠ j → r*|⟪X i,X j⟫| ≤ ‖X i‖*‖X j‖) :
    (∑ i, ‖X i‖) ≤ l*‖∑ i, X i‖ := by
  classical
  have row (i : A) (_ : i ∈ univ) :
      r*‖X i‖^2 ≤ r*⟪X i,∑ j, X j⟫ + ‖X i‖*(∑ j, ‖X j‖) := by
    have entry (j : A) (_ : j ∈ univ) :
        (if j = i then r*‖X i‖^2 else 0) ≤ r*⟪X i,X j⟫ + ‖X i‖*‖X j‖ := by
      split
      next h => subst j; rw [real_inner_self_eq_norm_sq]; exact le_add_of_nonneg_right (by positivity)
      next h => linarith only [cross i j (Ne.symm h),
        mul_le_mul_of_nonneg_left (neg_le_abs ⟪X i,X j⟫) p.le]
    simpa only [sum_ite_eq',ite_eq_left (mem_univ _),sum_add_distrib,← mul_sum,
      ← inner_sum] using sum_le_sum entry
  have total := sum_le_sum row
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_inner,real_inner_self_eq_norm_sq,← sum_mul,
    ← sq] at total
  have cs : (∑ i, ‖X i‖)^2 ≤ (Fintype.card A:ℝ) * ∑ i, ‖X i‖^2 := by
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (fun i => ‖X i‖)
  have bound : (∑ i, ‖X i‖^2) ≤ 2*‖∑ i, X i‖^2 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [total,cs,mul_le_mul_of_nonneg_right small
      (by positivity : 0 ≤ ∑ i, ‖X i‖^2)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [cs,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) (Fintype.card A)),
    mul_le_mul_of_nonneg_right size (sq_nonneg ‖∑ i, X i‖)]

theorem assembly_energy_spread {l : ℝ} (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (lp : 0 < l) (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ l^2) :
    Spread (inserts b c J K) l := by
  rintro H ⟨X,rfl⟩
  let Y : I × UnitIndex J K → E ⊗[ℝ] F := fun a =>
    insertPair b c a.1 (unitTensor J K a.2) (X a)
  have n (a) : ‖Y a‖ = ‖X a‖ := by rw [show Y a = insertPair _ _ _ _ _ from rfl,
    insert_norm,unit_norm,mul_one]
  change √(finrank ℝ E:ℝ)*‖mat (∑ p, Y p)‖ ≤ l*‖∑ p, Y p‖
  rw [map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (incoherent_energy (X := Y) (by positivity) small lp size
    (fun i j h => by rw [n,n]; exact piece_cross b c jk X i j h))
  refine sum_le_sum fun p _ => ?_
  rw [n]
  unfold Y
  apply (mul_le_mul_of_nonneg_left (insert_flat _ _ _ _ _) (by positivity)).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (norm_nonneg _) (unit_flat jk _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
