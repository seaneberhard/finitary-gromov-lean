/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotEnergySpread
public import PowerGap.IntervalPilotRegroupSlot
public import PowerGap.PilotPrelude

/-! Sum the projected Gram matrix by its row bounds, charging the rank only for pieces in the same slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : Type} [Fintype A] [Fintype B] {d r : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem grouped_cost {J : Type} [Fintype J] (w : J → J → ℝ) (Y : J → E)
    (f : J → ℝ) (p : ∀ i j, 0 ≤ w i j) (sym : ∀ i j, w i j = w j i)
    (lim : ∀ i, ∑ j, w i j ≤ r)
    (cap : ∀ i j, d*⟪Y i,Y j⟫ ≤ w i j*(f i*f j)) :
    d*‖∑ i, Y i‖^2 ≤ r*∑ i, f i^2 := by
  have row (i : J) : ∑ j, w i j*f i^2 ≤ r*f i^2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (lim i) (sq_nonneg _)
  have col (j : J) : ∑ i, w i j*f j^2 ≤ r*f j^2 := by
    simp_rw [show ∀ i, w i j = w j i from fun i => sym i j]
    exact row j
  have t (i j : J) :
      2*d*⟪Y i,Y j⟫ ≤ w i j*f i^2 + w i j*f j^2 := by
    linarith only [cap i j,mul_nonneg (p i j) (sq_nonneg (f i-f j))]
  have total := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => t i j))
  simp only [sum_add_distrib,← mul_sum,← inner_sum,← sum_inner,real_inner_self_eq_norm_sq] at total
  have a := sum_le_sum (s := univ) fun i _ => row i
  have b := sum_le_sum (s := univ) fun i _ => col i
  rw [sum_comm] at b
  rw [← mul_sum] at a b
  linarith only [total,a,b]

theorem grouped_rank (rp : 0 ≤ r) (Y : A × B → E) (f : A × B → ℝ)
    (cap : ∀ i j : A × B, i.1 = j.1 → d*⟪Y i,Y j⟫ ≤ r*(f i*f j))
    (off : ∀ i j : A × B, i.1 ≠ j.1 → d*⟪Y i,Y j⟫ ≤ f i*f j)
    (pos : ∀ i, 0 ≤ f i) :
    d*‖∑ i, Y i‖^2 ≤ (Fintype.card B*r+Fintype.card (A × B))*(∑ i, f i^2) := by
  classical
  let w (i j : A × B) := (if j.1 = i.1 then r else 0)+1
  refine grouped_cost w Y f (fun i j => ?_) (fun i j => ?_) (fun i => ?_) ?_
  · unfold w
    split <;> positivity
  · simp only [w,eq_comm]
  · simp only [w,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [Fintype.sum_prod_type,sum_comm]
    simp
  intro i j
  have g := mul_nonneg (pos i) (pos j)
  unfold w
  split
  next h => exact (cap i j h.symm).trans (mul_le_mul_of_nonneg_right (by linarith) g)
  next h => simpa using off i j (Ne.symm h)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The rank factor is needed only for two summands supported on the same slot. -/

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

omit [FiniteDimensional ℝ E] in

theorem square_energy {A : Type} [Fintype A] {X : A → E} {r : ℝ} (p : 0 < r)
    (small : 2*(Fintype.card A:ℝ) ≤ r)
    (cross : ∀ i j, i ≠ j → r*|⟪X i,X j⟫| ≤ ‖X i‖*‖X j‖) :
    (∑ i, ‖X i‖^2) ≤ 2*‖∑ i, X i‖^2 := by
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
  apply le_of_mul_le_mul_left _ p
  linarith only [total,cs,mul_le_mul_of_nonneg_right small
      (by positivity : 0 ≤ ∑ i, ‖X i‖^2)]

theorem single_projected (jk : ScalarList J K) (P : Submodule ℝ E)
    (u : UnitIndex J K) (j : I) (X : Tail j D) :
    √(finrank ℝ E:ℝ)*‖firstOp P.starProjection (insertPair b c j (unitTensor J K u) X)‖ ≤
      √(finrank ℝ P:ℝ)*‖X‖ := by
  refine (mul_le_mul_of_nonneg_left (first_rank _ _) (by positivity)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (insert_flat _ _ _ _ _) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (norm_nonneg _) (unit_flat jk _)

theorem first_finite_sum {A : Type} [Fintype A] (W : A → E ⊗[ℝ] F) (P : Submodule ℝ E) :
    firstOp P.starProjection (∑ i, W i) = ∑ i, firstOp P.starProjection (W i) := by
  apply mat_injective
  apply ContinuousLinearMap.ext
  intro x
  simp only [first_apply,map_sum,sum_apply]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The insertion space is stable under all rotations that commute with the scalar list. Its orthogonal complement passes every first-slot harmonic test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

omit [FiniteDimensional ℝ F] in
theorem insert_mem (j : I) (u : UnitIndex J K) (W : Tail j D) :
    insertPair b c j (unitTensor J K u) W ∈ inserts b c J K := by
  let p : I × UnitIndex J K := (j,u)
  let Y : Pieces I D J K := Pi.single p W
  refine ⟨Y,?_⟩
  change (∑ q, insertPair b c q.1 (unitTensor J K q.2) (Y q)) = _
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · rw [show Y p = W from Pi.single_eq_same _ _]
  intro q _ e
  rw [show Y q = 0 from Pi.single_eq_of_ne e _,map_zero]

theorem inserts_orth {T : E ⊗[ℝ] F} (h : T ∈ (inserts b c J K)ᗮ) :
    FirstHarmonic b c J K T := by
  intro j y
  apply unit_span
  intro u
  rw [← insert_test]
  exact (Submodule.mem_orthogonal _ _).mp h _ (insert_mem _ _ _ _ _)

variable [DecidableEq D]

def rotatedParts (V : Rot E) (X : Pieces I D J K) : Pieces I D J K :=
  fun p => liftRot b (tails p.1 D) V (X p)

theorem assembly_rotate (j : J*op V = op V*J) (k : K*op V = op V*K) (X : Pieces I D J K) :
    rotateFirst b c V (assemble b c J K X) = assemble b c J K (rotatedParts b V X) := by
  change rotateFirst b c V (∑ p, insertPair b c p.1 (unitTensor J K p.2) (X p)) =
    ∑ p, insertPair b c p.1 (unitTensor J K p.2) (rotatedParts b V X p)
  rw [map_sum]
  exact sum_congr rfl fun p _ => by rw [insert_rotate,unit_fixed j k]; rfl

theorem inserts_project (j : J*op V = op V*J) (k : K*op V = op V*K) (T : E ⊗[ℝ] F) :
    (inserts b c J K).starProjection (rotateFirst b c V T) =
      rotateFirst b c V ((inserts b c J K).starProjection T) := by
  let L := inserts b c J K
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change rotateFirst b c V (L.starProjection T) ∈ L
    have m : L.starProjection T ∈ L := (L.orthogonalProjectionOnto T).prop
    obtain ⟨X,e⟩ := m
    exact ⟨rotatedParts b V X,by rw [← e,assembly_rotate b c j k]⟩
  rintro _ ⟨X,rfl⟩
  let Y : Pieces I D J K := fun p => (liftRot b (tails p.1 D) V).symm (X p)
  have e : rotateFirst b c V (assemble b c J K Y) = assemble b c J K X := by
    rw [assembly_rotate b c j k]
    exact congrArg _ (funext fun p => LinearIsometryEquiv.apply_symm_apply _ _)
  rw [← e,← map_sub,LinearIsometryEquiv.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero _ _ (show assemble b c J K Y ∈ L from ⟨Y,rfl⟩)

theorem inserts_stable {A : Type} [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}
    (j : Central s U J) (k : Central s U K) :
    BlockStable b c s U (inserts b c J K) :=
  fun _ h _ => inserts_project b c (central_rel j h) (central_rel k h) _

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bound the projection of any vector in the insertion space uniformly over the subspace. -/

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

theorem insertion_rank (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (P : Submodule ℝ E) (H : E ⊗[ℝ] F) (h : H ∈ inserts b c J K) :
    (finrank ℝ E:ℝ)*‖firstOp P.starProjection H‖^2 ≤
      (4*(finrank ℝ P:ℝ)+Fintype.card (I × UnitIndex J K))*(2*‖H‖^2) := by
  obtain ⟨X,rfl⟩ := h
  let Y : I × UnitIndex J K → E ⊗[ℝ] F := fun a =>
    insertPair b c a.1 (unitTensor J K a.2) (X a)
  let Z := fun a => firstOp P.starProjection (Y a)
  have n (a) : ‖Y a‖ = ‖X a‖ := by rw [show Y a = insertPair _ _ _ _ _ from rfl,
    insert_norm,unit_norm,mul_one]
  have u : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have e := square_energy (X := Y) (by positivity) small
    (fun i j h => by rw [n,n]; exact piece_cross b c jk X i j h)
  change (finrank ℝ E:ℝ)*‖firstOp P.starProjection (∑ a, Y a)‖^2 ≤ _*(2*‖∑ a, Y a‖^2)
  rw [first_finite_sum]
  refine le_trans (grouped_rank (Nat.cast_nonneg (finrank ℝ P)) Z (fun i => ‖Y i‖)
    ?_ ?_ (fun i => norm_nonneg _)) ?_
  · intro i j _
    rw [n,n]
    refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)).trans ?_
    have w (a : I × UnitIndex J K) :
        √(finrank ℝ E:ℝ)*‖Z a‖ ≤ √(finrank ℝ P:ℝ)*‖X a‖ := single_projected b c jk P _ _ _
    have f := mul_le_mul (w i) (w j) (by positivity) (by positivity)
    rwa [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity),mul_mul_mul_comm
      (√(finrank ℝ P:ℝ)),Real.mul_self_sqrt (by positivity)] at f
  · intro i j ne
    rw [n,n]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (projected_piece b c pos (Ne.symm ne) jk P i.2 j.2 (X i) (X j))

  · exact mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_right u (by positivity)) _) e
      (by positivity) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The return estimate needs one power of the number of allowed slots, even after the rank cut. -/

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

set_option exponentiation.threshold 1500000

theorem assembly_protected {t : ℕ} (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (big : 6000001 ≤ t) (dim : t^287396 ≤ finrank ℝ E)
    (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t 920)^2) :
    StableSpread (inserts b c J K) (power t 920) (t^(splitSize t (finrank ℝ E))) := by
  refine ⟨assembly_energy_spread b c jk pos small (power_pos big _) size,?_⟩
  intro P rank H h
  have sqr : (power t 920)^2 = power t 1840 := by rw [sq,power_mul]
  have u : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t (splitSize t (finrank ℝ E)) := by
    rw [sqr] at size
    linarith only [size,power_mono big (by have := splitSize_lo t (finrank ℝ E); omega : 1840 ≤ (splitSize t (finrank ℝ E))),
      Nat.cast_nonneg (α := ℝ) (Fintype.card (I × UnitIndex J K))]
  have rp : (finrank ℝ P:ℝ) ≤ power t (splitSize t (finrank ℝ E)) := Nat.cast_le.mpr rank
  have room : 4000*power t 1840*power t (splitSize t (finrank ℝ E)) ≤ (finrank ℝ E:ℝ) := by
    rw [mul_assoc,power_mul]
    exact (power_gain big (by omega : 1840+(splitSize t (finrank ℝ E)) < (splitSize t (finrank ℝ E))+2047) (by norm_num)).trans
      (Nat.cast_le.mpr (split_power big dim le_rfl))
  have cap : (finrank ℝ E:ℝ)*‖firstOp P.starProjection H‖^2 ≤
      (5*power t (splitSize t (finrank ℝ E)))*(2*‖H‖^2) :=
    (insertion_rank b c jk pos small P H h).trans
      (mul_le_mul_of_nonneg_right (by linarith only [rp,u]) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sqr]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (finrank ℝ E:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_right room (sq_nonneg ‖H‖),
    mul_le_mul_of_nonneg_left cap (power_pos big 1840).le]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The two required spread estimates for the insertion space. -/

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

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

set_option exponentiation.threshold 1500000

theorem assembly_twice {t : ℕ} (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (big : 6000001 ≤ t) (dim : t^287396 ≤ finrank ℝ E)
    (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t (spreadDegree t (finrank ℝ E)))^2) :
    TwiceSpread (inserts b c J K) (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))) := by
  have room := twice_price big dim
  let m := power t (halfDegree t (finrank ℝ E))
  have p : 100 ≤ m := (by norm_num : (100:ℝ) ≤ 6000001).trans
    (power_big big _ (by unfold halfDegree; omega))
  have q : power t (spreadDegree t (finrank ℝ E)) ≤ m^2 := by
    unfold m
    rw [sq,power_mul]
    apply power_mono big
    unfold spreadDegree halfDegree
    omega
  refine ⟨assembly_energy_spread b c jk pos small (power_pos big _) size,?_,p,
    power_one big _,q,?_⟩
  · intro P rank H h
    have u : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t (splitSize t (finrank ℝ E)) := by
      rw [spread_degree_sq] at size
      linarith only [size,power_mono big (by have := powerLength_hi t (finrank ℝ E); have := splitSize_lo t (finrank ℝ E); omega :
        powerLength t (finrank ℝ E)+40 ≤ (splitSize t (finrank ℝ E))),
        Nat.cast_nonneg (α := ℝ) (Fintype.card (I × UnitIndex J K))]
    have rp : (finrank ℝ P:ℝ) ≤ power t (splitSize t (finrank ℝ E)) := Nat.cast_le.mpr rank
    have cap : (finrank ℝ E:ℝ)*‖firstOp P.starProjection H‖^2 ≤
        (5*power t (splitSize t (finrank ℝ E)))*(2*‖H‖^2) :=
      (insertion_rank b c jk pos small P H h).trans
        (mul_le_mul_of_nonneg_right (by linarith only [rp,u]) (by positivity))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (finrank ℝ E:ℝ) by positivity)
    linarith only [mul_le_mul_of_nonneg_right room (sq_nonneg ‖H‖),
      mul_le_mul_of_nonneg_left cap (sq_nonneg (power t (halfDegree t (finrank ℝ E))))]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
  refine le_trans ?_ room
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (sq_nonneg _)) (Nat.cast_nonneg _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Early removal gives additional control of the next insertion component. -/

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

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem early_drop (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^65)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 920) (t^(splitSize t (finrank ℝ E))))
    (wide : StableSpread L l (t^(splitSize t (finrank ℝ E)))) (lp : 1 ≤ l)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ blockTrack t i h*tower t 20760) :
    ∃ W, l * ‖L.starProjection W‖ ≤ 1/20 ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b c s U W (tower t 5*ε/4) ∧
      ‖firstOp Qᗮ.starProjection (T-L.starProjection T-W)‖ ≤ (tower t 20640)⁻¹ := by
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans norm
  have zf : InPlace b c s U Z ε := (stable.orth b c).project b c fix
  have sm := mul_le_mul_of_nonneg_right (removal_factor big a.dim) p
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 20760 := by
    have w := tower_pos t 5
    nlinarith only [sm,cost,p,mul_nonneg w.le p]
  have room := capture_dim big a.rank
  have dim := a.rank
  have tp : 1 ≤ t := by omega
  have pos : 0 < finrank ℝ E := (by positivity : 0 < t^287396).trans_le dim
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    zn (rigid_rel a) pos (by omega) zf (ok.trans (removal_limit big a.stage i))
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b c s U W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have wn : ‖W‖ ≤ 2/3 := return_small b c a ord stable kill spread rank.le
    (Lᗮ.orthogonalProjectionOnto T).prop zn rfl flat w (by linarith only [cost])
  refine ⟨W,wide.return_bound rank.le lp (Lᗮ.orthogonalProjectionOnto T).prop zn rfl rfl,
    wn,w,?_⟩
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  have dp := inv_nonneg.mpr (tower_pos t 20640).le
  exact (first_capture captures rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A flat exclusion up to a previous order suffices for the next projected test. -/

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

set_option exponentiation.threshold 1200000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

def Reject (b : OrthonormalBasis D ℝ E) (s : Finset A) (U : A → Rot E)
    (J K : E →L[ℝ] E) (M : ℕ) (τ : ℝ) : Prop :=
  ∀ {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F), Fintype.card I ≤ M →
    ∀ {T : E ⊗[ℝ] F}, ‖T‖ = 1 → (finrank ℝ E:ℝ)*‖marginal T‖ ≤ 10 →
      FirstHarmonic b c J K T →
        ∃ V ∈ relatives s U, τ < 2*‖T-rotateFirst b c V T‖

omit [Finite A] in
theorem tier_return {B M : ℕ} {τ : ℝ} (big : 6000001 ≤ t)
    (prev : Reject b s U J K M τ) (ord : Fintype.card I ≤ M)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (rank : finrank ℝ P ≤ t^(splitSize t (finrank ℝ E))) (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2)
    (fixed : InPlace b c s U W ε) (cost : 4*ε ≤ τ) :
    ‖W‖ ≤ 2/3 := by
  obtain ⟨small,low⟩ := spread.return_flat rank (power_one big _)
    hz norm hw flat
  let X := Lᗮ.starProjection W
  have fn : InPlace b c s U X ε := (stable.orth b c).project b c fixed
  have goal : ‖X‖ ≤ 3/5 := by
    by_contra! high
    have p : 0 < ‖X‖ := by linarith
    have harm := kill _ (Lᗮ.smul_mem (‖X‖⁻¹) (show X ∈ Lᗮ from (Lᗮ.orthogonalProjectionOnto W).prop))
    obtain ⟨V,hV,bad⟩ := prev c ord
      (by rw [norm_smul,norm_inv,Real.norm_of_nonneg p.le,inv_mul_cancel₀ p.ne'])
      (renorm_flat high low) harm
    rw [map_smul,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg p.le,
      mul_left_comm,lt_inv_mul_iff₀ p] at bad
    have k := fn V hV
    have n := ((norm_nonneg _).trans k)
    nlinarith only [k,n,bad,high,cost]
  have eq : X = W-L.starProjection W := by unfold X; rw [L.starProjection_orthogonal]; rfl
  rw [eq] at goal
  linarith only [goal,small,norm_le_norm_sub_add W (L.starProjection W)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Remove a low rank contribution using a smaller order of flat exclusion. -/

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

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem tier_drop {B M : ℕ} {τ : ℝ} (a : Ready big i h s U J K)
    (prev : Reject b s U J K M τ) (ord : Fintype.card I ≤ M)
    (cap : τ ≤ blockTrack t i h*tower t 20760)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (wide : StableSpread L l (t^(splitSize t (finrank ℝ E)))) (lp : 1 ≤ l)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ τ) :
    ∃ W, l * ‖L.starProjection W‖ ≤ 1/20 ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b c s U W (tower t 5*ε/4) ∧
      ‖firstOp Qᗮ.starProjection (T-L.starProjection T-W)‖ ≤ (tower t 20640)⁻¹ := by
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans norm
  have zf : InPlace b c s U Z ε := (stable.orth b c).project b c fix
  have sm := mul_le_mul_of_nonneg_right (removal_factor big a.dim) p
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 20760 := by
    have w := tower_pos t 5
    nlinarith only [sm,cost,cap,p,mul_nonneg w.le p]
  have room := capture_dim big a.rank
  have dim := a.rank
  have tp : 1 ≤ t := by omega
  have pos : 0 < finrank ℝ E := (by positivity : 0 < t^287396).trans_le dim
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    zn (rigid_rel a) pos (by omega) zf (ok.trans (removal_limit big a.stage i))
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b c s U W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have wn : ‖W‖ ≤ 2/3 := tier_return b c big prev ord stable kill spread rank.le
    (Lᗮ.orthogonalProjectionOnto T).prop zn rfl flat w (by linarith only [cost])
  refine ⟨W,wide.return_bound rank.le lp (Lᗮ.orthogonalProjectionOnto T).prop zn rfl rfl,
    wn,w,?_⟩
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  have dp := inv_nonneg.mpr (tower_pos t 20640).le
  exact (first_capture captures rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Iterate the low-order contraction, retaining the saving from all subsequent insertions. -/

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

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [DecidableEq (Rot E)] in
theorem early_linear (M : E →L[ℝ] E) (a : ℝ) (T : E ⊗[ℝ] F) :
    firstOp M (a • T) = a • firstOp M T := by
  apply mat_injective
  ext x
  simp only [first_apply,map_smul,smul_apply]

theorem early_repeat (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^65)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 920) (t^(splitSize t (finrank ℝ E))))
    (wide : StableSpread L l (t^(splitSize t (finrank ℝ E)))) (lp : 1 ≤ l)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (small : l*(tower t 20640)⁻¹ ≤ 1/20)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ blockTrack t i h*tower t 20760) :
    l * ‖firstOp Qᗮ.starProjection T‖ ≤ l * ‖L.starProjection T‖ + 1 + l*(2/3)^q := by
  have p₀ := zero_le_one.trans lp
  induction q generalizing T ε with
  | zero =>
    have s := (first_contract Qᗮ T).trans norm
    rw [pow_zero,mul_one]
    linarith only [mul_le_mul_of_nonneg_left s p₀,mul_nonneg p₀ (norm_nonneg (L.starProjection T))]
  | succ q ih =>
    let B := tower t 5
    have bp : 1 ≤ B := tower_one _ _
    have pos : 0 < B := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨W,h,k,w,y⟩ := early_drop b c a ord stable kill spread wide lp captures
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    have f := ih wn wf ep cost
    rw [early_linear,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 3/2)] at f
    have i := norm_le_norm_sub_add (firstOp Qᗮ.starProjection T)
      (firstOp Qᗮ.starProjection (L.starProjection T))
    rw [← first_sub] at i
    have j := norm_le_norm_sub_add (firstOp Qᗮ.starProjection (T-L.starProjection T))
      (firstOp Qᗮ.starProjection W)
    rw [← first_sub] at j
    have d := i.trans (add_le_add (j.trans (add_le_add y le_rfl)) (first_contract _ _))
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left d p₀,f,h,small]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Iterated removal with a prescribed previous order. -/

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

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem tier_repeat {B M : ℕ} {τ : ℝ} (a : Ready big i h s U J K)
    (prev : Reject b s U J K M τ) (ord : Fintype.card I ≤ M)
    (cap : τ ≤ blockTrack t i h*tower t 20760)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ τ) :
    ∃ H ∈ L, ‖firstOp Qᗮ.starProjection (T-H)‖ ≤
      3*(tower t 20640)⁻¹ + (2/3:ℝ)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0, L.zero_mem, ?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract Qᗮ T).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos t _).le)))
  | succ q ih =>
    let B := tower t 5
    have bp : 1 ≤ B := tower_one _ _
    have pos : 0 < B := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨W,_,k,w,y⟩ := tier_drop b c a prev ord cap stable kill spread spread (power_one big _) captures
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨H,h,d⟩ := ih wn wf ep cost
    refine ⟨L.starProjection T + (2/3:ℝ) • H,
      L.add_mem (starProjection_apply_mem _ _) (L.smul_mem _ h), ?_⟩
    have eq : T - (L.starProjection T + (2/3:ℝ) • H) =
        (T - L.starProjection T - W) - (- (2/3:ℝ)) • ((3/2:ℝ) • W-H) := by module
    rw [eq,first_sub,early_linear]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonpos (by norm_num : -(2/3:ℝ) ≤ 0), pow_succ]
    linarith only [y,d]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Use a uniform loss per induction step, independent of the number of coordinates. -/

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

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem tier_fit {B M : ℕ} (a : Ready big i h s U J K)
    (prev : Reject b s U J K M (tower t 18500*ε)) (ord : Fintype.card I ≤ M)
    (cap : tower t 18500*ε ≤ blockTrack t i h*tower t 20760) (p : 0 ≤ ε)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1)
    (fix : InPlace b c s U T ε) :
    ∃ H ∈ L, ‖firstOp Qᗮ.starProjection (T-H)‖^2 ≤ (tower t 9100)⁻¹ := by
  have u : (tower t 5)^(2*t^9400)*ε ≤ tower t 18500*ε := by
    apply mul_le_mul_of_nonneg_right _ p
    refine le_trans ?_ (tower_mono big (by decide : 9406 ≤ 18500))
    unfold tower
    rw [← pow_mul,mul_left_comm,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      (pow_succ' t (5+9400)).symm.le)
  obtain ⟨H,r,w⟩ := tier_repeat b c a prev ord cap stable kill spread captures norm fix p _ u
  refine ⟨H,r,?_⟩
  have j : (2/3:ℝ)^(2*t^9400) ≤ (tower t 9400)⁻¹ := by
    unfold tower
    rw [pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have d := one_div_le_one_div_of_le (tower_pos t 9400)
    (tower_mono big (by decide : 9400 ≤ 20640))
  rw [one_div,one_div] at d
  have m : 4*tower t 9100 ≤ tower t 9400 := by
    have o : 4 ≤ tower t 9100 := (by norm_num : (4:ℝ) ≤ 80000).trans
      (tower_big big _ (by decide))
    exact (mul_le_mul_of_nonneg_right o (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have x : 4*(tower t 9400)⁻¹ ≤ (tower t 9100)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact m
  have y : ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ (tower t 9100)⁻¹ := by
    linarith only [j,w,d,x]
  exact (pow_le_pow_left₀ (norm_nonneg _) y 2).trans (sq_le
    (inv_nonneg.mpr (tower_pos _ _).le) (inv_le_one_of_one_le₀ (tower_one _ _)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
