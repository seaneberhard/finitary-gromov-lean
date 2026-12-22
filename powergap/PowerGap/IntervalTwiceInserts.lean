/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPairMass
public import PowerGap.IntervalRemovalBudget
public import PowerGap.IntervalSlotTest
public import PowerGap.PilotPrelude

/-! Average over the value of a slot by swapping it with an independent coordinate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Contract the two free slots before applying Cauchy–Schwarz. This avoids the dimension factor from repeating a tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The norm of the cross contraction is at most the product of the two operator norms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Assemble all pair insertions at the distinguished slot. Each input norm is bounded by twice the norm of the sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The sum of the norms of incoherent pieces loses only a square root of their count. This improves the flatness estimate used after a spectral cut. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Sum the projected Gram matrix by its row bounds, charging the rank only for pieces in the same slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The rank factor is needed only for two summands supported on the same slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The insertion space is stable under all rotations that commute with the scalar list. Its orthogonal complement passes every first-slot harmonic test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Bound the projection of any vector in the insertion space uniformly over the subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The return estimate needs one power of the number of allowed slots, even after the rank cut. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

set_option exponentiation.threshold 25000000

theorem assembly_protected {t : ℕ} (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (big : 6000001 ≤ t) (dim : t^2579996 ≤ finrank ℝ E)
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
end BGT.Gap.Power.Rotations.Interval
end

/-! The two required spread estimates for the insertion space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

set_option exponentiation.threshold 25000000

theorem assembly_twice {t : ℕ} (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (big : 6000001 ≤ t) (dim : t^2579996 ≤ finrank ℝ E)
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
end BGT.Gap.Power.Rotations.Interval
end
