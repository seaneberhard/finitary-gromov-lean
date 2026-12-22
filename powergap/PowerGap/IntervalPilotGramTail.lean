/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotEnergySpread
public import PowerGap.IntervalPilotFieldLine
public import PowerGap.IntervalPilotRegroupSlot
public import PowerGap.PilotPrelude

/-! Remove the four scalar translates of the exceptional space. All remaining lines allow independent sign changes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem perp_symmetry (h : P ≤ Qᗮ) : Q ≤ Pᗮ := by
  intro v a
  exact (mem_orthogonal _ _).mpr fun w b => (mem_orthogonal' _ _).mp (h b) v a

def forbidden (J K : E →L[ℝ] E) (Q : Submodule ℝ E) : Submodule ℝ E :=
  (Q ⊔ Q.map J.toLinearMap) ⊔ (Q.map K.toLinearMap ⊔ Q.map (J*K).toLinearMap)

theorem forbidden_rank (J K : E →L[ℝ] E) (Q : Submodule ℝ E) :
    finrank ℝ (forbidden J K Q) ≤ 4 * finrank ℝ Q := by
  refine (add_rank_bound _ _).trans ?_
  apply le_trans (Nat.add_le_add (add_rank_bound _ _) (add_rank_bound _ _))
  rw [show 4*finrank ℝ Q = (finrank ℝ Q + finrank ℝ Q) + (finrank ℝ Q + finrank ℝ Q) by omega]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (finrank_map_le _ _))
    (Nat.add_le_add (finrank_map_le _ _) (finrank_map_le _ _))

theorem field_free (s : ScalarList J K) (h : x ∈ (forbidden J K Q)ᗮ) :
    fieldLine J K x ≤ Qᗮ := by
  obtain ⟨j,k,a,_⟩ := field_skew s
  have b : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
  have m {D : E →L[ℝ] E} (g : adjoint D = -D)
      (q : Q.map D.toLinearMap ≤ forbidden J K Q) :
      D x ∈ Qᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro z w
    rw [← adjoint_inner_left,g,neg_apply,inner_neg_left,
      (mem_orthogonal _ _).mp h (D z) (q ⟨z,w,rfl⟩),neg_zero]
  exact fieldLine_le.mpr ⟨orthogonal_le b h,m j (le_trans le_sup_right le_sup_left),
    m k (le_trans le_sup_left le_sup_right),m a (le_trans le_sup_right le_sup_right)⟩

theorem skew_preserves_orthogonal (a : adjoint A = -A)
    (h : ∀ z ∈ P, A z ∈ P) (v : x ∈ Pᗮ) : A x ∈ Pᗮ := by
  apply (mem_orthogonal _ _).mpr
  intro z w
  rw [← adjoint_inner_left,a,neg_apply,inner_neg_left,
    (mem_orthogonal _ _).mp v _ (h z w),neg_zero]

theorem field_orthogonal (s : ScalarList J K) (h : y ∈ (fieldLine J K x)ᗮ) :
    fieldLine J K y ≤ (fieldLine J K x)ᗮ := by
  obtain ⟨j,k,_⟩ := field_skew s
  obtain ⟨u,v⟩ := field_stable s x
  have a := skew_preserves_orthogonal k v h
  exact fieldLine_le.mpr ⟨h,skew_preserves_orthogonal j u h,a,skew_preserves_orthogonal j u a⟩

omit [FiniteDimensional ℝ E] in
theorem field_sub (h : fieldLine J K x ≤ P) (g : fieldLine J K y ≤ P) :
    fieldLine J K (x-y) ≤ P := by
  obtain ⟨a,b,c,d⟩ := fieldLine_le.mp h
  obtain ⟨e,f,i,j⟩ := fieldLine_le.mp g
  rw [fieldLine_le,map_sub,map_sub,map_sub]
  exact ⟨P.sub_mem a e,P.sub_mem b f,P.sub_mem c i,P.sub_mem d j⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The scalar pair matrices preserve the common exceptional space and its orthogonal complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I} {T : E ⊗[ℝ] Tail i D}

theorem full_line (s : ScalarList J K) {x : E} (h : x ∈ (forbidden J K Q)ᗮ) :
    fieldLine J K x ≤ (forbidden J K Q)ᗮ := by
  have hQ : Q ≤ (fieldLine J K x)ᗮ := perp_symmetry (field_free s h)
  have l (z : E) (w : z ∈ Q) := fieldLine_le.mp (field_orthogonal s (hQ w))
  apply perp_symmetry
  refine sup_le (sup_le hQ ?_) (sup_le ?_ ?_)
  · rintro _ ⟨z,w,rfl⟩; exact (l z w).2.1
  · rintro _ ⟨z,w,rfl⟩; exact (l z w).2.2.1
  rintro _ ⟨z,w,rfl⟩; exact (l z w).2.2.2

theorem scalar_preserves (s : ScalarList J K) {x : E} (h : x ∈ forbidden J K Q) :
    fieldLine J K x ≤ forbidden J K Q := by
  obtain ⟨j,k,a,_⟩ := field_skew s
  have l (z : E) (w : z ∈ (forbidden J K Q)ᗮ) := fieldLine_le.mp (full_line s w)
  apply fieldLine_le.mpr
  rw [← orthogonal_orthogonal (forbidden J K Q)] at h
  have v := skew_preserves_orthogonal j (fun z w => (l z w).2.1) h
  have u := skew_preserves_orthogonal k (fun z w => (l z w).2.2.1) h
  have p := skew_preserves_orthogonal a (fun z w => (l z w).2.2.2) h
  rw [orthogonal_orthogonal] at h v u p
  exact ⟨h,v,u,p⟩

theorem unit_line (J K : E →L[ℝ] E) (v : UnitIndex J K) (x : E) :
    mat (unitTensor J K v) x ∈ fieldLine J K x := by
  have m : unitTensor J K v ∈ pairSpace J K :=
    (stdOrthonormalBasis ℝ (pairSpace J K) v).prop
  obtain ⟨⟨a,b,c,d⟩,e⟩ := m
  rw [← e]
  change mat (vec _) x ∈ _
  rw [mat_vec]
  obtain ⟨w,u,g,k⟩ := (fieldLine_le (x := x) (J := J) (K := K)).mp le_rfl
  simp only [add_apply,smul_apply]
  exact add_mem (add_mem (add_mem (smul_mem _ _ w) (smul_mem _ _ u)) (smul_mem _ _ g))
    (smul_mem _ _ k)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Move one index from the row set to the traced coordinates of a flattening. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

def rr (hi : i ∈ s) : ↥(s.erase i) ≃ {k : s // k ≠ ⟨i,hi⟩} where
  toFun j := ⟨⟨j.val,(mem_erase.mp j.prop).2⟩,fun h =>
    (mem_erase.mp j.prop).1 (congrArg Subtype.val h)⟩
  invFun j := ⟨j.val.val,mem_erase.mpr ⟨fun h => j.prop (Subtype.ext h),j.val.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cc (hi : i ∈ s) : Vacant s ≃ {j : Vacant (s.erase i) // j ≠ ⟨i,notMem_erase _ _⟩} where
  toFun j := ⟨⟨j.val,fun h => j.prop (mem_erase.mp h).2⟩,fun h =>
    j.prop ((congrArg Subtype.val h).symm ▸ hi)⟩
  invFun j := ⟨j.val.val,fun h => j.val.prop (mem_erase.mpr ⟨fun u => j.prop (Subtype.ext u),h⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def peel (D : Type) (hi : i ∈ s) : (s → D) ≃ D × (↥(s.erase i) → D) :=
  (splitAt (⟨i,hi⟩ : s) D).trans
    (Equiv.prodCongr (Equiv.refl D) (Equiv.arrowCongr (rr hi).symm (Equiv.refl D)))

def back (D : Type) (hi : i ∈ s) :
    (Vacant (s.erase i) → D) ≃ D × (Vacant s → D) :=
  (splitAt (⟨i,notMem_erase _ _⟩ : Vacant (s.erase i)) D).trans
    (Equiv.prodCongr (Equiv.refl D) (Equiv.arrowCongr (cc hi).symm (Equiv.refl D)))

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem move_layout (hi : i ∈ s) (T : (I → D) → ℝ)
    (x : s → D) (z : Vacant s → D) :
    layout s T x z =
      layout (s.erase i) T (peel D hi x).2 ((back D hi).symm ((peel D hi x).1,z)) := by
  let w := (splitSet s D).symm (x,z)
  have a : splitSet s D w = (x,z) := (splitSet _ _).apply_symm_apply _
  have l : (splitSet (s.erase i) D w).1 = (peel D hi x).2 := by
    funext j
    exact congrArg (fun p => p.1 ((rr hi j).val)) a
  have r : (splitSet (s.erase i) D w).2 = (back D hi).symm ((peel D hi x).1,z) := by
    apply (back D hi).injective
    rw [(back D hi).apply_symm_apply]
    exact Prod.ext (congrArg (fun p => p.1 ⟨i,hi⟩) a) (congrArg (fun p : (s → D) × (Vacant s → D) => p.2) a)
  rw [layout,layout,← l,← r,Prod.mk.eta,(splitSet _ _).symm_apply_apply]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! After moving one row to the columns its coordinate restriction can only lower the purity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [Fintype I] [Fintype D] in
theorem mask_peel (hi : i ∈ s) (q : Finset D) (x : s → D) :
    mask q x = gate q (peel D hi x).1 * mask q (peel D hi x).2 := by
  let a : s := ⟨i,hi⟩
  unfold mask
  rw [← mul_prod_erase _ _ (mem_univ a)]
  congr 1
  rw [prod_subtype _ (p := fun j => j ≠ a) (by simp),← (rr hi).prod_comp]
  rfl

omit [Fintype I] [Fintype D] in
theorem move_table (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ)
    (x : s → D) (z : Vacant s → D) :
    table q s T x z = gate q (peel D hi x).1 *
      table q (s.erase i) T (peel D hi x).2 ((back D hi).symm ((peel D hi x).1,z)) := by
  rw [table,mask_peel hi,move_layout hi,table,mul_assoc]

def removeRow (hi : i ∈ s) (L : (s → D) → A → ℝ)
    (x : ↥(s.erase i) → D) (p : D × A) := L ((peel D hi).symm (p.1,x)) p.2

theorem remove_cost (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ) :
    mass (removeRow hi (table q s T)) ≤ pureCut q (s.erase i) T := by
  refine le_trans ?_ (mass_scale_col (table q (s.erase i) T)
    (fun z => gate q (back D hi z).1) (by intro z; unfold gate; split <;> norm_num))
  refine le_of_eq (mass_equiv (Equiv.refl _) (back D hi).symm ?_)
  intro a b
  rw [removeRow,move_table hi,(peel D hi).apply_symm_apply,(back D hi).apply_symm_apply]
  rfl

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem peel_update (hi : i ∈ s) (x : s → D) (a : D) :
    peel D hi (update x ⟨i,hi⟩ a) = (a,(peel D hi x).2) := by
  apply Prod.ext
  · exact update_self _ _ _
  funext j
  exact update_of_ne (rr hi j).prop _ _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Put two selected coordinates first and control their replacement in the original array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

def twoFront (D : Type) (hi : i ∈ s) (hj : j ∈ s.erase i) :
    (s → D) ≃ (D × D) × (↥((s.erase i).erase j) → D) :=
  (peel D hi).trans ((Equiv.prodCongr (Equiv.refl _) (peel D hj)).trans
    (Equiv.prodAssoc _ _ _).symm)

def twoBack (D : Type) (hi : i ∈ s) (hj : j ∈ s.erase i) :
    (Vacant ((s.erase i).erase j) → D) ≃ (D × D) × (Vacant s → D) :=
  (back D hj).trans ((Equiv.prodCongr (Equiv.refl _) (back D hi)).trans
    (Equiv.prodAssoc _ _ _).symm)

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem front_update (hi : i ∈ s) (hj : j ∈ s.erase i) (x : s → D) (a b : D) :
    update (update x ⟨i,hi⟩ a) ⟨j,(mem_erase.mp hj).2⟩ b =
      (twoFront D hi hj).symm ((a,b),(twoFront D hi hj x).2) := by
  apply (twoFront D hi hj).eq_symm_apply.mpr
  let j' : s := ⟨j,(mem_erase.mp hj).2⟩
  let i' : s := ⟨i,hi⟩
  have ne : i' ≠ j' := fun h => (mem_erase.mp hj).1 (congrArg Subtype.val h.symm)
  apply Prod.ext
  · exact Prod.ext ((update_of_ne ne _ _).trans (update_self _ _ _)) (update_self _ _ _)
  funext k
  let v := ((rr hi ((rr hj k).val)).val)
  have d : v ≠ j' := fun h => (mem_erase.mp k.prop).1 (congrArg Subtype.val h)
  exact (update_of_ne d _ _).trans (update_of_ne (rr hi ((rr hj k).val)).prop _ _)

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem front_layout (hi : i ∈ s) (hj : j ∈ s.erase i)
    (x : s → D) (z : Vacant s → D) (a b : D) :
    update (update ((splitSet s D).symm (x,z)) i a) j b =
      (splitSet s D).symm ((twoFront D hi hj).symm ((a,b),(twoFront D hi hj x).2),z) := by
  let w := (splitSet s D).symm (x,z)
  have e : splitSet s D w = (x,z) := (splitSet _ _).apply_symm_apply _
  have g (k : s) : w k.val = x k := congrArg (fun p => p.1 k) e
  rw [← front_update]
  apply (splitSet s D).eq_symm_apply.mpr
  apply Prod.ext
  · funext k
    change update (update w i a) j b k.val = update (update x ⟨i,hi⟩ a) ⟨j,(mem_erase.mp hj).2⟩ b k
    by_cases h : j=k.val
    · rw [← h,update_self,show (⟨j,(mem_erase.mp hj).2⟩ : s) = k from Subtype.ext h,update_self]
    rw [update_of_ne (Ne.symm h),update_of_ne
      (show k ≠ (⟨j,(mem_erase.mp hj).2⟩ : s) from fun e => h (congrArg Subtype.val e.symm))]
    by_cases l : i=k.val
    · rw [← l,update_self,show (⟨i,hi⟩ : s) = k from Subtype.ext l,update_self]
    rw [update_of_ne (Ne.symm l),update_of_ne
      (show k ≠ (⟨i,hi⟩ : s) from fun e => l (congrArg Subtype.val e.symm)),g]
  funext k
  change update (update w i a) j b k.val = z k
  rw [update_of_ne (show k.val ≠ j from fun h => k.prop (h.symm ▸ (mem_erase.mp hj).2)),
    update_of_ne (show k.val ≠ i from fun h => k.prop (h.symm ▸ hi))]
  exact congrArg (fun p => p.2 k) e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A common Bessel bound is paid twice for the sum of the reduced purities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

omit [Fintype B] in
theorem carry (L : (B → ℝ) →ₗ[ℝ] C → ℝ) (T : A → B → ℝ) (U : A → D → ℝ) :
    area (pair (flip (L ∘ T)) (flip U)) =
      ∑ j, energy (L (pair (flip U) (flip T) j)) := by
  rw [← area_flip]
  unfold area
  refine sum_congr rfl fun j _ => congrArg energy ?_
  have v : pair (flip U) (flip T) j = ∑ a, U a j • T a := by
    ext b
    simp [pair,flip]
  ext c
  rw [v,map_sum]
  simp [pair,flip,mul_comm]

theorem pair_bound (L : (B → ℝ) →ₗ[ℝ] C → ℝ)
    (k : ∀ x, energy (L x) ≤ r * energy x) (T : A → B → ℝ) (U : A → D → ℝ) :
    area (pair (flip (L ∘ T)) (flip U)) ≤ r * area (pair (flip U) (flip T)) := by
  rw [carry,area,mul_sum]
  exact sum_le_sum fun _ _ => k _

theorem frame_bound {Y : Z → Type} [∀ i, Fintype (Y i)]
    (L : ∀ i, (B → ℝ) →ₗ[ℝ] Y i → ℝ)
    (rp : 0 ≤ r) (k : ∀ x, ∑ i, energy (L i x) ≤ r * energy x)
    (T : A → B → ℝ) : ∑ i, mass (L i ∘ T) ≤ r^2 * mass T := by
  have u (i : Z) (x : B → ℝ) : energy (L i x) ≤ r * energy x :=
    (single_le_sum (f := fun j => energy (L j x)) (fun _ _ => ep _) (mem_univ i)).trans (k x)
  have p (i : Z) (_ : i ∈ univ) :
      mass (L i ∘ T) ≤ r * area (pair (flip (L i ∘ T)) (flip T)) := by
    rw [← mass_flip]
    exact pair_bound _ (u i) T _
  refine (sum_le_sum p).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ rp
  simp only [carry]
  rw [sum_comm,← mass_flip,mass,area,mul_sum]
  exact sum_le_sum fun _ _ => k _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A contraction across a row and a column pays only one squared operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

def thread (A : Type) (M : D → D → ℝ) :
    (D × A → ℝ) →ₗ[ℝ] D × A → ℝ where
  toFun v x := ∑ j, M x.1 j * v (j,x.2)
  map_add' := by intro v w; ext; simp [mul_add,sum_add_distrib]
  map_smul' := by intro s v; ext; simp [mul_sum,mul_left_comm]

theorem thread_energy (M : D → D → ℝ) (cost : ∀ x : D → ℝ,
    energy (fun i => ∑ j, M i j * x j) ≤ r*energy x) (x : D × A → ℝ) :
    energy (thread A M x) ≤ r*energy x := by
  rw [energy,energy,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s := (univ : Finset D)) (t := (univ : Finset A)) (f := fun i a => x (i,a)^2),
    mul_sum]
  exact sum_le_sum fun a _ => cost (fun j => x (j,a))

theorem mass_change (L : (B → ℝ) →ₗ[ℝ] C → ℝ)
    (rp : 0 ≤ r) (k : ∀ x, energy (L x) ≤ r * energy x) (T : A → B → ℝ) :
    mass (L ∘ T) ≤ r^2 * mass T := by
  simpa using frame_bound (Y := fun _ : Unit => C) (fun _ => L) rp
    (fun x => by simpa using k x) T

theorem cross_cost (M : D → D → ℝ) (p : 0 < r)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x)
    (T : B → D × A → ℝ) (U : C → D × A → ℝ) :
    2 * area (pair (thread A M ∘ T) U) ≤ r*(mass T + mass U) := by
  apply le_of_mul_le_mul_left _ p
  have a := gram_amgm (thread A M ∘ T) U r
  have b := mass_change (thread A M) p.le (thread_energy M cost) T
  linarith only [a,b]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Trace a pair of specified slots, keeping the original domain with its natural normalization. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

def traceAt (M : D → D → ℝ) (i j : I) (T : (I → D) → ℝ) (x : I → D) :=
  ∑ a, ∑ b, M a b*T (update (update x i a) j b)

def compress (M : D → D → ℝ) (i j : I) : ((I → D) → ℝ) →ₗ[ℝ] (I → D) → ℝ where
  toFun T x := traceAt M i j T x / Fintype.card D
  map_add' := by intro x y; ext; simp [traceAt,mul_add,sum_add_distrib,add_div]
  map_smul' := by intro s x; ext; simp [traceAt,← mul_div_assoc,mul_sum,mul_left_comm]

def term (M : D → D → ℝ) (i j : I) (X : (I → D) → ℝ) (x : I → D) :=
  M (x i) (x j)*X x

def Ignores (i : I) (X : (I → D) → ℝ) := ∀ x a, X (update x i a) = X x

omit [Fintype I] in
theorem ignores_trace (M : D → D → ℝ) (h : i ≠ j) (T : (I → D) → ℝ) :
    Ignores i (traceAt M i j T) ∧ Ignores j (traceAt M i j T) := by
  constructor
  · intro x a; simp only [traceAt,update_idem]
  intro x a
  simp only [traceAt,update_comm h.symm (f := x),update_idem]

theorem trace_dual (h : i ≠ j) (a : Ignores i X) (b : Ignores j X)
    (T : (I → D) → ℝ) (M : D → D → ℝ) :
    (Fintype.card D:ℝ)^2 * ∑ x, T x*term M i j X x =
      ∑ x, traceAt M i j T x * X x := by
  rw [← update_twice i j]
  simp only [term,traceAt,mul_sum,update_of_ne h,update_self,b _ _,a _ _,mul_assoc,
    mul_comm]

theorem term_self (h : i ≠ j) (a : Ignores i X) (b : Ignores j X)
    (M : D → D → ℝ) :
    (Fintype.card D:ℝ)^2 * energy (term M i j X) = area M * energy X := by
  rw [energy,← update_twice i j,energy,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [area,energy,term,mul_pow,update_of_ne h,update_self,b _ _,a _ _,sum_mul]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Two insertions with only the first index in common have small cross term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

omit [Fintype I] [Fintype D] in
theorem Ignores.skip (a : Ignores i X) (h : i ≠ j) (x : I → D) (u v : D) :
    X (update (update x i u) j v) = X (update x j v) := by
  rw [update_comm h,a _ _]

theorem three_updates (i j k : I) (T : (I → D) → ℝ) :
    (Fintype.card D:ℝ)^3 * ∑ x, T x =
      ∑ x, ∑ a, ∑ b, ∑ c, T (update (update (update x i a) j b) k c) := by
  rw [update_twice i j (fun x => ∑ c, T (update x k c)),updating_sum,pow_succ,mul_assoc]

theorem two_rows (M : D → D → ℝ) (cost : ∀ x : D → ℝ,
    energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) (x y : D → ℝ) :
    2*(∑ i, (∑ j, M i j*x j)*(∑ j, M i j*y j)) ≤ r*(energy x+energy y) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (cost x) (cost y))
  rw [energy,energy,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by
    linarith only [sq_nonneg ((∑ j, M i j*x j)-(∑ j, M i j*y j))]

omit [Fintype I] in
theorem term_local (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : Ignores i X) (b : Ignores j X) (c : Ignores i Y) (d : Ignores k Y)
    (M : D → D → ℝ) (x : I → D) :
    (∑ u, ∑ v, ∑ w,
      term M i j X (update (update (update x i u) j v) k w) *
      term M i k Y (update (update (update x i u) j v) k w)) =
      ∑ u, (∑ v, M u v*Y (update x j v))*(∑ w, M u w*X (update x k w)) := by
  simp only [term,update_of_ne ij,update_of_ne ik,update_of_ne jk,update_self,
    b.skip jk,a.skip ik,d _ _,c.skip ij,sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  ring

theorem term_cross [Nonempty D] (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : Ignores i X) (b : Ignores j X) (c : Ignores i Y) (d : Ignores k Y)
    (M : D → D → ℝ) (cost : ∀ x : D → ℝ,
      energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) :
    2*((Fintype.card D:ℝ)^2 * ∑ x, term M i j X x * term M i k Y x) ≤
      r*(energy X + energy Y) := by
  have s := sum_le_sum (s := univ) (fun x _ => two_rows M cost
    (fun v => Y (update x j v)) (fun w => X (update x k w)))
  simp only [← mul_sum,← term_local ij ik jk a b c d,← three_updates i j k (fun x => term M i j X x * term M i k Y x),sum_add_distrib,
    energy,updating_sum j (fun x => (Y x)^2),updating_sum k (fun x => (X x)^2)] at s
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card D by positivity)
  unfold energy
  linarith only [s]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Add the diagonal and off-diagonal terms for a family of pair insertions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

omit [Fintype I] in
theorem off_diagonal (s : Finset I) (f : I → ℝ) (v : I → I → ℝ)
    (pr : 0 ≤ r) (fp : ∀ j, 0 ≤ f j)
    (diag : ∀ j ∈ s, v j j ≤ u*f j)
    (diff : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 2*v j k ≤ r*(f j+f k)) :
    ∑ j ∈ s, ∑ k ∈ s, v j k ≤ (u+s.card*r)*∑ j ∈ s, f j := by
  have b (j) (hj : j ∈ s) (k) (hk : k ∈ s) :
      2*v j k ≤ (if k = j then 2*u*f j else 0) + r*(f j+f k) := by
    split
    next h =>
      subst k
      apply le_add_of_le_of_nonneg _ (mul_nonneg pr (add_nonneg (fp _) (fp _)))
      linarith only [diag j hj]
    next h =>
      rw [zero_add]
      exact diff j hj k hk (Ne.symm h)
  have z (j) (hj : j ∈ s) :
      2*(∑ k ∈ s,v j k) ≤ 2*u*f j + r*(s.card*f j+∑ k ∈ s, f k) := by
    simpa only [← mul_sum,sum_add_distrib,sum_ite_eq',ite_eq_left hj,sum_const,nsmul_eq_mul]
      using sum_le_sum (b j hj)
  have m := sum_le_sum z
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at m
  linarith only [m]

theorem term_sum [Nonempty D] {s : Finset I} (out : i ∉ s)
    (M : D → D → ℝ) (rp : 0 ≤ r) (price : area M ≤ u)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x)
    (V : I → (I → D) → ℝ) (ig : ∀ j ∈ s, Ignores i (V j) ∧ Ignores j (V j)) :
    (Fintype.card D:ℝ)^2 * energy (fun x => ∑ j ∈ s, term M i j (V j) x) ≤
      (u+s.card*r)*∑ j ∈ s, energy (V j) := by
  have ne (j) (hj : j ∈ s) : i ≠ j := fun h => out (h.symm ▸ hj)
  let v := fun j k => (Fintype.card D:ℝ)^2 *
    ∑ x, term M i j (V j) x * term M i k (V k) x
  have b (j) (hj : j ∈ s) : v j j ≤ u*energy (V j) := by
    have a := term_self (ne j hj) (ig j hj).1 (ig j hj).2 M
    simp only [v,← sq]
    exact a.trans_le (mul_le_mul_of_nonneg_right price (ep _))
  refine le_trans ?_ (off_diagonal s _ v rp (fun _ => ep _) b
    (fun j hj k hk z => term_cross (ne j hj) (ne k hk) z
      (ig j hj).1 (ig j hj).2 (ig k hk).1 (ig k hk).2 M cost))
  simp only [v,← mul_sum]
  simp only [energy,sq,sum_mul_sum]
  rw [sum_comm]
  exact le_of_eq (congrArg (fun x : ℝ => ((Fintype.card D:ℝ)*Fintype.card D)*x)
    (sum_congr rfl (fun _ _ => sum_comm)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A Bessel bound for contractions sharing a single specified index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

theorem compress_energy (M : D → D → ℝ) (i j : I) (T : (I → D) → ℝ) :
    energy (compress M i j T) = energy (traceAt M i j T) / (Fintype.card D:ℝ)^2 := by
  simp only [energy,compress,LinearMap.coe_mk,AddHom.coe_mk,div_pow,sum_div]

theorem compress_bessel [Nonempty D] {s : Finset I} (out : i ∉ s)
    (M : D → D → ℝ) (rp : 0 ≤ r) (price : area M ≤ u)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x)
    (T : (I → D) → ℝ) :
    ∑ j ∈ s, energy (compress M i j T) ≤ (u+s.card*r)*energy T := by
  let X := fun j => traceAt M i j T
  let Y := fun x => ∑ j ∈ s, term M i j (X j) x
  let C := ∑ j ∈ s, energy (X j)
  have diff (j) (hj : j ∈ s) : i ≠ j := fun h => out (h.symm ▸ hj)
  have z (j) (hj : j ∈ s) := ignores_trace M (diff j hj) T
  have p := term_sum out M rp price cost X z
  have d : (Fintype.card D:ℝ)^2 * (∑ x, T x*Y x) = C := by
    unfold Y C
    simp_rw [mul_sum (s := s)]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [trace_dual (diff j hj) (z j hj).1 (z j hj).2]
    simp only [energy,X,sq]
  have e := sum_mul_sq_le_sq_mul_sq univ T Y
  change _ ≤ energy T * energy Y at e
  let a := (Fintype.card D:ℝ)^2
  have m : C^2 ≤ a*energy T*((u+s.card*r)*C) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p (mul_nonneg (by unfold a; positivity) (ep _)))
    change C^2 ≤ a*energy T*(a*energy Y)
    calc
      _ = (a * (∑ x, T x*Y x))^2 := congrArg (·^2) d.symm
      _ ≤ _ := by rw [mul_pow]; exact (mul_le_mul_of_nonneg_left e (sq_nonneg a)).trans_eq (by ring)
  simp only [compress_energy,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  change C ≤ _*a
  have ap' : 0 ≤ a := sq_nonneg _
  rcases (sum_nonneg (s := s) fun j _ => ep (X j)).eq_or_lt with q|q
  · change 0 = C at q
    rw [← q]
    exact mul_nonneg (mul_nonneg (add_nonneg ((ap M).trans price)
      (mul_nonneg (by positivity) rp)) (ep _)) ap'
  apply le_of_mul_le_mul_right _ q
  linarith only [m]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Moving two selected indices to the columns after contraction against a projected pair. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

def clipped (q : Finset D) (M : D → D → ℝ) (a b : D) :=
  gate q a * gate q b * M a b

def shorten (hi : i ∈ s) (hj : j ∈ s.erase i) (M : D → D → ℝ)
    (T : (s → D) → A → ℝ) (x : ↥((s.erase i).erase j) → D) (z : A) :=
  ∑ a, ∑ b, M a b*T ((twoFront D hi hj).symm ((a,b),x)) z

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem two_layout (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (I → D) → ℝ) (x : ↥((s.erase i).erase j) → D)
    (a b : D) (z : Vacant s → D) :
    layout s T ((twoFront D hi hj).symm ((a,b),x)) z =
      layout ((s.erase i).erase j) T x ((twoBack D hi hj).symm ((b,a),z)) := by
  change layout s T ((peel D hi).symm (a,(peel D hj).symm (b,x))) z = _
  rw [move_layout hi,(peel D hi).apply_symm_apply]
  change layout (s.erase i) T ((peel D hj).symm (b,x)) ((back D hi).symm (a,z)) = _
  rw [move_layout hj,(peel D hj).apply_symm_apply]
  rfl

omit [Fintype I] [Fintype D] in
theorem mask_two (hi : i ∈ s) (hj : j ∈ s.erase i)
    (q : Finset D) (x : ↥((s.erase i).erase j) → D)
    (a b : D) :
    mask q ((twoFront D hi hj).symm ((a,b),x)) =
      gate q a * (gate q b * mask q x) := by
  change mask q ((peel D hi).symm (a,(peel D hj).symm (b,x))) = _
  rw [mask_peel hi,(peel D hi).apply_symm_apply]
  change gate q a * mask q ((peel D hj).symm (b,x)) = _
  rw [mask_peel hj,(peel D hj).apply_symm_apply]

omit [Fintype I] in
theorem cut_shorten (hi : i ∈ s) (hj : j ∈ s.erase i)
    (q : Finset D) (T : (I → D) → ℝ) (M : D → D → ℝ)
    (x : ↥((s.erase i).erase j) → D) (a b : D) (z : Vacant s → D) :
    table q ((s.erase i).erase j) (compress (clipped q M) i j T) x
      ((twoBack D hi hj).symm ((b,a),z)) =
      shorten hi hj M (table q s T) x z / Fintype.card D := by
  rw [table,← two_layout hi hj]
  simp only [layout,compress,LinearMap.coe_mk,AddHom.coe_mk,traceAt,
    front_layout hi hj,(twoFront D hi hj).apply_symm_apply,
    clipped,shorten,table,mask_two hi hj,← mul_div_assoc,mul_sum]
  refine congrArg (fun t : ℝ => t / Fintype.card D) (sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => ?_)
  ring

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The complementary restrictions of a scalar pair cancel against a harmonic array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}

def colours (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (v : UnitIndex J K) (x y : D) := ⟪mat (unitTensor J K v) (b y),b x⟫

theorem block_entry (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) {x y : D} (a : x ∈ q) (c : y ∉ q) :
    colours b J K v x y = 0 :=
  (mem_orthogonal _ _).mp (h.left x a) _ (scalar_preserves s (h.right y c) (unit_line _ _ _ _))

theorem block_flip (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) {x y : D} (a : x ∉ q) (c : y ∈ q) :
    colours b J K v x y = 0 :=
  (mem_orthogonal' _ _).mp (full_line s (h.left y c) (unit_line _ _ _ _)) _ (h.right x a)

theorem on_block (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (x y : D) :
    gate q x * gate q y * colours b J K v x y = gate q x * colours b J K v x y := by
  by_cases z : x ∈ q
  · by_cases w : y ∈ q
    · simp [gate,z,w]
    simp [block_entry s h v z w]
  simp [gate,z]

theorem both_blocks (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (x y : D) :
    clipped q (colours b J K v) x y + clipped qᶜ (colours b J K v) x y =
      colours b J K v x y := by
  by_cases z : x ∈ q <;> by_cases w : y ∈ q
  · simp [clipped,gate,z,w]
  · simp [clipped,block_entry s h v z w]
  · simp [clipped,block_flip s h v z w]
  simp [clipped,gate,z,w]

omit [Fintype I] in
theorem cancel_blocks (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (i j : I) (T : (I → D) → ℝ)
    (harm : ∀ x, traceAt (colours b J K v) i j T x = 0) :
    compress (clipped q (colours b J K v)) i j T =
      -compress (clipped qᶜ (colours b J K v)) i j T := by
  funext x
  apply eq_neg_of_add_eq_zero_left
  simp only [compress,LinearMap.coe_mk,AddHom.coe_mk,← add_div,traceAt,
    ← sum_add_distrib,← add_mul,both_blocks s h]
  exact div_eq_zero_iff.mpr (.inl (harm x))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The free coordinates in a pair insertion give a function ignoring its two marked slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}

open Function

variable {j : {a // a ≠ i}}

def deep (j : {a // a ≠ i}) (X : Tail j D) (x : I → D) :=
  tailEntry j X ((splitAt i D x).2)

omit [DecidableEq D] in
theorem deep_ignores (j : {a // a ≠ i}) (X : Tail j D) :
    Ignores i (deep j X) ∧ Ignores j.val (deep j X) := by
  have e (x : I → D) : deep j X x = ⟪X,tails j D (fun k => x k.val.val)⟫ := rfl
  constructor
  · intro x a
    rw [e,e]
    have p : (fun k : {m : {h // h ≠ i} // m ≠ j} => update x i a k.val.val) =
        fun k => x k.val.val := by funext k; exact update_of_ne k.val.prop _ _
    rw [p]
  intro x a
  rw [e,e]
  have p : (fun k : {m : {h // h ≠ i} // m ≠ j} => update x j.val a k.val.val) =
      fun k => x k.val.val := by
    funext k
    exact update_of_ne (fun h => k.prop (Subtype.ext h)) _ _
  rw [p]

omit [DecidableEq D] in
theorem deep_energy (j : {a // a ≠ i}) (X : Tail j D) :
    energy (deep j X) = (Fintype.card D:ℝ)^2*‖X‖^2 := by
  rw [energy,← (splitAt i D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [deep,Equiv.apply_symm_apply,sum_const,card_univ,nsmul_eq_mul]
  rw [← (splitAt j D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [tailEntry,Equiv.apply_symm_apply,(tails j D).sum_sq_inner_left,sum_const,
    card_univ,nsmul_eq_mul,sq (Fintype.card D:ℝ),mul_assoc]

omit [DecidableEq D] in
theorem insert_coordinates (b : OrthonormalBasis D ℝ E) (v : UnitIndex J K)
    (j : {a // a ≠ i}) (X : Tail j D) (x : I → D) :
    entries b i (insertPair b (tails i D) j (unitTensor J K v) X) x =
      term (colours b J K v) i j.val (deep j X) x := by
  rw [entries,insert_entry,real_inner_smul_left,mul_comm]
  rfl

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
