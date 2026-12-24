/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndGramMean
public import PowerGap.TightEndThreeSlots

/-! Bound products over disjoint slot sets by paying the dimension once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

omit [FiniteDimensional ℝ E] in
theorem bounded_test (A : E →L[ℝ] E) (x : E) (h : ‖x‖ ≤ 1) :
    ⟪x,A x⟫ ≤ ‖A‖ := by
  exact (real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans
    ((A.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) h)))

theorem flipped_cap (v : (I → D) → E) (s : Finset I) :
    ‖flippedBlock v s‖ ≤ ‖mat (raw v)‖ := flipped_norm (split_cooperates s) v

theorem pair_cap (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (a : Disjoint s t) (x : Rows (I → D) E) (n : ‖x‖ = 1) :
    ⟪block v s x,block v t x⟫ ≤ (finrank ℝ E : ℝ)*‖mat (raw v)‖^2 := by
  have u := block_symm (split_cooperates s) (EuclideanSpace.basisFun _ ℝ) v x (block v t x)
  refine (le_of_eq u).trans ((bounded_test (block v s * block v t) x n.le).trans
    (((reverse_pair v a).bound b).trans ?_))
  rw [finrank_eq_card_basis b.toBasis,sq]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le (flippedBlock v t) (flippedBlock v s)).trans
    (mul_le_mul (flipped_cap v t) (flipped_cap v s)
      (norm_nonneg (flippedBlock v s)) (norm_nonneg (mat (raw v))))) (by positivity)

theorem triple_cap (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (a : Disjoint s t) (d : Disjoint s r) (c : Disjoint t r)
    (x : Rows (I → D) E) (n : ‖x‖ = 1) :
    ⟪block v s x,block v t (block v r x)⟫ ≤ (finrank ℝ E : ℝ)*‖mat (raw v)‖^3 := by
  have u := block_symm (split_cooperates s) (EuclideanSpace.basisFun _ ℝ) v x (block v t (block v r x))
  refine (le_of_eq u).trans ((bounded_test (block v s * (block v t * block v r)) x n.le).trans
    (((reverse_triple v a d c).bound b).trans ?_))
  rw [finrank_eq_card_basis b.toBasis,pow_succ',sq]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le (flippedBlock v r) (flippedBlock v t * flippedBlock v s)).trans
    (mul_le_mul (flipped_cap v r) ?_
      (norm_nonneg (flippedBlock v t * flippedBlock v s)) (norm_nonneg (mat (raw v))))) (by positivity)
  exact (norm_mul_le (flippedBlock v t) (flippedBlock v s)).trans
    (mul_le_mul (flipped_cap v t) (flipped_cap v s)
      (norm_nonneg (flippedBlock v s)) (norm_nonneg (mat (raw v))))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The number of two-element cuts meeting a fixed two-element cut is at most twice the order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev SlotPair (I : Type) [Fintype I] [DecidableEq I] := ↥((univ : Finset I).powersetCard 2)

def meets (a : SlotPair I) : Finset (SlotPair I) :=
  univ.filter fun b => ¬Disjoint a.val b.val

theorem meets_sym (a b : SlotPair I) : b ∈ meets a ↔ a ∈ meets b := by
  simp only [meets,mem_filter,mem_univ,true_and,disjoint_comm]

theorem far_disjoint {a b : SlotPair I} (h : b ∉ meets a) : Disjoint a.val b.val := by
  simpa [meets] using h

theorem slot_pair_count : Fintype.card (SlotPair I) ≤ Fintype.card I ^ 2 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]
  exact Nat.choose_le_pow _ _

omit [Fintype I] in
theorem pair_at {i : I} {s : Finset I} (h : s.card = 2) (u : i ∈ s) :
    ∃ j : I, {i,j} = s := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
  simp only [mem_insert,mem_singleton] at u
  rcases u with rfl | rfl
  · exact ⟨y,rfl⟩
  · exact ⟨x,pair_comm _ _⟩

theorem meets_count (a : SlotPair I) : (meets a).card ≤ 2*Fintype.card I := by
  let T := fun i : I => univ.image (fun j : I => ({i,j} : Finset I))
  have inc : (meets a).image Subtype.val ⊆ a.val.biUnion T := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp (mem_filter.mp hb).2
    obtain ⟨j,e⟩ := pair_at (mem_powersetCard.mp b.property).2 ib
    exact mem_biUnion.mpr ⟨i,ia,mem_image.mpr ⟨j,mem_univ _,e⟩⟩
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun i (_ : i ∈ a.val) => (card_image_le (f := fun j : I =>
    ({i,j} : Finset I)) (s := univ)).trans (card_univ.le))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp a.property).2]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Three occurrences of a marginal. Separate coincident indices before applying a uniform estimate to the distinct triples. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

theorem cubic_split [DecidableEq I] (f : I → I → I → ℝ) (pd : 0 ≤ δ)
    (same : ∀ i, 0 ≤ f i i i)
    (distinct : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i j k ≤ δ) :
    ∑ i, ∑ j, ∑ k, f i j k ≤
      (∑ i, ∑ k, f i i k) + (∑ i, ∑ j, f i j i) + (∑ i, ∑ j, f i j j) +
      (Fintype.card I:ℝ)^3*δ := by
  have a (i j k : I) : f i j k ≤
      (if j = i then f i i k else 0) + (if k = i then f i j i else 0) +
      (if k = j then f i j j else 0) + δ := by
    by_cases ji : j = i
    · subst j
      by_cases ki : k = i
      · subst k; simp only [ite_true]; linarith only [same i,pd]
      simp only [ite_true,ite_eq_right ki]; linarith only [pd]
    by_cases ki : k = i
    · subst k; simp only [ite_eq_right ji,ite_true,ite_eq_right (Ne.symm ji)]; linarith only [pd]
    by_cases kj : k = j
    · subst k; simp only [ite_eq_right ji,ite_true]; linarith only [pd]
    simp only [ite_eq_right ji,ite_eq_right ki,ite_eq_right kj,zero_add]
    exact
      (distinct i j k (Ne.symm ji) (Ne.symm ki) (Ne.symm kj))
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => a i j k).trans ?_
  simp only [sum_add_distrib,← ite_sum_zero, sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul]
  ring_nf
  exact le_rfl

omit [FiniteDimensional ℝ E] in
theorem sum_third (A : I → E →L[ℝ] E)
    (one : ‖x‖ = 1) (e : (∑ i, A i) x = c • x) :
    ∑ i, ∑ j, ∑ k, ⟪A i x,A j (A k x)⟫ = c^3 := by
  simp only [← inner_sum,← map_sum,← sum_apply,e,map_smul,real_inner_smul_right]
  simp only [← mul_sum,← inner_sum,← sum_inner,← sum_apply,e,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq,one]
  ring

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A bound for the sum of all singleton marginal operators, using the third power only. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem repeated_triples (p : PosFamily A θ)
    (pd : 0 ≤ δ) (cp : 0 ≤ c) (one : ‖x‖ = 1) (e : (∑ i, A i) x = c • x)
    (top : ‖∑ i, A i‖ ≤ c)
    (distinct : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ⟪A i x,A j (A k x)⟫ ≤ δ) :
    c^3 ≤ 3*θ*c^2+(Fintype.card I:ℝ)^3*δ := by
  classical
  have same (i) : 0 ≤ ⟪A i x,A i (A i x)⟫ := by
    rw [real_inner_comm]
    exact (p i).2.1 _
  rw [← sum_third A one e]
  refine (cubic_split _ pd same distinct).trans (add_le_add_left ?_ _)
  have energy := mul_le_mul_of_nonneg_left (p.energy one e) cp
  rw [mul_sum] at energy
  have a : ∑ i, ∑ k, ⟪A i x,A i (A k x)⟫ ≤ c*(θ*c) := by
    simpa only [← inner_sum,← map_sum,← sum_apply,e,map_smul,real_inner_smul_right,
      real_inner_self_eq_norm_sq] using energy
  have b : ∑ i, ∑ j, ⟪A i x,A j (A i x)⟫ ≤ c*(θ*c) := by
    refine le_trans (sum_le_sum fun i _ => ?_) energy
    rw [← inner_sum,← sum_apply]
    refine (real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (((∑ i, A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right top (norm_nonneg _)))
      (norm_nonneg _)).trans_eq ?_
    ring
  have g : ∑ i, ∑ j, ⟪A i x,A j (A j x)⟫ ≤ c*(θ*c) := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun i _ => ?_) energy
    rw [← sum_inner,← sum_apply,e,real_inner_smul_left]
    have d : ⟪x,A i (A i x)⟫ = ⟪A i x,A i x⟫ := ((p i).1 x (A i x)).symm
    rw [d,real_inner_self_eq_norm_sq]
  linarith only [a,b,g]

theorem triple_sum_bound (p : PosFamily A θ)
    (tt : 0 ≤ θ) (pd : 0 ≤ δ) (extra : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^3*δ ≤ c^3)
    (distinct : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x, ‖x‖ = 1 →
      ⟪A i x,A j (A k x)⟫ ≤ δ) :
    ‖∑ i, A i‖ ≤ 3*θ+c := by
  by_contra! h
  obtain ⟨x,one,e⟩ := p.attain h (by positivity)
  have b := repeated_triples p pd (norm_nonneg _) one e le_rfl
    (fun i j k a b d => distinct i j k a b d x one)
  let q := ‖∑ i, A i‖
  have qc : c < q := lt_of_le_of_lt (by linarith only [tt] : c ≤ 3*θ+c) h
  have f := mul_lt_mul_of_pos_right h (pow_pos (extra.trans_lt qc) 2)
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ extra qc.le 2) extra
  change q^3 ≤ _ at b
  change (3*θ+c)*q^2 < q*q^2 at f
  change c*c^2 ≤ c*q^2 at g
  unfold q at b f g
  linarith only [b,f,g,fit]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A separate quadratic estimate for marginal operators whose index sets can meet. Only the maximum number of neighbors is charged. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable [DecidableEq I]

theorem nearby_total (N : I → Finset I) {r : ℕ} (card : ∀ i, (N i).card ≤ r)
    (g : I → ℝ) (gp : ∀ i, 0 ≤ g i) :
    ∑ i, ∑ j, (if j ∈ N i then g i else 0) ≤ (r:ℝ)*∑ i, g i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card i) (gp i)

theorem overlap_sum (N : I → Finset I) {r : ℕ} (card : ∀ i, (N i).card ≤ r)
    (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (g : I → ℝ) (gp : ∀ i, 0 ≤ g i) (f : I → I → ℝ) (pd : 0 ≤ δ)
    (near : ∀ i j, 2*f i j ≤ g i+g j) (far : ∀ i j, j ∉ N i → f i j ≤ δ) :
    ∑ i, ∑ j, f i j ≤ r*(∑ i, g i)+(Fintype.card I:ℝ)^2*δ := by
  have a (i j : I) : 2*f i j ≤
      (if j ∈ N i then g i else 0)+(if i ∈ N j then g j else 0)+2*δ := by
    by_cases h : j ∈ N i
    · simp only [ite_eq_left h,ite_eq_left ((sym i j).mp h)]
      linarith only [near i j,pd]
    simp only [ite_eq_right h,ite_eq_right (mt (sym i j).mpr h)]
    linarith only [far i j h]
  have z := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => a i j
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at z
  have b := nearby_total N card g gp
  have d : ∑ i, ∑ j, (if i ∈ N j then g j else 0) ≤ (r:ℝ)*∑ j, g j := by
    rw [sum_comm]; exact b
  linarith only [z,b,d]

theorem overlap_sum_bound (p : PosFamily A 1) (N : I → Finset I) {r : ℕ}
    (card : ∀ i, (N i).card ≤ r) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (pd : 0 ≤ δ) (extra : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^2*δ ≤ c^2)
    (far : ∀ i j, j ∉ N i → ∀ x, ‖x‖ = 1 → ⟪A i x,A j x⟫ ≤ δ) :
    ‖∑ i, A i‖ ≤ (r:ℝ)+c := by
  by_contra! h
  obtain ⟨x,one,e⟩ := p.attain h (by positivity)
  have z := overlap_sum N card sym (fun i => ‖A i x‖^2) (fun _ => sq_nonneg _)
    (fun i j => ⟪A i x,A j x⟫) pd
    (fun i j => by
      have a := norm_sub_sq_real (A i x) (A j x)
      linarith only [a,sq_nonneg ‖A i x-A j x‖]) (fun i j y => far i j y x one)
  have eq : ∑ i, ∑ j, ⟪A i x,A j x⟫ = ‖∑ i, A i‖^2 := by
    simp only [← inner_sum,← sum_inner,← sum_apply]
    rw [e,real_inner_self_eq_norm_sq,norm_smul,one,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  rw [eq] at z
  have m := mul_le_mul_of_nonneg_left (p.energy one e) (Nat.cast_nonneg (α := ℝ) r)
  have qc := lt_of_le_of_lt (by simp : c ≤ (r:ℝ)+c) h
  have f := mul_lt_mul_of_pos_right h (extra.trans_lt qc)
  have g := mul_le_mul_of_nonneg_left qc.le extra
  linarith only [z,m,fit,f,g]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Bound the total purity at each of the first two orders using the common distinguished slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

omit [FiniteDimensional ℝ E] in
theorem tested_sum (A : X → E →L[ℝ] E) (x : E) (n : ‖x‖ ≤ 1) :
    ∑ i, ⟪A i x,x⟫ ≤ ‖∑ i, A i‖ := by
  rw [← sum_inner,← sum_apply,real_inner_comm]
  exact bounded_test _ x n

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem rows_small (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    ‖(WithLp.toLp 2 v : Rows (I → D) E)‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [PiLp.norm_sq_eq_of_L2,one_pow]
  exact norm

theorem purity_one_total (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tt : 0 ≤ θ) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^3*((finrank ℝ E:ℝ)*‖mat (raw v)‖^3) ≤ δ^3) :
    ∑ i, purity (splitAt i D) v ≤ 3*θ+δ := by
  simp_rw [block_purity (single_cooperates _)]
  refine (tested_sum (fun i => block v {i}) _ (rows_small norm)).trans
    (triple_sum_bound (one_family b cap) tt (by positivity) extra fit ?_)
  exact fun _ _ _ a d c => triple_cap b v (disjoint_singleton.mpr a)
    (disjoint_singleton.mpr d) (disjoint_singleton.mpr c)

theorem purity_two_total (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^4*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤ δ^2) :
    ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤
      2*(Fintype.card I:ℝ)+δ := by
  let S := (univ : Finset I).powersetCard 2
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (SlotPair I):ℝ) ≤ (Fintype.card I:ℝ)^2 := by
    exact_mod_cast (slot_pair_count (I := I))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  rw [← pow_mul] at h
  have q := overlap_sum_bound (block_family (fun s : SlotPair I => s.val) norm)
    meets meets_count meets_sym (by positivity) extra (h.trans fit)
    (fun _ _ a => pair_cap b v (far_disjoint a))
  push_cast at q
  exact (tested_sum (fun s : SlotPair I => block v s.val) _ (rows_small norm)).trans q

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Weighted variance using the total one-slot and two-slot purities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem second_piece (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (v : (I → D) → E) (s : Finset I) :
    quad (piece M s) (pairs v) ≤ (2 / (Fintype.card M:ℝ))^s.card * purity (splitSet s D) v := by
  rw [piece_cut,contract_quad,← Fintype.card_coe]
  exact (kprod_bound M).control _

theorem ordered_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {a b : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (first : ∑ i, purity (splitAt i D) v ≤ a)
    (second : ∑ s ∈ (univ : Finset I).powersetCard 2, purity (splitSet s D) v ≤ b)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => ‖sampled u v - raw v‖^2) ≤
      (2 / Fintype.card M)*a + (2 / (Fintype.card M:ℝ))^2*b +
        2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^3 := by
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let β := 2 / (Fintype.card M:ℝ)
  have p : 0 ≤ β := by unfold β; positivity
  refine (order_sum _ p fit ?_).trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · intro s _
    refine (second_piece M v s).trans (mul_le_of_le_one_right (pow_nonneg p _) ?_)
    exact (purity_le _ v).trans ((pow_le_pow_left₀
      (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left first p)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [piece_one,contract_quad]
    exact (oneK_bound M).control _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left second (sq_nonneg β))
    rw [mul_sum]
    refine sum_le_sum fun s h => ?_
    have q := second_piece M v s
    rw [(mem_powersetCard.mp h).2] at q
    exact q

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Apply the two total-purity estimates when the distinguished marginal is nearly flat. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

theorem cubic_room {j d n δ : ℝ} (p : 0 ≤ j) (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 1000*j^3 ≤ d^2*δ^3) :
    j^3*(d*n^3) ≤ δ^3 := by
  apply le_of_mul_le_mul_left _ (pow_pos q 2)
  calc
    d^2*(j^3*(d*n^3)) = (d*n)^3*j^3 := by ring
    _ ≤ 10^3*j^3 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 3) (by positivity)
    _ ≤ _ := by norm_num; exact fit

theorem square_room {j d n : ℝ} (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 100*j^2 ≤ d) :
    j^4*(d*n^2) ≤ j^2 := by
  apply le_of_mul_le_mul_left _ q
  calc
    d*(j^4*(d*n^2)) = (d*n)^2*j^4 := by ring
    _ ≤ 10^2*j^4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 2) (by positivity)
    _ ≤ _ := by
      have a := mul_le_mul_of_nonneg_right fit (sq_nonneg j)
      linarith only [a]

theorem tight_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (tp : 0 ≤ θ)
    (fit₁ : 1000*(Fintype.card I:ℝ)^3 ≤ (finrank ℝ E:ℝ)^2*θ^3)
    (fit₂ : 100*(Fintype.card I:ℝ)^2 ≤ (finrank ℝ E:ℝ))
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(7*θ) +
      (2 / (Fintype.card M:ℝ))^2*(2*(Fintype.card I:ℝ)+(Fintype.card I:ℝ)) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^3) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have s := purity_one_total b norm cap (by positivity) tp
    (cubic_room (by positivity) dp (norm_nonneg _) flat fit₁)
  have t := purity_two_total b norm (Nat.cast_nonneg (Fintype.card I)) (square_room dp (norm_nonneg _) flat fit₂)
  have q := ordered_variance M norm (s.trans_eq (by ring : 3*(2*θ)+θ = 7*θ)) t size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Use the same dimension in the purity estimate and in the squared error after rescaling. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n d θ : ℝ}

def samplingScale (n d : ℝ) := n/d

theorem samplingScale_one (p : 0 < d) (dim : d ≤ n) : 1 ≤ samplingScale n d :=
  (one_le_div p).mpr dim

theorem samplingScale_identity (p : 0 < d) (n : ℝ) : d^2 * samplingScale n d = d*n := by
  rw [samplingScale,sq,mul_assoc,mul_div_cancel₀ _ p.ne']

theorem cubic_scale (p : 0 < d) (dim : d ≤ n) (tt : 0 ≤ θ) :
    n^2*θ^3 ≤ d^2*(θ*samplingScale n d)^3 := by
  have a := samplingScale_one p dim
  have b := pow_le_pow_right₀ a (by decide : 2 ≤ 3)
  have e : d^2*(samplingScale n d)^2 = n^2 := by
    rw [samplingScale,← mul_pow,mul_div_cancel₀ _ p.ne']
  rw [← e,mul_pow θ,mul_right_comm (d^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

theorem sample_inflate {c a b y w : ℝ} (scale : 1 ≤ c) (bp : 0 ≤ b)
    (yp : 0 ≤ y) (price : 2*(a*(7*θ)+b+y) ≤ w) :
    2*(a*(7*(θ*c))+b+y) ≤ w*c := by
  have g := mul_le_mul_of_nonneg_right price (zero_le_one.trans scale)
  linarith only [g,le_mul_of_one_le_right bp scale,le_mul_of_one_le_right yp scale]

theorem scale_cancel {x y : ℝ} (p : 0 < d)
    (bound : x ≤ y*samplingScale n d) : d^2*x ≤ d*n*y := by
  refine (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc,mul_right_comm,samplingScale_identity p]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Select blocks of slots of one color. Their indicators have nonnegative covariance and are independent on disjoint blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {J : Type} [Fintype J] [DecidableEq J]
  {s t : Finset J} {h : ℕ}

def painted (s : Finset J) (a : Fin 5) (f : J → Fin 5) : ℝ :=
  if ∀ i ∈ s, f i = a then 1 else 0

def paintMean (k : ℕ) : ℝ := (1/5:ℝ)^k

theorem paint_union (a : Fin 5) (f : J → Fin 5) :
    painted s a f * painted t a f = painted (s ∪ t) a f := by
  have eq : (∀ i ∈ s ∪ t, f i = a) ↔ (∀ i ∈ s, f i = a) ∧ (∀ i ∈ t, f i = a) := by
    simp only [mem_union]; grind
  simp only [painted,eq]
  split <;> split <;> simp_all

theorem paint_as_prod (a : Fin 5) (f : J → Fin 5) :
    painted s a f = ∏ i, if i ∈ s then (if f i = a then (1:ℝ) else 0) else 1 := by
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  by_cases z : ∀ i ∈ s, f i = a
  · rw [painted,ite_eq_left z]
    exact (prod_eq_one (fun i hi => ite_eq_left (z i hi))).symm
  rw [painted,ite_eq_right z]
  push Not at z
  obtain ⟨i,h,e⟩ := z
  exact (prod_eq_zero h (ite_eq_right e)).symm

theorem paint_mean (s : Finset J) (a : Fin 5) :
    univ.expect (painted s a) = paintMean s.card := by
  have eq (i : J) : (univ.expect fun z : Fin 5 =>
      if i ∈ s then (if z = a then (1:ℝ) else 0) else 1) =
      if i ∈ s then (1/5:ℝ) else 1 := by
    by_cases p : i ∈ s
    · simp [p]
    simp [p]
  rw [show painted s a = fun f => _ from funext (paint_as_prod (s := s) a),
    mean_prod (fun i z => if i ∈ s then (if z = a then (1:ℝ) else 0) else 1)]
  simp_rw [eq]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,paintMean]

def paintCov (s t : Finset J) : ℝ := paintMean (s ∪ t).card-paintMean s.card*paintMean t.card

omit [Fintype J] in
theorem paint_bounds (s t : Finset J) : 0 ≤ paintCov s t ∧ paintCov s t ≤ 1 := by
  unfold paintCov paintMean
  constructor
  · rw [sub_nonneg,← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_union_le _ _)
  exact (sub_le_self _ (by positivity)).trans (pow_le_one₀ (by norm_num) (by norm_num))

omit [Fintype J] in
theorem paint_zero (p : Disjoint s t) : paintCov s t = 0 := by
  rw [paintCov,card_union_of_disjoint p,paintMean,paintMean,paintMean,pow_add,sub_self]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A disjoint split of a vector sum with error bounded by its sum of squared lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable [DecidableEq I]

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem bisect_vectors (f : I → E) (s : Finset I) :
    ∃ a b : Finset I, Disjoint a b ∧ a ∪ b = s ∧
      ‖(∑ i ∈ a, f i) - (∑ i ∈ b, f i)‖^2 ≤ ∑ i ∈ s, ‖f i‖^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,b,d,rfl,p⟩ := ih
    simp only [mem_union,not_or] at hi
    have n : i ∉ a ∪ b := by simp [hi]
    let y := (∑ j ∈ a, f j) - (∑ j ∈ b, f j)
    change ‖y‖^2 ≤ _ at p
    by_cases t : ⟪y,f i⟫ ≤ 0
    · refine ⟨insert i a,b,disjoint_insert_left.mpr ⟨hi.2,d⟩,by simp,?_⟩
      rw [sum_insert hi.1,sum_insert n,add_comm (f i),add_sub_right_comm,norm_add_sq_real]
      unfold y at t p
      linarith only [t,p]
    · refine ⟨a,insert i b,disjoint_insert_right.mpr ⟨hi.1,d⟩,by simp,?_⟩
      rw [sum_insert hi.2,sum_insert n,add_comm (f i),← sub_sub,norm_sub_sq_real]
      unfold y at t p
      linarith only [t,p]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Two successive sign choices split a top eigenvector into four nearly equal parts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem balance_half (x y z : E) (p : 0 ≤ δ)
    (d : ‖x-y‖^2 ≤ δ^2) (b : ‖x+y-z‖ ≤ δ) :
    ‖x-(2:ℝ)⁻¹ • z‖ ≤ δ ∧ ‖y-(2:ℝ)⁻¹ • z‖ ≤ δ := by
  have a := le_of_sq_le_sq d p
  have f : (2:ℝ) • (x-(2:ℝ)⁻¹ • z) = x-y+(x+y-z) := by module
  have g : (2:ℝ) • (y-(2:ℝ)⁻¹ • z) = (x+y-z)-(x-y) := by module
  have h := (norm_add_le _ _).trans (add_le_add a b)
  have k := (norm_sub_le _ _).trans (add_le_add b a)
  rw [← f,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [← g,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at k
  constructor <;> linarith only [h,k]

omit [FiniteDimensional ℝ E] in
theorem split_action [DecidableEq I] {s : Finset I} (f : I → E) (p : 0 ≤ δ)
    (fit : ∑ i, ‖f i‖^2 ≤ δ^2) (b : ‖(∑ i ∈ s, f i)-x‖ ≤ δ) :
    ∃ a b : Finset I, Disjoint a b ∧ a ∪ b = s ∧
      ‖(∑ i ∈ a, f i)-(2:ℝ)⁻¹ • x‖ ≤ δ ∧ ‖(∑ i ∈ b, f i)-(2:ℝ)⁻¹ • x‖ ≤ δ := by
  obtain ⟨a,t,d,rfl,v⟩ := bisect_vectors f s
  rw [sum_union d] at b
  exact ⟨a,t,d,rfl,balance_half _ _ _ p
    (v.trans ((sum_le_univ_sum_of_nonneg fun i => sq_nonneg ‖f i‖).trans fit)) b⟩

omit [FiniteDimensional ℝ E] in
theorem quarter_action [DecidableEq I] (f : I → E) (p : 0 ≤ δ)
    (fit : ∑ i, ‖f i‖^2 ≤ δ^2) (sum : ∑ i, f i = c • x) :
    ∃ a b d e : Finset I, Disjoint a b ∧ Disjoint a d ∧ Disjoint b d ∧
      Disjoint a e ∧ Disjoint b e ∧ Disjoint d e ∧
      ‖(∑ i ∈ a, f i)-(c/4) • x‖ ≤ δ ∧ ‖(∑ i ∈ b, f i)-(c/4) • x‖ ≤ δ ∧
      ‖(∑ i ∈ d, f i)-(c/4) • x‖ ≤ δ ∧ ‖(∑ i ∈ e, f i)-(c/4) • x‖ ≤ δ := by
  obtain ⟨s,t,v,_,u,w⟩ := split_action (s := univ) (x := c • x) f p fit
    (by rw [sum,sub_self,norm_zero]; exact p)
  obtain ⟨a,b,h,rfl,q,r⟩ := split_action f p fit u
  obtain ⟨d,e,g,rfl,y,z⟩ := split_action f p fit w
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at v
  have k : (2:ℝ)⁻¹ • ((2:ℝ)⁻¹ • (c • x)) = (c/4) • x := by
    rw [smul_smul,smul_smul]; congr 1; ring
  rw [k] at q r y z
  exact ⟨a,b,d,e,h,v.1.1,v.2.1,v.1.2,v.2.2,g,q,r,y,z⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Estimate a product of four positive partial sums on a common approximate eigenvector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

theorem PosFamily.portion (p : PosFamily A θ) (s : Finset I) :
    ‖∑ i ∈ s, A i‖ ≤ ‖∑ i, A i‖ := by
  classical
  by_contra! h
  have sub : PosFamily (fun i : s => A i) θ := fun i => p i
  have eq : ∑ i : s, A i = ∑ i ∈ s, A i := sum_attach s A
  obtain ⟨y,n,e⟩ := sub.attain (show ‖∑ i, A i‖ < ‖∑ i : s, A i‖ by rw [eq]; exact h)
    (norm_nonneg _)
  rw [eq] at e
  have l : ∑ i ∈ s, ⟪A i y,y⟫ ≤ ∑ i, ⟪A i y,y⟫ :=
    sum_le_univ_sum_of_nonneg fun i => (p i).2.1 y
  rw [← sum_inner,← sum_apply,e,real_inner_smul_left,real_inner_self_eq_norm_sq,n,one_pow,
    mul_one,← sum_inner,← sum_apply] at l
  have d := (∑ i, A i).le_opNorm y
  rw [n,mul_one] at d
  refine h.not_ge (l.trans ((real_inner_le_norm _ _).trans ?_))
  rwa [n,mul_one]

omit [FiniteDimensional ℝ E] in
theorem quarter_next {T : E →L[ℝ] E} {y : E} {b r : ℝ} (cp : 0 ≤ c)
    (h : ‖T‖ ≤ c) (one : ‖T x-(c/4) • x‖ ≤ c/10000)
    (bp : 0 ≤ b) (v : ‖y-b • x‖ ≤ r) :
    ‖T y-(b*(c/4)) • x‖ ≤ c*r+b*(c/10000) := by
  rw [show T y-(b*(c/4)) • x = T (y-b • x)+b • (T x-(c/4) • x) by
    rw [map_sub,map_smul,smul_sub,smul_smul]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((T.le_opNorm _).trans
    (mul_le_mul h v (norm_nonneg _) cp)) ?_)
  rw [norm_smul,Real.norm_of_nonneg bp]
  exact mul_le_mul_of_nonneg_left one bp

omit [FiniteDimensional ℝ E] in
theorem quarter_product {W X Y Z : E →L[ℝ] E} (cp : 0 ≤ c) (n : ‖x‖ = 1)
    (w : ‖W‖ ≤ c) (u : ‖X‖ ≤ c) (y : ‖Y‖ ≤ c)
    (aw : ‖W x-(c/4) • x‖ ≤ c/10000) (ax : ‖X x-(c/4) • x‖ ≤ c/10000)
    (ay : ‖Y x-(c/4) • x‖ ≤ c/10000) (az : ‖Z x-(c/4) • x‖ ≤ c/10000) :
    c^4 ≤ 512*‖W*(X*(Y*Z))‖ := by
  have a := quarter_next cp y ay (by positivity) az
  have b := quarter_next cp u ax (by positivity) a
  have d := quarter_next cp w aw (by positivity) b
  have f := (norm_le_norm_sub_add _ _).trans (add_le_add
    (show ‖(((c/4*(c/4))*(c/4))*(c/4)) • x-W (X (Y (Z x)))‖ ≤ _ by
      rw [norm_sub_rev]) ((W*(X*(Y*Z))).le_opNorm x))
  rw [norm_smul,Real.norm_of_nonneg (by positivity),n] at f
  linarith only [f,d,pow_nonneg cp 4]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Keep the diagonal separate, so that off-diagonal neighbors are charged at the improved rate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable [DecidableEq I]

theorem partial_overlap (N : I → Finset I) {r : ℕ} (card : ∀ i, (N i).card ≤ r)
    (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (g : I → ℝ) (gp : ∀ i, 0 ≤ g i) (f : I → I → ℝ) (pd : 0 ≤ δ)
    (tp : 0 ≤ θ)
    (diag : ∀ i, f i i ≤ g i) (near : ∀ i j, j ∈ N i → i ≠ j → 2*f i j ≤ θ*(g i+g j)) (far : ∀ i j, j ∉ N i → f i j ≤ δ) :
    ∑ i, ∑ j, f i j ≤ (1+θ*r)*(∑ i, g i)+(Fintype.card I:ℝ)^2*δ := by
  have a (i j : I) : 2*f i j ≤
      (if i = j then 2*g i else 0)+
        θ*((if j ∈ N i then g i else 0)+(if i ∈ N j then g j else 0))+2*δ := by
    by_cases e : i = j
    · subst j
      simp only [ite_true]
      have u : 0 ≤ (if i ∈ N i then g i else 0) := by split <;> simp [gp]
      linarith only [diag i,pd,mul_nonneg tp u]
    rw [ite_eq_right e]
    by_cases h : j ∈ N i
    · simp only [ite_eq_left h,ite_eq_left ((sym i j).mp h)]
      linarith only [near i j h e,pd]
    simp only [ite_eq_right h,ite_eq_right (mt (sym i j).mpr h)]
    linarith only [far i j h]
  have z := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => a i j
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at z
  have b := nearby_total N card g gp
  have d : ∑ i, ∑ j, (if i ∈ N j then g j else 0) ≤ (r:ℝ)*∑ j, g j := by
    rw [sum_comm]; exact b
  linarith only [z,mul_le_mul_of_nonneg_left b tp,mul_le_mul_of_nonneg_left d tp]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
