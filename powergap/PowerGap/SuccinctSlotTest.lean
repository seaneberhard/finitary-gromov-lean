/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctProjectionCapture
public import PowerGap.SuccinctRankUpgrade
public import PowerGap.SuccinctRemovalBudget

/-! An orthonormal basis for the allowed pair tensors, including the real and complex degeneracies. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K : E →L[ℝ] E} {V : Rot E}

def coeffs (J K : E →L[ℝ] E) : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] E ⊗[ℝ] E where
  toFun x := vec ((x.1 • (1:E →L[ℝ] E) + x.2.1 • J) + x.2.2.1 • K + x.2.2.2 • (J*K))
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,add_smul,vec_add]
    abel
  map_smul' := by
    intro a x
    simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,vec_add,vec_smul,
      RingHom.id_apply,smul_eq_mul]

def pairSpace (J K : E →L[ℝ] E) := LinearMap.range (coeffs J K)

theorem pair_dim (J K : E →L[ℝ] E) : finrank ℝ (pairSpace J K) ≤ 4 := by
  refine (LinearMap.finrank_range_le (coeffs J K)).trans ?_
  simp [Module.finrank_prod]

abbrev UnitIndex (J K : E →L[ℝ] E) := Fin (finrank ℝ (pairSpace J K))

def unitTensor (J K : E →L[ℝ] E) (i : UnitIndex J K) : E ⊗[ℝ] E :=
  ↑(stdOrthonormalBasis ℝ (pairSpace J K) i)

theorem unit_inner (J K : E →L[ℝ] E) (i j : UnitIndex J K) :
    ⟪unitTensor J K i,unitTensor J K j⟫ = if i = j then 1 else 0 :=
  (stdOrthonormalBasis ℝ (pairSpace J K)).inner_eq_ite i j

theorem unit_norm (J K : E →L[ℝ] E) (i : UnitIndex J K) :
    ‖unitTensor J K i‖ = 1 := (stdOrthonormalBasis ℝ (pairSpace J K)).orthonormal.norm_eq_one _

theorem unit_span {T : E ⊗[ℝ] E} (h : ∀ i, ⟪unitTensor J K i,T⟫ = 0) :
    PairHarmonic J K T := by
  intro x y z w
  let b := stdOrthonormalBasis ℝ (pairSpace J K)
  let v : pairSpace J K := ⟨coeffs J K (x,y,z,w),⟨_,rfl⟩⟩
  change ⟪(v:E ⊗[ℝ] E),T⟫ = _
  rw [← b.sum_repr' v,Submodule.coe_sum,sum_inner]
  exact sum_eq_zero fun i _ => by
    rw [Submodule.coe_smul_of_tower,real_inner_smul_left,show ⟪(b i:E ⊗[ℝ] E),T⟫ = 0 from h i,mul_zero]

theorem unit_flat (jk : ScalarList J K) (i : UnitIndex J K) :
    √(finrank ℝ E:ℝ)*‖mat (unitTensor J K i)‖ ≤ 1 := by
  have m : unitTensor J K i ∈ pairSpace J K :=
    (stdOrthonormalBasis ℝ (pairSpace J K) i).prop
  obtain ⟨⟨x,y,z,w⟩,e⟩ := m
  have a : Scaled (mat (unitTensor J K i)) := by
    rw [← e]
    change Scaled (mat (vec _))
    rw [mat_vec]
    exact ScalarList.scaled jk _ _ _ _
  exact a.hs.trans_eq (by rw [vec_mat,unit_norm])

theorem unit_fixed (j : J*op V = op V*J) (k : K*op V = op V*K) (i : UnitIndex J K) :
    congrIsometry V V (unitTensor J K i) = unitTensor J K i := by
  have m : unitTensor J K i ∈ pairSpace J K :=
    (stdOrthonormalBasis ℝ (pairSpace J K) i).prop
  obtain ⟨⟨x,y,z,w⟩,e⟩ := m
  apply mat_injective
  rw [mat_act,act,← e]
  have c : J*K*op V = op V*(J*K) := by rw [mul_assoc,k,← mul_assoc,j,mul_assoc]
  have d : mat (coeffs J K (x,y,z,w)) * op V = op V * mat (coeffs J K (x,y,z,w)) := by
    change mat (vec _) * op V = op V * mat (vec _)
    rw [mat_vec]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,c,j,k]
  rw [← d,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

omit [FiniteDimensional ℝ E] in
theorem central_rel {A : Type} [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}
    (a : Central s U J) (v : V ∈ relatives s U) : J*op V = op V*J := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp v
  exact a.rebase (Subset.rfl) (mem_product.mp h).1 _ (mem_product.mp h).2

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Real, complex and quaternionic lines, treated uniformly using four real spans. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

def fieldLine (J K : E →L[ℝ] E) (x : E) : Submodule ℝ E :=
  (ℝ ∙ x ⊔ ℝ ∙ J x) ⊔ (ℝ ∙ K x ⊔ ℝ ∙ J (K x))

theorem fieldLine_le :
    fieldLine J K x ≤ P ↔ x ∈ P ∧ J x ∈ P ∧ K x ∈ P ∧ J (K x) ∈ P := by
  simp only [fieldLine,sup_le_iff,span_singleton_le_iff_mem,and_assoc]

theorem fieldLine_self (J K : E →L[ℝ] E) (x : E) : x ∈ fieldLine J K x :=
  (fieldLine_le.mp le_rfl).1

theorem fieldLine_map (a : J*op V = op V*J) (b : K*op V = op V*K) (x : E) :
    ∀ y ∈ fieldLine J K x, V y ∈ fieldLine J K (V x) := by
  have j (w : E) : V (J w) = J (V w) := DFunLike.congr_fun a.symm w
  have k (w : E) : V (K w) = K (V w) := DFunLike.congr_fun b.symm w
  change fieldLine J K x ≤ (fieldLine J K (V x)).comap V.toLinearEquiv.toLinearMap
  rw [fieldLine_le]
  change V x ∈ fieldLine J K (V x) ∧ V (J x) ∈ fieldLine J K (V x) ∧ V (K x) ∈ fieldLine J K (V x) ∧ V (J (K x)) ∈ fieldLine J K (V x)
  simp only [j,k]
  exact fieldLine_le.mp le_rfl

variable [FiniteDimensional ℝ E]

theorem add_rank_bound (P Q : Submodule ℝ E) :
    finrank ℝ (P ⊔ Q : Submodule ℝ E) ≤ finrank ℝ P + finrank ℝ Q := by
  have := finrank_sup_add_finrank_inf_eq P Q
  omega

theorem line_rank_le (J K : E →L[ℝ] E) (x : E) :
    finrank ℝ (fieldLine J K x) ≤ 4 := by
  have one (v : E) : finrank ℝ (ℝ ∙ v : Submodule ℝ E) ≤ 1 := by
    by_cases z : v = 0
    · subst v; rw [span_singleton_eq_bot.mpr rfl,finrank_bot]; decide
    exact (finrank_span_singleton z).le
  have two (a b : E) : finrank ℝ (ℝ ∙ a ⊔ ℝ ∙ b : Submodule ℝ E) ≤ 2 :=
    (add_rank_bound _ _).trans (Nat.add_le_add (one a) (one b))
  exact (add_rank_bound _ _).trans (Nat.add_le_add (two _ _) (two _ _))

theorem field_skew (s : ScalarList J K) : adjoint J = -J ∧ adjoint K = -K ∧
    adjoint (J*K) = -(J*K) ∧ K*J = -(J*K) := by
  rcases s with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,a⟩
  · simp
  · simp [j.skew]
  exact ⟨j.skew,k.skew,(j.pair k (by rw [a,neg_neg])).skew,a⟩

theorem field_square (s : ScalarList J K) :
    (∀ w ∈ P, J (J w) ∈ P) ∧ (∀ w ∈ P, K (K w) ∈ P) := by
  have h {L : E →L[ℝ] E} (l : Imaginary L) (w : E) (v : w ∈ P) :
      L (L w) ∈ P := by
    change (L*L) w ∈ P
    rw [l.square]; exact P.neg_mem v
  rcases s with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,_⟩
  · simp
  · exact ⟨h j,fun _ _ => P.zero_mem⟩
  exact ⟨h j,h k⟩

theorem field_stable (s : ScalarList J K) (x : E) :
    (∀ v ∈ fieldLine J K x, J v ∈ fieldLine J K x) ∧
      (∀ v ∈ fieldLine J K x, K v ∈ fieldLine J K x) := by
  let L := fieldLine J K x
  obtain ⟨b,h,j,k⟩ := (fieldLine_le (J := J) (K := K) (x := x) (P := L)).mp le_rfl
  obtain ⟨c,d⟩ := field_square (P := L) s
  have u : L ≤ L.comap J.toLinearMap := fieldLine_le.mpr ⟨h,c x b,k,c (K x) j⟩
  have flip (y : E) : K (J y) = -J (K y) :=
    DFunLike.congr_fun (field_skew s).2.2.2 y
  have v : L ≤ L.comap K.toLinearMap := by
    refine fieldLine_le.mpr ⟨j,?_,d x b,?_⟩
    · change K (J x) ∈ L
      rw [flip]
      exact L.neg_mem k
    change K (J (K x)) ∈ L
    rw [flip]
    exact L.neg_mem (u (d x b))
  exact ⟨fun _ a => u a,fun _ a => v a⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Remove the four scalar translates of the exceptional space. All remaining lines allow independent sign changes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Insert a pair tensor involving a distinguished slot. The remaining coordinates carry a tensor of order two less. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

abbrev Tail (j : I) (D : Type) := EuclideanSpace ℝ ({i // i ≠ j} → D)

def tails (j : I) (D : Type) [Fintype D] :
    OrthonormalBasis ({i // i ≠ j} → D) ℝ (Tail j D) :=
  EuclideanSpace.basisFun _ _

variable {j k : I} {M N : E ⊗[ℝ] E}

def insertVec (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) (x : I → D) :=
  ⟪X,tails j D ((splitAt j D x).2)⟫ • mat M (b (x j))

def insertPair (j : I) (M : E ⊗[ℝ] E) : Tail j D →ₗ[ℝ] E ⊗[ℝ] F where
  toFun X := pack c (insertVec b j M X)
  map_add' := by
    intro X Y
    simp only [pack,insertVec,inner_add_left,add_smul,add_tmul,sum_add_distrib]
  map_smul' := by
    intro a X
    simp only [pack,insertVec,real_inner_smul_left,RingHom.id_apply,smul_sum,
      ← smul_smul,smul_tmul']

theorem insert_entry (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) (x : I → D) :
    mat (insertPair b c j M X) (c x) =
      ⟪X,tails j D (splitAt j D x).2⟫ • mat M (b (x j)) :=
  pack_at c (insertVec b j M X) x

theorem insert_inner (j : I) (M N : E ⊗[ℝ] E) (X Y : Tail j D) :
    ⟪insertPair b c j M X,insertPair b c j N Y⟫ = ⟪X,Y⟫ * ⟪M,N⟫ := by
  rw [pair_inner c]
  simp only [insert_entry,real_inner_smul_left,real_inner_smul_right]
  have e : ∀ x : I → D, (splitAt j D x).1 = x j := fun _ => rfl
  rw [← (tails j D).sum_inner_mul_inner X Y,pair_inner b,sum_mul]
  simp only [mul_sum]
  rw [sum_comm,← Fintype.sum_prod_type' (fun a y =>
    (⟪X,tails j D y⟫*⟪tails j D y,Y⟫)*⟪mat M (b a),mat N (b a)⟫)]
  refine Fintype.sum_equiv (splitAt j D) _ _ fun x => ?_
  rw [e,real_inner_comm Y]
  ring

theorem insert_norm (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) :
    ‖insertPair b c j M X‖ = ‖X‖ * ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,insert_inner,real_inner_self_eq_norm_sq X,
    real_inner_self_eq_norm_sq M,mul_pow]

theorem insert_test (j : I) (M : E ⊗[ℝ] E) (y : {i // i ≠ j} → D) (T : E ⊗[ℝ] F) :
    ⟪insertPair b c j M (tails j D y),T⟫ =
      ⟪M,reframe (splitAt j D) b (fun x => mat T (c x)) y⟫ := by
  classical
  rw [pair_inner c,pair_inner b]
  simp only [insert_entry,real_inner_smul_left,reframe,pack_at]
  rw [← (splitAt j D).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have e (z : {i // i ≠ j} → D) : (splitAt j D).symm (i,z) j = i :=
    congrArg Prod.fst ((splitAt j D).apply_symm_apply (i,z))
  simp [OrthonormalBasis.inner_eq_ite,e]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An isometric regrouping that puts any chosen tensor slot first and preserves the rotation action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

def focusAt (j : I) : F ≃ₗᵢ[ℝ] (E ⊗[ℝ] Tail j D) :=
  c.equiv (b.tensorProduct (tails j D)) (splitAt j D)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem focus_basis (j : I) (x : I → D) :
    focusAt b c j (c x) = b (x j) ⊗ₜ[ℝ] tails j D (splitAt j D x).2 := by
  rw [focusAt,OrthonormalBasis.equiv_apply_basis,OrthonormalBasis.tensorProduct_apply']
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem focus_pure (j : I) (z : I → E) :
    focusAt b c j (mono b c z) = z j ⊗ₜ[ℝ] mono b (tails j D) (fun i => z i) := by
  let B := c.map (focusAt b c j)
  apply B.repr.injective
  ext x
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
  unfold B
  rw [OrthonormalBasis.map_apply,LinearIsometryEquiv.inner_map_map,real_inner_comm _ (c x),
    focus_basis,real_inner_comm _ (_ ⊗ₜ[ℝ] _),inner_tmul,mono_entry,mono_entry]
  change _ = ⟪z j,b (x j)⟫ * ∏ l : {i // i ≠ j}, ⟪z l,b (x l)⟫
  rw [← prod_subtype (univ.erase j) (p := fun i => i ≠ j) (by simp)
    (fun i => ⟪z i,b (x i)⟫),mul_prod_erase _ (fun i => ⟪z i,b (x i)⟫) (mem_univ j)]

variable [DecidableEq D]

omit [FiniteDimensional ℝ E] in
theorem focus_rotate (j : I) (V : Rot E) (T : F) :
    focusAt b c j (liftRot b c V T) = rotateFirst b (tails j D) V (focusAt b c j T) := by
  rw [← c.sum_repr' T]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun x _ => ?_
  rw [lift_basis,focus_pure,focus_basis]
  change _ = ⟪c x,T⟫ • (V (b (x j)) ⊗ₜ[ℝ] liftRot b (tails j D) V (tails j D (splitAt j D x).2))
  rw [lift_basis]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Two successive harmonic projections for which the product of the losses is small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Every low-rank projection is small after one flat cut and one harmonic projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! After two cuts the operator norm of the harmonic projection has the required bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! Adapt the order, sample size and refinement price to the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 25000000
variable {t d : ℕ}

def powerLength (t d : ℕ) : ℕ :=
  2*min 232420 (max 1700 ((Nat.log t d-2111249)/2))

def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def listOrder (t d : ℕ) : ℕ := 2113969 - powerLength t d

theorem powerLength_lo (t d : ℕ) : 2000 ≤ powerLength t d := by
  unfold powerLength
  omega

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 464840 := by
  unfold powerLength
  omega

theorem upper_band (big : 6000001 ≤ t) {e h : ℕ} (lo : t^e ≤ d) (cut : ¬ t^h ≤ d) : e < h :=
  lt_of_not_ge fun w => cut ((Nat.pow_le_pow_right (by omega) w).trans lo)

theorem projected_band (big : 6000001 ≤ t) {e : ℕ} (top : e < 2576390) (lo : t^e ≤ d) :
    2*e+2-powerLength t d+1 ≤ e+2111849 := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

theorem projected_level (big : 6000001 ≤ t) {e i : ℕ} (top : e < 2535660) (lo : t^e ≤ d)
    (_fit : i+2 ≤ 311557) (rank : 2*i ≤ min 309576 (max 2016 (min e 3000001-2535660+16))) :
    2*e+2-powerLength t d+1 ≤ e+(2113349-i) := by
  have hi : i ≤ 1010 := by omega
  exact (projected_band big (by omega) lo).trans (Nat.add_le_add_left (by omega) _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The selected orders pay for both the number of tests and their variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 25000000
variable {t d : ℕ}

theorem moment_order_le (big : 6000001 ≤ t) (d : ℕ) :
    momentOrder t d ≤ t^465570 :=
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
    j*t^(listOrder t d) ≤ t^2113989 := by
  refine (Nat.mul_le_mul_right _ ord).trans ?_
  unfold momentOrder listOrder
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A second output cut squares only a polynomial displacement factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t d : ℕ}

def halfDegree (t d : ℕ) := powerLength t d / 4 + 20

theorem twice_price (big : 6000001 ≤ t) (rank : t^2114046 ≤ d) :
    4000*(power t (halfDegree t d))^2*power t (splitSize t d) ≤ (d:ℝ) := by
  rw [mul_assoc,sq,power_mul,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 2114046).trans_le rank
  refine (power_gain big ?_ (by norm_num)).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))
  unfold halfDegree powerLength
  obtain ⟨s₁,s₂⟩ := rank_lines h
  have lo := splitSize_lo t d
  omega

theorem twice_room (big : 6000001 ≤ t) (rank : t^2114046 ≤ d) :
    (power t (spreadDegree t d))^2 ≤ √(d:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [spread_degree_sq,sq,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 2114046).trans_le rank
  refine (power_mono big ?_).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))
  unfold powerLength
  omega

theorem twice_budget (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    4*(1+8*(d:ℝ)^4)^2 ≤ tower t 5 := by
  let B := tower t 4
  have p : 1 ≤ B := tower_one _ _
  have q : 324 ≤ B := (by norm_num : (324:ℝ) ≤ 80000).trans (tower_big big 4 (by decide))
  have k : (d:ℝ)^4 ≤ B^4 :=
    pow_le_pow_left₀ (by positivity) (strong_dim big dim 4 (by decide)) _
  have u : 1+8*(d:ℝ)^4 ≤ 9*B^4 := by linarith only [k,one_le_pow₀ p (n := 4)]
  refine le_trans ?_ (tower_raise big (by decide : 4 < 5) (by omega : 9 ≤ t))
  change _ ≤ B^9
  rw [pow_succ' B 8]
  linarith only [pow_le_pow_left₀ (by positivity) u 2,mul_le_mul_of_nonneg_right q
    (show 0 ≤ B^8 by positivity)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Inserting an invariant pair intertwines the tensor rotations in the two orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end

/-! A Parseval estimate against tests that ignore the paired coordinate. It controls both the operator norm and mixed pair overlaps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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
end BGT.Gap.Power.Rotations.Succinct
end
