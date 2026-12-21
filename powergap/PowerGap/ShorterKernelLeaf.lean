/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterCoreMidpoint
public import PowerGap.ShorterCornerSquare
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterLocalLadder
public import PowerGap.ShorterLocalQuadratic
public import PowerGap.ShorterLocalTransfer
public import PowerGap.ShorterSignAverage
public import PowerGap.VolumeCost

/-! Mixed tensor products and Hilbert–Schmidt pairings. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}
def rectOp (A B : E →L[ℝ] E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (TensorProduct.map A.toLinearMap B.toLinearMap).toContinuousLinearMap

theorem rectOp_pure (A B : E →L[ℝ] E) (x y : E) :
    rectOp A B (x ⊗ₜ[ℝ] y) = A x ⊗ₜ[ℝ] B y := by
  rw [rectOp,LinearMap.coe_toContinuousLinearMap',TensorProduct.map_tmul]
  rfl

theorem rectOp_mul (A B C D : E →L[ℝ] E) :
    rectOp (A*C) (B*D) = rectOp A B * rectOp C D := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    change _ = rectOp A B (rectOp C D (x ⊗ₜ[ℝ] y))
    rw [rectOp_pure,rectOp_pure,rectOp_pure]; rfl
  | add x y a b => rw [map_add,map_add,a,b]

theorem rectOp_trace (A B : E →L[ℝ] E) : realTr (rectOp A B) = realTr A * realTr B := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis (b.tensorProduct b),realTr_basis b,realTr_basis b,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',rectOp_pure,inner_tmul]

theorem rectOp_adj (A B : E →L[ℝ] E) : adjoint (rectOp A B) = rectOp (adjoint A) (adjoint B) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left]
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | tmul z u =>
      rw [rectOp_pure,rectOp_pure,inner_tmul,inner_tmul,adjoint_inner_left,adjoint_inner_left]
    | add v w h k => rw [map_add,inner_add_right,inner_add_right,h,k]
  | add x y a b => rw [map_add,inner_add_left,inner_add_left,a,b]

theorem rectOp_vec (A B D : E →L[ℝ] E) :
    rectOp A B (vec D) = vec (A*D*adjoint B) := by
  apply mat_injective
  rw [mat_vec]
  ext y
  apply ext_inner_right ℝ
  intro x
  rw [mat_inner,← adjoint_inner_right,rectOp_adj,rectOp_pure,← mat_inner,mat_vec,
    adjoint_inner_right]
  rfl

theorem rectOp_inner (A B C D : E →L[ℝ] E) :
    ⟪vec (rectOp A B), vec (rectOp C D)⟫ = ⟪vec A, vec C⟫ * ⟪vec B, vec D⟫ := by
  rw [vec_trace,rectOp_adj,← rectOp_mul,rectOp_trace,vec_trace,vec_trace]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A noncommutation test using two orthogonal families. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

def crossTurn (V U : Rot E) (z : E ⊗[ℝ] E) :=
  rectOp (op V) (mat z) (vec (op U))

theorem cross_eq (V U : Rot E) : crossTurn V U (point V) = point (V*U*V⁻¹) := by
  rw [crossTurn,rectOp_vec,point,point,frame,frame,map_smul,mat_vec,
    map_smulₛₗ,starRingEnd_apply,star_trivial,adj_op_inv,mul_smul_comm,vec_smul,map_mul op,map_mul op]

theorem cross_sub (V U : Rot E) (x y : E ⊗[ℝ] E) :
    ‖crossTurn V U x - crossTurn V U y‖ ≤ ‖x-y‖ := by
  rw [crossTurn,crossTurn,rectOp_vec,rectOp_vec,← vec_sub,← mul_sub,← map_sub,← map_sub,
    ← map_mul op]
  exact (vec_left_contraction (norm_op (V*U)) _).trans_eq (by rw [vec_adjoint,vec_mat])

variable [Nontrivial E]

theorem cross_near (h : ce U V ≤ 1) :
    1/2 ≤ ⟪crossTurn V U (point V),point U⟫ := by
  have c : separation (V*U*V⁻¹) U ≤ 1 := by
    rw [← separation_right V,mul_assoc _ V⁻¹,inv_mul_cancel,mul_one,separation_symm]
    exact (separation_le _ _).trans h
  have a := pow_le_pow_left₀ (norm_nonneg _) c 2
  rw [norm_sub_sq_real,point_unit,point_unit] at a
  rw [cross_eq]
  linarith

theorem cross_score (h : ce U V ≤ 1) (w : ‖x‖ ≤ 1) (p : ‖point U-x‖ ≤ 1/5)
    (q : ‖point V-z‖ ≤ 1/5) :
    1/10 ≤ ⟪vec (rectOp (op V) (mat z)),x ⊗ₜ[ℝ] vec (op U)⟫ := by
  rw [← mat_inner,mat_vec]
  have a := (real_inner_le_norm (crossTurn V U (point V)) (point U-x)).trans
    (mul_le_mul_of_nonneg_left p (norm_nonneg _))
  rw [inner_sub_right,cross_eq,point_unit] at a
  have b := (real_inner_le_norm (crossTurn V U (point V)-crossTurn V U z) x).trans
    (mul_le_mul ((cross_sub V U _ _).trans q) w (norm_nonneg _) (by norm_num))
  rw [inner_sub_left,cross_eq] at b
  have c := cross_near h
  rw [cross_eq] at c
  change 1/10 ≤ ⟪crossTurn V U z,x⟫
  linarith

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Sum of the mixed scores for two families close to orthogonal systems. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

theorem short_orthogonal_sum {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : Fin r → F) (d : ℝ) (p : ∀ i, ⟪u i,u i⟫ ≤ d)
    (q : ∀ i j, i ≠ j → ⟪u i,u j⟫ = 0) :
    ‖∑ i, u i‖^2 ≤ (r:ℝ)*d := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  have s (i : Fin r) (_ : i ∈ univ) : ⟪u i,∑ j, u j⟫ ≤ d := by
    rw [inner_sum,Finset.sum_eq_single i]
    · exact p i
    · exact fun j _ hj => q i j (Ne.symm hj)
    · simp
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum s

structure OrthogonalRows (U : Fin r → Rot E) (w : Fin r → E ⊗[ℝ] E) : Prop where
  unit : ∀ i, ‖w i‖ ≤ 1
  close : ∀ i, ‖point (U i) - w i‖ ≤ 1/5
  perp : ∀ i j, i ≠ j → ⟪w i,w j⟫ = 0

variable {U' : Fin r → Rot E} {w : Fin r → E ⊗[ℝ] E}

theorem OrthogonalRows.left_cost (h : OrthogonalRows U' w) :
    ‖∑ i, w i ⊗ₜ[ℝ] vec (op (U' i))‖^2 ≤ (r:ℝ)*dR E := by
  refine short_orthogonal_sum (fun i => w i ⊗ₜ[ℝ] vec (op (U' i))) (dR E) ?_ ?_
  · intro i
    rw [inner_tmul,real_inner_self_eq_norm_sq,vec_trace,adj_op_inv,← map_mul op,
      inv_mul_cancel,map_one,realTr_one]
    exact mul_le_of_le_one_left (dR_nonneg _) (pow_le_one₀ (norm_nonneg _) (h.unit i))
  · intro i j ne
    rw [inner_tmul,h.perp i j ne,zero_mul]

theorem OrthogonalRows.right_cost (h : OrthogonalRows U' w) :
    ‖∑ i, vec (rectOp (op (U' i)) (mat (w i)))‖^2 ≤ (r:ℝ)*dR E := by
  apply short_orthogonal_sum
  · intro i
    rw [rectOp_inner,vec_mat,real_inner_self_eq_norm_sq (w i),vec_trace,adj_op_inv,
      ← map_mul op,inv_mul_cancel,map_one,realTr_one]
    exact mul_le_of_le_one_right (dR_nonneg _) (pow_le_one₀ (norm_nonneg _) (h.unit i))
  · intro i j ne
    rw [rectOp_inner,vec_mat,vec_mat,h.perp i j ne,mul_zero]

theorem OrthogonalRows.not_commuting [Nontrivial E] {V' : Fin r → Rot E}
    {z : Fin r → E ⊗[ℝ] E} (h : OrthogonalRows U' w) (k : OrthogonalRows V' z)
    (big : 10*dR E < r) (c : ∀ i j, ce (U' i) (V' j) ≤ 1) : False := by
  let A := ∑ i, w i ⊗ₜ[ℝ] vec (op (U' i))
  let B := ∑ j, vec (rectOp (op (V' j)) (mat (z j)))
  have p : ⟪B,A⟫ ≤ r*dR E := by
    have u : ‖A‖^2 ≤ r*dR E := h.left_cost
    have v : ‖B‖^2 ≤ r*dR E := k.right_cost
    exact (real_inner_le_norm B A).trans (by nlinarith [sq_nonneg (‖B‖-‖A‖)])
  have m : (r:ℝ)*(r*(1/10:ℝ)) ≤ ⟪B,A⟫ := by
    have b (j : Fin r) (_ : j ∈ univ) :
        r*(1/10:ℝ) ≤ ⟪vec (rectOp (op (V' j)) (mat (z j))),A⟫ := by
      unfold A
      rw [inner_sum]
      have a := sum_le_sum (s := (univ : Finset (Fin r)))
        fun i _ => cross_score (c i j) (h.unit i) (h.close i) (k.close j)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using a
    unfold B
    rw [sum_inner]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum b
  have rp : (0:ℝ) < r := lt_trans (by have := dR_pos (E := E); positivity) big
  linarith [mul_lt_mul_of_pos_left big rp]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A family with small averages cannot have all projections onto a small space large. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

variable {I : Type} {s : Finset I} {f : I → E} {m : ℕ}
open scoped Classical

def SmallAverages (m : ℕ) (s : Finset I) (f : I → E) : Prop :=
  ∀ a ⊆ s, m ≤ a.card → ‖∑ i ∈ a, f i‖ ≤ (a.card:ℝ) / 6

omit [FiniteDimensional ℝ E] in
theorem SmallAverages.at_centre (h : SmallAverages m s f) (a : Finset I) (sub : a ⊆ s)
    (size : m ≤ a.card) (nonempty : a.Nonempty) (P : Submodule ℝ E)
    [P.HasOrthogonalProjection] (i : I)
    (w : ∀ k ∈ a, ‖P.starProjection (f i) - P.starProjection (f k)‖ ≤ 1/40) :
    ‖P.starProjection (f i)‖ ≤ 1/5 := by
  have v := (norm_sum_le a (fun k => P.starProjection (f i)-P.starProjection (f k))).trans
    (sum_le_sum w)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ,
    ← map_sum] at v
  have t := (P.starProjection.le_opNorm (∑ k ∈ a, f k)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le).trans (h a sub size))
  have b := (norm_le_norm_sub_add ((a.card:ℝ) • P.starProjection (f i))
    (P.starProjection (∑ k ∈ a, f k))).trans (add_le_add v t)
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at b
  have r : (0:ℝ) < a.card := by exact_mod_cast card_pos.mpr nonempty
  exact le_of_mul_le_mul_left (by linarith) r

theorem SmallAverages.project (h : SmallAverages m s f) (u : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (P : Submodule ℝ E) (size : 2^(7*finrank ℝ P)*m < s.card) :
    ∃ i ∈ s, ‖P.starProjection (f i)‖ ≤ 1/5 := by
  let g := fun i => P.orthogonalProjectionOnto (f i)
  have small (i : I) (hi : i ∈ s) : ‖g i‖ ≤ 1 :=
    (P.orthogonalProjectionOnto.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) P.orthogonalProjectionOnto_norm_le).trans (u i hi))
  obtain ⟨t,ts,p,q⟩ := net_exists s g (by norm_num : (0:ℝ) ≤ 1/40)
  have k := ball_count (l := 7) t g (by norm_num : (0:ℝ) < 1/80)
    (by norm_num : (1:ℝ)+1/80 ≤ 2^7*(1/80)) (fun _ hi => small _ (ts hi))
    (fun _ hi _ hj ne => (by norm_num : (1:ℝ)/80+1/80 ≤ 1/40).trans (p _ hi _ hj ne).le)
  let F := fun i => s.filter fun l => ‖g i-g l‖ ≤ 1/40
  have sub : s ⊆ t.biUnion F := by
    intro l hl
    obtain ⟨i,hi,c⟩ := q _ hl
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hl,(norm_sub_rev _ _).le.trans c⟩⟩
  have rich : ∃ i ∈ t, m < (F i).card := by
    by_contra! bad
    have many := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum bad))
    rw [sum_const,smul_eq_mul] at many
    exact size.not_ge (many.trans (Nat.mul_le_mul_right _ k))
  obtain ⟨i,hi,b⟩ := rich
  refine ⟨i,ts hi,h.at_centre (F i) (filter_subset _ _) b.le
    (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b)) P i ?_⟩
  intro j hj
  have c : ‖g i-g j‖ ≤ 1/40 := (mem_filter.mp hj).2
  exact c

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Large sets with small hereditary averages cannot centralize one another even approximately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

variable [Nontrivial E] {m : ℕ} {s a : Finset (Rot E)}

theorem SmallAverages.rows (h : SmallAverages m s point)
    (size : 2^(7*r)*m < s.card) :
    ∃ (u : Fin r → Rot E) (w : Fin r → E ⊗[ℝ] E),
      (∀ i, u i ∈ s) ∧ OrthogonalRows u w := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0⟩
  | succ r ih =>
    have cut (k : ℕ) (p : k ≤ r+1) : 2^(7*k)*m < s.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 7 p))) size
    obtain ⟨u,w,us,wh⟩ := ih (cut r (Nat.le_succ _))
    let P := Submodule.span ℝ (Set.range w)
    have dim : finrank ℝ P ≤ r := (finrank_range_le_card w).trans_eq (Fintype.card_fin _)
    obtain ⟨U,hU,p⟩ := h.project (fun i _ => (point_unit i).le) P
      (cut _ (dim.trans (Nat.le_succ _)))
    let z := Pᗮ.starProjection (point U)
    have zp : z ∈ Pᗮ := (Pᗮ.orthogonalProjectionOnto (point U)).prop
    have zl : ‖z‖ ≤ 1 := (Pᗮ.starProjection.le_opNorm (point U)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans_eq (point_unit U))
    have zc : ‖point U-z‖ ≤ 1/5 := by
      unfold z
      rw [starProjection_orthogonal_val,sub_sub_cancel]
      exact p
    have wo (i : Fin r) : ⟪w i,z⟫ = 0 :=
      (mem_orthogonal _ _).mp zp _ (subset_span ⟨i,rfl⟩)
    refine ⟨Fin.cons U u,Fin.cons z w,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hU
      | succ i => simpa only [Fin.cons_succ] using us i
    · intro i
      cases i using Fin.cases with
      | zero => exact zl
      | succ i => simpa only [Fin.cons_succ] using wh.unit i
    · intro i
      cases i using Fin.cases with
      | zero => exact zc
      | succ i => simpa only [Fin.cons_succ] using wh.close i
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ j => rw [Fin.cons_zero,Fin.cons_succ]; exact (real_inner_comm (w j) z).trans (wo j)
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [Fin.cons_zero,Fin.cons_succ,wo]
        | succ j => rw [Fin.cons_succ,Fin.cons_succ,wh.perp i j (fun e => ne (congrArg Fin.succ e))]

theorem SmallAverages.conflict (h : SmallAverages m s point) (k : SmallAverages m a point)
    (hs : 2^(112*finrank ℝ E)*m < s.card) (ha : 2^(112*finrank ℝ E)*m < a.card)
    (comm : ∀ U ∈ s, ∀ V ∈ a, ce U V ≤ 1) : False := by
  rw [show 112*finrank ℝ E = 7*(16*finrank ℝ E) by ring] at hs ha
  obtain ⟨u,w,us,wh⟩ := h.rows hs
  obtain ⟨v,z,va,zh⟩ := k.rows ha
  refine wh.not_commuting zh ?_ (fun i j => comm _ (us i) _ (va j))
  have e : 10 * dR E < 16 * dR E := by linarith [dR_pos (E := E)]
  push_cast
  exact e

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Many separated commutators with one test word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem commutator_cut (ne : S.Nonempty) (small : η+η ≤ ε)
    (cov : ∀ Y ∈ S, ∃ Z ∈ T, ud ⁅Y,W⁆ Z ≤ η) (size : T.card ≤ N) :
    ∃ b, Shrink S b N ∧ Tight b (fun Y => ⁅Y,W⁆) ε := by
  obtain ⟨b,h,Z,_,a⟩ := large_record (p := fun Y Z => ud ⁅Y,W⁆ Z ≤ η) ne cov
  refine ⟨b,⟨h.1,h.2.1,h.2.2.trans (Nat.mul_le_mul_right _ size)⟩,?_⟩
  intro i hi k hk
  exact (ud.tri _ Z _).trans ((add_le_add (a _ hi)
    ((ud.symm Z ⁅k,W⁆).le.trans (a _ hk))).trans small)

omit [FiniteDimensional ℝ E] in
theorem ProbeCost.commutes (pr : ProbeCost E p j ε δ)
    (sv : B.Nonempty) (pos : 0 ≤ η) (small : η+η ≤ ε) (high : 0 < N)
    (few : ∀ W ∈ (insert 1 A)^p, ∀ T ⊆ B.image (fun Y => ⁅Y,W⁆),
      UDSeparated T η → T.card ≤ N) :
    ∃ b, Shrink B b (N^j) ∧ ∀ i ∈ b, ∀ k ∈ b, ∀ W ∈ A, ce W (i⁻¹*k) ≤ δ := by
  have cut (W) (w : W ∈ (insert 1 A)^p) (v) (s : v ⊆ B) (e : v.Nonempty) :
      ∃ b, Shrink v b N ∧ Tight b (fun Y => ⁅Y,W⁆) ε := by
    obtain ⟨T,h,a,c⟩ := ud.net (B.image (fun Y => ⁅Y,W⁆)) pos
    exact commutator_cut e small (fun _ i => c _ (mem_image_of_mem _ (s i))) (few _ w _ h a)
  obtain ⟨b,q,t⟩ := pr.shrink (R := id) (mem_insert_self 1 A) sv cut high
  exact ⟨b,q,fun _ i _ k _ w => t _ i _ k _ (mem_insert_of_mem w)⟩

def SparseWords (C : Finset (Rot E)) (l : ℕ) (η : ℝ) (m : ℕ) :=
  ∀ S ⊆ C^l, UDSeparated S η → SmallAverages m S point

variable [Nontrivial E]

theorem SparseWords.grow (h : SparseWords C l η m) (pr : ProbeCost E p j ε 1)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (pos : 0 ≤ η) (small : η+η ≤ ε)
    (as : A ⊆ C^l) (sa : UDSeparated A η) (bs : B ⊆ C^r) (sb : UDSeparated B η)
    (time : r+r ≤ l) (hp : 0 < N)
    (many : 2^(112*finrank ℝ E)*m < A.card)
    (more : N^j*(2^(112*finrank ℝ E)*m) < B.card) :
    ∃ W ∈ (insert 1 A)^p, ∃ T ⊆ B.image (fun Y => ⁅Y,W⁆),
      UDSeparated T η ∧ N < T.card := by
  by_contra! few
  have sv := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) more)
  obtain ⟨b,q,v⟩ := pr.commutes sv pos small hp few
  have rich : 2^(112*finrank ℝ E)*m < b.card :=
    lt_of_mul_lt_mul_left (more.trans_le q.2.2) (Nat.zero_le _)
  obtain ⟨X,x⟩ := q.2.1
  let F := fun Y => X⁻¹ * Y
  have sub : b.image F ⊆ C^l := by
    intro Y y
    obtain ⟨Z,z,rfl⟩ := mem_image.mp y
    exact pow_subset_pow_right one time
      (sym_word_mul (sym_word_inv sym (bs (q.1 x))) (bs (q.1 z)))
  have sep : UDSeparated (b.image F) η := by
    intro Y y Z z ne
    obtain ⟨U,u,rfl⟩ := mem_image.mp y
    obtain ⟨V,w,rfl⟩ := mem_image.mp z
    unfold F
    rw [ud.left]
    exact sb _ (q.1 u) _ (q.1 w) (fun e => ne (congrArg F e))
  have eq := card_image_of_injective b (show Function.Injective F from fun _ _ e => mul_left_cancel e)
  refine (h A as sa).conflict (h _ sub sep) many (by rwa [eq]) ?_
  intro U u V w
  obtain ⟨Y,y,rfl⟩ := mem_image.mp w
  exact v X x Y y U u

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A pair of approximate kernels gives words close on the union of their indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
  {w h d M : ℕ}

def Gather (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (C : Finset (Rot E))
    (r : ℕ) (σ η : ℝ) (N : ℕ) :=
  ∃ A ⊆ nearby P b C r σ, UDSeparated A η ∧ N < A.card

omit [FiniteDimensional ℝ E]
theorem Gather.mono (v : Gather P b C r σ η N) (one : 1 ∈ C)
    (sub : c ⊆ b) (le : r ≤ l) (s : σ ≤ δ) :
    Gather P c C l δ η N := by
  obtain ⟨A,a,u,z⟩ := v
  refine ⟨A,?_,u,z⟩
  intro X x
  obtain ⟨inC,q⟩ := mem_filter.mp (a x)
  exact mem_filter.mpr ⟨pow_subset_pow_right one le inC,fun _ i => (q _ (sub i)).trans s⟩

omit [DecidableEq (Rot E)] in
theorem Motion.pair [DecidableEq J] (act : Actions H P) (x : X ∈ H) (y : Y ∈ H)
    (a : Motion P b X σ) (z : Motion P c Y σ) :
    Motion P (b ∪ c) ⁅Y,X⁆ (σ+σ) := by
  intro i v
  rcases mem_union.mp v with u|u
  · exact act.short y x a _ u
  rw [act.bracket i y x,ce.comm,ce.symm,← ce.comm,← act.bracket i x y]
  exact act.short x y z _ u

theorem near_pair [DecidableEq J] (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (pos : 0 ≤ σ)
    (hp : 1 ≤ p) (len : 4*p ≤ w)
    (a : A ⊆ nearby P b C r σ) (x : X ∈ (insert 1 A)^p)
    (y : Y ∈ nearby P c C r σ) :
    ⁅Y,X⁆ ∈ nearby P (b ∪ c) C (r*w) (w*σ) := by
  have t : insert 1 A ⊆ nearby P b C r σ :=
    insert_subset (mem_filter.mpr ⟨one_mem_pow one,act.zero pos⟩) a
  have u : insert 1 A ⊆ C^r := t.trans (filter_subset _ _)
  have xp := word_charge u x
  obtain ⟨yp,f⟩ := mem_filter.mp y
  have g := act.word (fun _ h => closed_word sub (u h)) (fun _ h => (mem_filter.mp (t h)).2) x
  refine mem_filter.mpr ⟨?_,?_⟩
  · rw [commutatorElement_def]
    refine pow_subset_pow_right one ?_ (sym_word_mul (sym_word_mul (sym_word_mul yp xp)
      (sym_word_inv sym yp)) (sym_word_inv sym xp))
    have m := Nat.mul_le_mul_left r len
    have d : r ≤ r*p := by simpa using Nat.mul_le_mul_left r hp
    rw [show r*(4*p)=4*(r*p) by ring] at m
    omega
  · have h : σ ≤ p*σ := le_mul_of_one_le_left pos (by exact_mod_cast hp)
    refine (Motion.pair act (closed_word sub xp) (closed_word sub yp) g (f.mono h)).mono ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p+p ≤ w)) pos

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A second commutator recovers the size of the family at each binary join. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
  {w h d M : ℕ}


variable [Nontrivial E] [DecidableEq J]
variable {M₀ : ℕ}

/-- The same probe list size and the same reserve of separated elements can be used
at every height. The accuracy and word length change by a factor at most w on each use. -/
structure KernelBudget (C S : Finset (Rot E)) (l w N : ℕ) (η : ℝ) : Prop where
  unit : 1 ∈ C
  sym : C⁻¹ = C
  pos : 0 ≤ η
  enough : 4 ≤ w
  inside : S ⊆ C
  separated : UDSeparated S η
  tests : ∃ (p j m : ℕ) (ε : ℝ), 1 ≤ p ∧ 4*p ≤ w ∧ η+η ≤ ε ∧
    ProbeCost E p j ε 1 ∧ SparseWords C l η m ∧ 0 < m ∧
    (2^(112*finrank ℝ E)*m)^j*(2^(112*finrank ℝ E)*m) ≤ N ∧
    N^j*(2^(112*finrank ℝ E)*m) < S.card

theorem SparseWords.join (h : SparseWords C l η m) (pr : ProbeCost E p j ε 1)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (pos : 0 ≤ η) (small : η+η ≤ ε)
    (hp : 1 ≤ p) (len : 4*p ≤ w)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (err : 0 ≤ σ) (time : r*w ≤ l)
    (a : Gather P b C r σ η (2^(112*finrank ℝ E)*m))
    (t : Gather P c C r σ η (N^j*(2^(112*finrank ℝ E)*m))) (high : 0 < N) :
    Gather P (b ∪ c) C (r*w) (w*σ) η N := by
  obtain ⟨A,u,v,g⟩ := a
  obtain ⟨B,x,y,z⟩ := t
  have d : r+r ≤ l := by
    rw [← mul_two]
    exact (Nat.mul_le_mul_left r (by omega : 2 ≤ w)).trans time
  have e : A ⊆ C^l := u.trans ((filter_subset _ _).trans
    (pow_subset_pow_right one (by omega : r ≤ l)))
  obtain ⟨X,f,T,i,k,big⟩ := h.grow pr one sym pos small e v
    (x.trans (filter_subset _ _)) y d high g z
  refine ⟨T,?_,k,big⟩
  intro Z q
  obtain ⟨Y,j₁,rfl⟩ := mem_image.mp (i q)
  exact near_pair act sub one sym err hp len u f (x j₁)

omit [Nontrivial E] [DecidableEq J] [FiniteDimensional ℝ E] in
theorem Gather.lower (a : Gather P b C r σ η N) (le : M ≤ N) :
    Gather P b C r σ η M := by
  obtain ⟨A,x,y,z⟩ := a
  exact ⟨A,x,y,le.trans_lt z⟩

theorem KernelBudget.step (v : KernelBudget C S l w N η)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (err : 0 ≤ σ) (rp : 1 ≤ r) (time : r*w*w ≤ l)
    (a : Gather P b C r σ η N) (t : Gather P c C r σ η N) :
    Gather P (b ∪ c) C (r*w*w) (w*(w*σ)) η N := by
  obtain ⟨p,j,m,ε,hp,len,small,pr,h,mp,rate,rich⟩ := v.tests
  have wp : 1 ≤ w := by omega
  have rw₁ : r ≤ r*w := by simpa using Nat.mul_le_mul_left r wp
  have rw₂ : r*w ≤ r*w*w := by simpa using Nat.mul_le_mul_left (r*w) wp
  let L := 2^(112*finrank ℝ E)*m
  have lp : 0 < L := by unfold L; positivity
  have ln : L ≤ N := (Nat.le_mul_of_pos_left _ (pow_pos lp j)).trans rate
  have g := h.join pr v.unit v.sym v.pos small hp len act sub err (rw₂.trans time)
    (a.lower ln) (t.lower rate) lp
  have f : Gather P ∅ C (r*w) (w*σ) η (N^j*L) := by
    refine ⟨S,?_,v.separated,rich⟩
    intro X x
    refine mem_filter.mpr ⟨?_,fun i u => (notMem_empty i u).elim⟩
    exact pow_subset_pow_right v.unit (rp.trans rw₁) (by rw [pow_one];exact v.inside x)
  have end₁ := h.join pr v.unit v.sym v.pos small hp len act sub
    (by positivity) time g f (lp.trans_le ln)
  rwa [union_empty] at end₁

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Balanced binary union of the lists of summands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
  {w h d M : ℕ}


variable [Nontrivial E] [DecidableEq J]

theorem KernelBudget.tree (v : KernelBudget C S l w N η)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (err : 0 ≤ σ) (rp : 1 ≤ r)
    (leaf : ∀ a ⊆ b, a.card ≤ 1 → Gather P a C r σ η N)
    (count : b.card ≤ 2^h) (time : r*(w*w)^h ≤ l) :
    Gather P b C (r*(w*w)^h) (((w:ℝ)*w)^h*σ) η N := by
  induction h generalizing b with
  | zero =>
    rw [pow_zero] at count
    simpa only [pow_zero,mul_one,one_mul] using leaf _ (Subset.refl _) count
  | succ h ih =>
    obtain ⟨a,ab,ac⟩ := exists_subset_card_eq (min_le_right (2^h) b.card)
    have u : a.card ≤ 2^h := ac.le.trans (min_le_left _ _)
    have z : (b \ a).card ≤ 2^h := by
      rw [card_sdiff_of_subset ab,ac]
      rw [pow_succ] at count
      omega
    have le := v.enough
    have inc : 1 ≤ w := by omega
    have pos : 1 ≤ r*(w*w)^h :=
      Nat.succ_le_of_lt (by positivity)
    rw [pow_succ,← mul_assoc r,← mul_assoc] at time
    have w₀ : r*(w*w)^h ≤ l := by
      exact le_trans (Nat.le_mul_of_pos_right _ inc)
        (le_trans (Nat.le_mul_of_pos_right _ inc) time)
    have left := ih (fun x y => leaf x (y.trans ab)) u w₀
    have right := ih (fun x y => leaf x (y.trans sdiff_subset)) z w₀
    have pair := v.step act sub (by positivity) pos time left right
    have eq : a ∪ (b \ a) = b := by
      ext j
      simp only [Finset.mem_union,Finset.mem_sdiff]
      exact ⟨fun x => x.elim (fun a' => ab a') And.left,fun x =>
        or_iff_not_imp_left.mpr fun y => ⟨x,y⟩⟩
    rw [eq] at pair
    rw [pow_succ,pow_succ ((w:ℝ)*w),← mul_assoc r,← mul_assoc]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using pair

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Costs for one leaf and the logarithmic number of binary steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {u t d x y z f : ℕ}
set_option exponentiation.threshold 25000000

theorem restore_tree_pay (big : 6000001 ≤ u) (j₀ : j ≤ u)
    (cut : f ≤ u) (dim : d ≤ u^3000001) :
    (2^(u^3000007))^j*2^(f*d) ≤ 2^(u^3000009) := by
  have a : 1 < u := by omega
  rw [← pow_mul,← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  have b := Nat.mul_le_mul_left (u^3000007) j₀
  rw [← pow_succ] at b
  have c := Nat.mul_le_mul cut dim
  rw [← pow_succ'] at c
  refine (Nat.add_le_add b (c.trans (Nat.pow_le_pow_right a.le
    (by decide : 3000002 ≤ 3000008)))).trans ?_
  rw [← two_mul,pow_succ' u 3000008]
  exact Nat.mul_le_mul_right _ a

theorem leaf_cardinality (size : 2^y ≤ z^u)
    (scope : (x+u^3000009)*u < y) (cell : z ≤ 2^x*d) : 2^(u^3000009) < d := by
  by_contra! le
  have g := size.trans (Nat.pow_le_pow_left (cell.trans (Nat.mul_le_mul_left (2^x) le)) u)
  rw [← pow_add,← pow_mul] at g
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) scope).not_ge g

theorem tree_duration {a L : ℕ} (big : 6000001 ≤ t) (p : t^12 ≤ a)
    (q : 120000000*a ≤ L) :
    ((2^L+2^L)*(2^(t^8)+2^(t^8)) ≤ 2^(L+L)) ∧
    (2^L+2^L)*2^(t^8)*(2^(t^8)*2^(t^8))^(t^3) ≤ 2^(L+L) := by
  have tp : 0 < t := by omega
  have ap := (pow_pos tp 12).trans_le p
  have t₀ := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 12)).trans p
  have b := (Nat.pow_le_pow_right tp (by decide : 11 ≤ 12)).trans p
  have k : (t^8+t^8)*t^3 = 2*t^11 := by ring
  refine ⟨?_,?_⟩
  · rw [← two_mul,← two_mul,← pow_succ',← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← two_mul,← pow_succ',← pow_add,← pow_add,← pow_mul,← pow_add,k]
    exact Nat.pow_le_pow_right (by decide) (by omega)


theorem tree_accuracy {a : ℕ} (big : 6000001 ≤ t) (p : t^12 ≤ a) :
    ((((2^(t^8):ℕ):ℝ))*((2^(t^8):ℕ):ℝ))^(t^3) * wordEps (104*a) ≤ 1/2000 := by
  have tp : 0 < t := by omega
  have ap := (pow_pos tp 12).trans_le p
  have b := (Nat.pow_le_pow_right tp (by decide : 11 ≤ 12)).trans p
  have k : (t^8+t^8)*t^3 = 2*t^11 := by ring
  have h := wordEps_mul (le_refl (2^(2*t^11):ℕ)) (by omega : 2*t^11+11 ≤ 104*a)
  rw [← Nat.cast_mul,← Nat.cast_pow,← pow_add,← pow_mul,k]
  exact h.trans (by norm_num [wordEps])

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A separate large cell and a high precision approximation at each leaf. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
  {w h d M : ℕ}


variable {u t L a x y : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

omit [Nontrivial E] [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem shadow_leaf (ne : S.Nonempty) (cv : ∀ i ∈ b, Shadow P i S (1/2000) (2^x))
    (few : b.card ≤ 1) (size : 2^y ≤ S.card^u) (scope : (x+u^3000009)*u < y) :
    ∃ A ⊆ S, A.Nonempty ∧ Cluster P b A (1/2000+1/2000) ∧ 2^(u^3000009) < A.card := by
  obtain ⟨A,s,q⟩ := cluster_many ne cv
  have e : (2^x)^b.card ≤ 2^x := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < 2^x by positivity) few)
  exact ⟨A,s.1,s.2.1,q,leaf_cardinality size scope
    (s.2.2.trans (Nat.mul_le_mul_right _ e))⟩

set_option maxHeartbeats 600000 in
theorem gather_leaf (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t)
    (lo : t^13000000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (sm : δ ≤ wordEps (t^8)) (fine : 104*a+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower (u^3000001) 5) δ)
    (time : (2^L+2^L)*(2^(t^8)+2^(t^8)) ≤ l)
    (ne : S.Nonempty) (yes : S ⊆ C^(2^L)) (sep : UDSeparated S (invPower (u^3000001) 5))
    (cv : ∀ i ∈ b, Shadow P i S (1/2000) (2^x))
    (few : b.card ≤ 1) (size : 2^y ≤ S.card^u) (scope : (x+u^3000009)*u < y) :
    Gather P b C ((2^L+2^L)*2^(t^8)) (wordEps (104*a))
      (invPower (u^3000001) 5) (2^(u^3000007)) := by
  obtain ⟨V,d,v,c,f⟩ := shadow_leaf ne cv few size scope
  have tp : 0 < t := by omega
  have j₀ := (Nat.pow_le_pow_right tp (by decide : 4 ≤ 13000000)).trans lo
  have tu := (Nat.le_self_pow (by decide : 4 ≠ 0) t).trans j₀
  have top := (Nat.pow_le_pow_left hi 3000001).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 3000001 ≤ 13000000))
  have au := j₀.trans (Nat.le_self_pow (by decide : (3000001:ℕ) ≠ 0) _)
  have cut := (Nat.pow_le_pow_right tp (by decide : 16 ≤ 13000000)).trans lo
  obtain ⟨T,w,p,h⟩ := cluster_transfer act sub one sym big au top dim sm fine gap time
    v (d.trans yes) (fun _ i _ j => sep _ (d i) _ (d j)) c
  refine ⟨T,w,p,?_⟩
  by_contra! e
  exact f.not_ge (h.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _)).trans
    (restore_tree_pay (big.trans tu) j₀ cut dim)))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
