/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndJetSeparation
public import PowerGap.TightEndSlotTest

/-! Add a digit of length m. The quadratic remainder depends only on the sum of all the lengths used. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable [DecidableEq (Rot E)] {P : Finset (Rot E)}

variable {I : Type} {f : I → Rot E}

omit [DecidableEq (Rot E)] in
theorem digit_jet {i : Fin m} (u : ‖offset U‖ ≤ r) (v : RotJet V A s) :
    RotJet (U^(i:ℕ)*V) (((i:ℕ):ℝ) • offset U + A) (m*r+s) := by
  refine (((jet_letter u).pow i).mul v).extend (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le)
    ((norm_nonneg _).trans u)

theorem JetTable.step (a : JetTable f (P^n) H s δ)
    (one : 1 ∈ P) (mem : U ∈ P) (u : ‖offset U‖ ≤ r)
    (o : OutsideSpan H (offset U) ε)
    (room : δ+2*((m:ℝ)*r+s)^2 ≤ ε) :
    JetTable (fun p : Fin m × I => U^(p.1:ℕ) * f p.2)
      (P^(m+n)) (H ⊔ ℝ ∙ offset U) (m*r+s) δ := by
  constructor
  · rintro ⟨i,x⟩
    rw [pow_add]
    exact mul_mem_mul (pow_subset_pow_right one i.isLt.le (pow_mem_pow mem)) (a.mem x)
  · rintro ⟨i,x⟩
    obtain ⟨Y,hY,j⟩ := a.approx x
    exact ⟨_,Submodule.add_mem _ (Submodule.smul_mem _ (i.val:ℝ)
      (show offset U ∈ (H ⊔ ℝ ∙ offset U : Submodule ℝ (E →L[ℝ] E))
        from (show (ℝ ∙ offset U : Submodule ℝ (E →L[ℝ] E)) ≤ H ⊔ ℝ ∙ offset U from le_sup_right) (mem_span_singleton_self _)))
      ((show H ≤ H ⊔ ℝ ∙ offset U from le_sup_left) hY), digit_jet (i := i) u j⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ ne
  by_cases e : i = j
  · subst j
    exact (a.apart x y fun h => ne (by rw [h])).trans_le (rot_shift_le _ _ _)
  obtain ⟨Y,hY,c⟩ := a.approx x
  obtain ⟨Z,hZ,b⟩ := a.approx y
  exact (digit_jet (i := i) u c).apart (digit_jet (i := j) u b)
    (o.digit hY hZ fun h => e (Fin.ext h)) room

variable [FiniteDimensional ℝ E]

theorem digits_exists (one : 1 ∈ P) (en : 0 ≤ ε)
    (rich : ∀ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k →
      ∃ U ∈ P, ‖offset U‖ ≤ r ∧ OutsideSpan H (offset U) ε)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) (l : n ≤ k) :
    ∃ (A : Type) (_ : Fintype A) (f : A → Rot E) (H : Submodule ℝ (E →L[ℝ] E)),
      Fintype.card A = m^n ∧ finrank ℝ H ≤ n ∧ JetTable f (P^(n*m)) H ((n*m:ℕ)*r) δ := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,⊥,by simp,by simp,?_,?_,?_⟩
    · simp
    · intro _
      exact ⟨0,zero_mem _,by simpa using (jet_one (E := E))⟩
    · intro _ _ ne; exact (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    obtain ⟨A,fa,f,H,c,h,j⟩ := ih (by omega)
    obtain ⟨U,u,b,o⟩ := rich H (by omega)
    have t : δ+2*((n.succ*m:ℕ)*r)^2 ≤ ε := by
      refine le_trans ?_ room
      gcongr
    rw [Nat.succ_mul,Nat.add_comm,Nat.cast_add,add_mul] at t
    refine ⟨Fin m × A,inferInstance,fun p => U^(p.1:ℕ)*f p.2,_,?_,o.extend en h,?_⟩
    · rw [Fintype.card_prod,c,Fintype.card_fin,pow_succ']
    · rw [Nat.succ_mul,Nat.add_comm,Nat.cast_add,add_mul]
      exact j.step one u b o t

theorem tiny_span (one : 1 ∈ P) (dn : 0 ≤ δ)
    (cap : ∀ D ⊆ P^(k*m), (∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ‖op U - op V‖) →
      D.card < m^k)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) :
    ∃ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k ∧
      ∀ U ∈ P, ‖offset U‖ ≤ r → ∃ A ∈ H, ‖offset U - A‖ ≤ ε := by
  by_contra! bad
  have en : 0 ≤ ε := le_trans (by positivity) room
  obtain ⟨A,fa,g,H,c,_,j⟩ := digits_exists one en bad rn room le_rfl
  have co : (univ.image g).card = m^k := by
    rw [card_image_of_injOn,card_univ,c]
    intro i _ l _ e
    by_contra ne
    have p := j.apart i l ne
    rw [e,sub_self,norm_zero] at p
    exact dn.not_gt p
  refine co.not_lt (cap _ (image_subset_iff.mpr fun i _ => j.mem i) ?_)
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨l,_,rfl⟩ := mem_image.mp hy
  exact j.apart i l fun e => ne (congrArg _ e)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A coefficient of the conjugation action is quadratic in the entries of the rotation. Squaring the distance to a subspace costs degree four. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

theorem adj_coefficient (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    PolyTest 2 (dR E ^ 3) (fun U : Rot E => ⟪adRot U X,Y⟫) := by
  let b := stdOrthonormalBasis ℝ E
  have m := (test_op.mul (MatrixTest.fixed ((mat_op X).trans x))).mul test_op.adj
  have a (i) : ‖mat Y (b i)‖ ≤ 1 := ((mat Y).le_opNorm _).trans (by
    rw [b.orthonormal.norm_eq_one,mul_one]
    exact (mat_op Y).trans y)
  have h := poly_sum (I := Fin (finrank ℝ E)) univ fun i _ =>
    m (b i) (mat Y (b i)) (b.orthonormal.norm_eq_one i).le (a i)
  have u (U : Rot E) : mat (adRot U X) =
      op U * mat X * adjoint (op U) := by
    rw [adj_op_inv]
    exact mat_act U X
  simp_rw [pair_inner b,u]
  simp only [card_univ,Fintype.card_fin] at h
  exact h.weaken le_rfl (by unfold dR; exact le_of_eq (by ring))

theorem adj_coefficient_rev (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    PolyTest 2 (dR E ^ 3) (fun U : Rot E => ⟪adRot U⁻¹ X,Y⟫) := by
  have e (U : Rot E) : ⟪adRot U⁻¹ X,Y⟫ = ⟪adRot U Y,X⟫ := by
    rw [map_inv,← (adRot U).inner_map_map,real_inner_comm]
    change ⟪_,adRot U ((adRot U).symm X)⟫ = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  simp_rw [e]
  exact adj_coefficient y x

theorem project_norm_formula {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Submodule ℝ F) (v : F) :
    ‖S.starProjection v‖^2 =
      ∑ i, ⟪v,((stdOrthonormalBasis ℝ S) i : F)⟫^2 := by
  let b := stdOrthonormalBasis ℝ S
  change ‖S.orthogonalProjectionOnto v‖^2 = _
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i),← sq,real_inner_comm]
  change ⟪S.starProjection v,(b i : F)⟫^2 = _
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (b i).prop]

theorem polynomial_projection (T : Submodule ℝ (E ⊗[ℝ] E)) (x : ‖X‖ ≤ 1) :
    PolyTest 4 (dR T * dR E^6)
      (fun U : Rot E => ‖T.starProjection (adRot U⁻¹ X)‖^2) := by
  let b := stdOrthonormalBasis ℝ T
  have p (i) := adj_coefficient_rev x
    (show ‖(b i : E ⊗[ℝ] E)‖ ≤ 1 from (b.orthonormal.norm_eq_one i).le)
  have h := poly_sum (I := Fin (finrank ℝ T)) univ fun i _ => (p i).mul (p i)
  simp_rw [project_norm_formula T,sq]
  simp only [card_univ,Fintype.card_fin,← pow_add] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Mean square left outside a subspace by the orbit of a displacement. Fourth moments allow a different admissible rotation before sampling. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

def residualAd (law : Law E) (T : Submodule ℝ (E ⊗[ℝ] E)) (X : E ⊗[ℝ] E) : ℝ :=
  law.mean (fun U => ‖Tᗮ.starProjection (adRot U⁻¹ X)‖^2)

omit [FiniteDimensional ℝ E] in
theorem Admissible.product {W : Rot E} (u : Admissible Q J K V)
    (v : Admissible Q J K W) : Admissible Q J K (V*W) := by
  constructor
  · rw [map_mul,← mul_assoc,u.left,mul_assoc,v.left,mul_assoc]
  · rw [map_mul,← mul_assoc,u.right,mul_assoc,v.right,mul_assoc]
  intro x h
  change V (W x) = x
  rw [v.fix x h,u.fix x h]

omit [FiniteDimensional ℝ E] in
theorem Admissible.inverse (u : Admissible Q J K V) : Admissible Q J K V⁻¹ := by
  have f (A : E →L[ℝ] E) (h : A * op V = op V * A) : A * op V⁻¹ = op V⁻¹ * A := by
    have e := congrArg (fun X => op V⁻¹ * X * op V⁻¹) h.symm
    simp only [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at e
    simpa only [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] using e
  refine ⟨f J u.left,f K u.right,fun x hx => ?_⟩
  change V.symm x = x
  exact V.symm_apply_eq.mpr (u.fix x hx).symm

theorem residual_rotate (lawtest : MomentLaw law t Q J K)
    (ord : 4 ≤ momentOrder t (finrank ℝ E)) (x : ‖X‖ ≤ 1) (v : Admissible Q J K V)
    (T : Submodule ℝ (E ⊗[ℝ] E)) :
    residualAd law T (adRot V X) ≤ residualAd law T X +
      (dR Tᗮ*dR E^6)*(tower t 493810)⁻¹ := by
  have h := (abs_le.mp (lawtest.poly v.inverse ord (polynomial_projection Tᗮ x))).2
  change law.mean (fun U => ‖Tᗮ.starProjection (adRot (V⁻¹ * U)⁻¹ X)‖^2)
    - residualAd law T X ≤ _ at h
  simp only [mul_inv_rev,inv_inv,map_mul] at h
  exact (sub_le_iff_le_add'.mp h)

theorem residual_sub (law : Law E) (T : Submodule ℝ (E ⊗[ℝ] E))
    (X Y : E ⊗[ℝ] E) :
    residualAd law T (X-Y) ≤ 2*residualAd law T X + 2*residualAd law T Y := by
  unfold residualAd Law.mean
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  simp only [smul_eq_mul,map_sub]
  have h (x y : E ⊗[ℝ] E) : ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    linarith only [sq_nonneg (‖x‖-‖y‖)]
  refine (mul_le_mul_of_nonneg_left (h _ _) (law.pos i hi)).trans_eq ?_
  ring

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Reflections negating field lines are admissible. Reflecting in the line of a difference exchanges two orthogonal unit vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

def negateOn (P : Submodule ℝ E) : Rot E := Pᗮ.reflection

theorem negateOn_fix (v : x ∈ Pᗮ) : negateOn P x = x :=
  reflection_mem_subspace_eq_self v

theorem negateOn_flip (v : x ∈ P) : negateOn P x = -x :=
  reflection_mem_subspace_orthogonalComplement_eq_neg (by rwa [orthogonal_orthogonal])

theorem negateOn_inv (P : Submodule ℝ E) : (negateOn P)⁻¹ = negateOn P :=
  reflection_inv

theorem negateOn_skew (a : adjoint A = -A) (h : ∀ z ∈ P, A z ∈ P) :
    A * op (negateOn P) = op (negateOn P) * A := by
  ext z
  change A (negateOn P z) = negateOn P (A z)
  rw [← starProjection_add_starProjection_orthogonal (K := P) z]
  have u := P.starProjection_apply_mem z
  have v := Pᗮ.starProjection_apply_mem z
  rw [map_add,negateOn_flip u,negateOn_fix v,map_add,map_neg,map_add A,
    map_add,negateOn_flip (h _ u),negateOn_fix (skew_preserves_orthogonal a h v)]

theorem field_sign (s : ScalarList J K) (free : fieldLine J K x ≤ Qᗮ) :
    Admissible Q J K (negateOn (fieldLine J K x)) := by
  obtain ⟨a,b,_⟩ := field_skew s
  obtain ⟨u,v⟩ := field_stable s x
  exact ⟨negateOn_skew a u,negateOn_skew b v,fun _ h => negateOn_fix (perp_symmetry free h)⟩

theorem field_skew_entry_zero (a : adjoint A = -A) (x : E) : ⟪A x,x⟫ = 0 := by
  have h := A.adjoint_inner_left x x
  rw [a,neg_apply,inner_neg_left,real_inner_comm x (A x)] at h
  rw [real_inner_comm]
  linarith

theorem field_swap_perp (s : ScalarList J K) (e : ‖x‖ = ‖y‖)
    (h : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    x+y ∈ (fieldLine J K (x-y))ᗮ := by
  apply perp_symmetry (Q := ℝ ∙ (x+y)) _ (mem_span_singleton_self _)
  rw [fieldLine_le]
  have b (u : E) : u ∈ (ℝ ∙ (x+y) : Submodule ℝ E)ᗮ ↔ ⟪u,x+y⟫ = 0 := by
    rw [mem_orthogonal_singleton_iff_inner_left]
  have m {D : E →L[ℝ] E} (a : adjoint D = -D) (v : D x ∈ fieldLine J K x)
      (w : D y ∈ fieldLine J K y) : D (x-y) ∈ (ℝ ∙ (x+y) : Submodule ℝ E)ᗮ := by
    rw [b,map_sub,inner_sub_left,inner_add_right,inner_add_right,
      field_skew_entry_zero a,field_skew_entry_zero a,
      (mem_orthogonal' _ _).mp (h v) _ (fieldLine_self _ _ _),
      (mem_orthogonal' _ _).mp (perp_symmetry h w) _ (fieldLine_self _ _ _)]
    ring
  obtain ⟨j,k,p,_⟩ := field_skew s
  obtain ⟨_,a,c,d⟩ := (fieldLine_le (J := J) (K := K) (x := x)).mp le_rfl
  obtain ⟨_,f,i,l⟩ := (fieldLine_le (J := J) (K := K) (x := y)).mp le_rfl
  refine ⟨?_,m j a f,m k c i,m p d l⟩
  rw [b,inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm x y,e]
  ring

theorem field_swap (s : ScalarList J K) (e : ‖x‖ = ‖y‖)
    (h : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    negateOn (fieldLine J K (x-y)) x = y := by
  have a := negateOn_fix (field_swap_perp s e h)
  have b := negateOn_flip (fieldLine_self J K (x-y))
  rw [map_add] at a
  rw [map_sub] at b
  generalize negateOn (fieldLine J K (x-y)) x = u at *
  generalize negateOn (fieldLine J K (x-y)) y = v at *
  have r : u + u = y + y := by
    calc
      _ = (u+v)+(u-v) := by abel
      _ = _ := by rw [a,b]; abel
  exact smul_right_injective E (two_ne_zero' ℝ) (show (2:ℝ) • u = 2 • y by rw [two_smul,two_smul,r])

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Choose orthogonal field lines one at a time. Each new line costs at most four real dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

theorem perp_unit (r : finrank ℝ P < finrank ℝ E) :
    ∃ x ∈ Pᗮ, ‖x‖ = 1 := by
  have w := P.finrank_add_finrank_orthogonal
  let i : Fin (finrank ℝ Pᗮ) := ⟨0,by omega⟩
  let b := stdOrthonormalBasis ℝ Pᗮ
  exact ⟨b i,(b i).prop,b.orthonormal.norm_eq_one i⟩

theorem many_lines {I : Type} (s : ScalarList J K) (F : Finset I)
    (dim : finrank ℝ P + 4*F.card ≤ finrank ℝ E) :
    ∃ f : I → E, (∀ i ∈ F, f i ∈ Pᗮ ∧ ‖f i‖ = 1) ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → fieldLine J K (f i) ≤ (fieldLine J K (f j))ᗮ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | insert i F hi ih =>
    rw [card_insert_of_notMem hi] at dim
    obtain ⟨f,h,g⟩ := ih (by omega)
    let W := F.sup fun j => fieldLine J K (f j)
    have r : finrank ℝ W ≤ F.card*4 :=
      rank_sup_bound F _ 4 (fun j => line_rank_le _ _ (f j))
    have a := add_rank_bound P W
    obtain ⟨v,hv,n⟩ := perp_unit (P := P ⊔ W) (by omega)
    have p : v ∈ Pᗮ := orthogonal_le (show P ≤ P ⊔ W from le_sup_left) hv
    have u (j) (l : j ∈ F) : fieldLine J K v ≤ (fieldLine J K (f j))ᗮ := by
      have d : fieldLine J K (f j) ≤ W :=
        Finset.le_sup (f := fun k => fieldLine J K (f k)) l
      exact field_orthogonal s (orthogonal_le (le_trans d le_sup_right) hv)
    let y := Function.update f i v
    have e : y i = v := Function.update_self _ _ _
    have m (j) (l : j ∈ F) : y j = f j :=
      Function.update_of_ne (fun a : j = i => hi (a ▸ l)) _ _
    refine ⟨y,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h'
      · rw [e]; exact ⟨p,n⟩
      rw [m j h']; exact h j h'
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
    · exact (ne rfl).elim
    · rw [e,m k hk']; exact u k hk'
    · rw [m j hj',e]; exact perp_symmetry (u j hj')
    rw [m j hj',m k hk']
    exact g j hj' k hk' ne

structure LinePair (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (x y : E) : Prop where
  left : ‖x‖ = 1
  right : ‖y‖ = 1
  first : fieldLine J K x ≤ Qᗮ
  second : fieldLine J K y ≤ Qᗮ
  apart : fieldLine J K x ≤ (fieldLine J K y)ᗮ

theorem LinePair.move (a : LinePair J K Q x y) (s : ScalarList J K)
    {w : E} (b : LinePair J K Q z w)
    (zx : fieldLine J K z ≤ (fieldLine J K x)ᗮ)
    (zy : fieldLine J K z ≤ (fieldLine J K y)ᗮ)
    (wy : fieldLine J K w ≤ (fieldLine J K y)ᗮ) :
    ∃ V, Admissible Q J K V ∧ V x = z ∧ V y = w := by
  have u := field_sign s (field_sub a.first b.first)
  have v := field_sign s (field_sub a.second b.second)
  refine ⟨_,v.product u,?_,?_⟩
  · change negateOn _ (negateOn _ x) = z
    rw [field_swap s (a.left.trans b.left.symm) (perp_symmetry zx)]
    have h := field_sub (perp_symmetry zy) (perp_symmetry b.apart)
    exact negateOn_fix (perp_symmetry h (fieldLine_self _ _ _))
  change negateOn _ (negateOn _ y) = w
  have h := field_sub a.apart zy
  rw [negateOn_fix (perp_symmetry h (fieldLine_self _ _ _)),
    field_swap s (a.right.trans b.right.symm) (perp_symmetry wy)]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Two disjoint rows of orthogonal lines give a square array of images of a prescribed ordered pair. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {n : ℕ}

def GridSlots (J K : E →L[ℝ] E) (x y : E) (g : (Fin n × Fin n) → Rot E) :=
  (∀ p q, p.1 ≠ q.1 → fieldLine J K (g p x) ≤ (fieldLine J K (g q x))ᗮ) ∧
  (∀ p q, p.2 ≠ q.2 → fieldLine J K (g p y) ≤ (fieldLine J K (g q y))ᗮ) ∧
  (∀ p q, fieldLine J K (g p x) ≤ (fieldLine J K (g q y))ᗮ)

theorem LinePair.grid (a : LinePair J K Q x y) (s : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E) :
    ∃ g : (Fin n × Fin n) → Rot E, (∀ p, Admissible Q J K (g p)) ∧
      GridSlots J K x y g := by
  let S := forbidden J K Q
  let R := fieldLine J K x ⊔ fieldLine J K y
  let F := (univ : Finset (Fin n ⊕ Fin n))
  have r : finrank ℝ (S ⊔ R : Submodule ℝ E) + 4*F.card ≤ finrank ℝ E := by
    have b : finrank ℝ R ≤ 8 := (add_rank_bound _ _).trans
      (Nat.add_le_add (line_rank_le _ _ _) (line_rank_le _ _ _))
    have c : finrank ℝ S ≤ 4 * finrank ℝ Q := forbidden_rank _ _ _
    have := add_rank_bound S R
    rw [show F=univ from rfl,card_univ,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨v,h,o⟩ := many_lines s F r
  have u (i) := h i (mem_univ _)
  have free (i) : fieldLine J K (v i) ≤ Qᗮ :=
    field_free s (orthogonal_le (show S ≤ S ⊔ R from le_sup_left) (u i).1)
  have vx (i) : fieldLine J K (v i) ≤ (fieldLine J K x)ᗮ :=
    field_orthogonal s (orthogonal_le
      (show fieldLine J K x ≤ S ⊔ R from le_trans le_sup_left le_sup_right) (u i).1)
  have vy (i) : fieldLine J K (v i) ≤ (fieldLine J K y)ᗮ :=
    field_orthogonal s (orthogonal_le
      (show fieldLine J K y ≤ S ⊔ R from le_trans le_sup_right le_sup_right) (u i).1)
  have ort (i j) := o i (mem_univ _) j (mem_univ _)
  have m (p : Fin n × Fin n) : ∃ U, Admissible Q J K U ∧
      U x = v (.inl p.1) ∧ U y = v (.inr p.2) :=
    a.move s ⟨(u _).2,(u _).2,free _,free _,ort _ _ (by simp)⟩ (vx _) (vy _) (vy _)
  choose g w b c using m
  refine ⟨g,w,?_,?_,?_⟩
  · intro p q ne
    rw [b,b]; exact ort _ _ (by simpa)
  · intro p q ne
    rw [c,c]; exact ort _ _ (by simpa)
  intro p q
  rw [b,c]; exact ort _ _ (by simp)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Two sign differences extract the two off-diagonal rectangles. The computation needs only the action on pure tensors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {X Y : E ⊗[ℝ] E} {r s : ℝ}

def crossSlots (P Q : Submodule ℝ E) (X : E ⊗[ℝ] E) :=
  (X - adRot (negateOn P) X) -
    adRot (negateOn Q) (X - adRot (negateOn P) X)

theorem ad_pure (U : Rot E) (x y : E) :
    adRot U (x ⊗ₜ[ℝ] y) = U x ⊗ₜ[ℝ] U y := rfl

theorem negate_difference (P : Submodule ℝ E) (x : E) : x - negateOn P x ∈ P := by
  rw [negateOn,reflection_apply,starProjection_orthogonal,sub_apply,id_apply,
    two_smul,show x - ((x - P.starProjection x + (x - P.starProjection x)) - x) =
      P.starProjection x + P.starProjection x by abel]
  exact P.add_mem (P.starProjection_apply_mem _) (P.starProjection_apply_mem _)

theorem cross_pure (o : P ≤ Qᗮ) (x y : E) :
    crossSlots P Q (x ⊗ₜ[ℝ] y) =
      (x - negateOn P x) ⊗ₜ[ℝ] (y - negateOn Q y) +
      (x - negateOn Q x) ⊗ₜ[ℝ] (y - negateOn P y) := by
  have h : x ⊗ₜ[ℝ] y - negateOn P x ⊗ₜ[ℝ] negateOn P y =
      (x - negateOn P x) ⊗ₜ[ℝ] y +
      negateOn P x ⊗ₜ[ℝ] (y - negateOn P y) := by
    rw [sub_tmul,tmul_sub]; abel
  have w : negateOn P x - negateOn Q (negateOn P x) = x - negateOn Q x := by
    have a := negateOn_fix (o (negate_difference P x))
    rw [map_sub] at a
    calc
      _ = negateOn P x - negateOn Q x + (negateOn Q x - negateOn Q (negateOn P x)) := by abel
      _ = _ := by rw [a]; abel
  rw [crossSlots,ad_pure,h,map_add,ad_pure,ad_pure,
    negateOn_fix (o (negate_difference P x)),negateOn_fix (o (negate_difference P y)),
    ← w,tmul_sub (x - negateOn P x),sub_tmul (negateOn P x)]
  abel

theorem cross_entry (o : P ≤ Qᗮ) (a : x ∈ P) (b : y ∈ Q) (X : E ⊗[ℝ] E) :
    ⟪crossSlots P Q X,y ⊗ₜ[ℝ] x⟫ = 4*⟪X,y ⊗ₜ[ℝ] x⟫ := by
  have m (D : Submodule ℝ E) (v : adRot (negateOn D) (y ⊗ₜ[ℝ] x) = -(y ⊗ₜ[ℝ] x))
      (Z : E ⊗[ℝ] E) :
      ⟪adRot (negateOn D) Z,y ⊗ₜ[ℝ] x⟫ = -⟪Z,y ⊗ₜ[ℝ] x⟫ := by
    have h := (adRot (negateOn D)).inner_map_map Z (y ⊗ₜ[ℝ] x)
    rw [v,inner_neg_right] at h
    linarith
  have p := m P (by rw [ad_pure,negateOn_fix (perp_symmetry o b),negateOn_flip a,tmul_neg])
  have q := m Q (by rw [ad_pure,negateOn_flip b,negateOn_fix (o a),neg_tmul])
  rw [crossSlots,inner_sub_left,q,inner_sub_left,p]
  ring

theorem cross_character (o : P ≤ Qᗮ)
    (a : ∀ x ∈ P, V (U x) = r • U x) (b : ∀ y ∈ Q, V (U y) = s • U y)
    (X : E ⊗[ℝ] E) :
    adRot V (adRot U (crossSlots P Q X)) = (r*s) • adRot U (crossSlots P Q X) := by
  induction X using TensorProduct.inductionOn with
  | tmul x y =>
    rw [cross_pure o,map_add,ad_pure,ad_pure,map_add,ad_pure,ad_pure,
      a _ (negate_difference P x),a _ (negate_difference P y),
      b _ (negate_difference Q x),b _ (negate_difference Q y),
      smul_tmul_smul,smul_tmul_smul,mul_comm s r,
      smul_add]
  | add x y hx hy =>
    have e : crossSlots P Q (x+y) = crossSlots P Q x + crossSlots P Q y := by
      unfold crossSlots
      simp only [map_add,map_sub]; abel
    rw [e,map_add,map_add,hx,hy,smul_add]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! An orthogonal family of equal norms cannot lie close in mean square to a smaller space of half the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Fintype I] {f : I → E ⊗[ℝ] E}

theorem project_bessel {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {g : I → F} (S : Submodule ℝ F)
    (n : ∀ i, ‖g i‖ = r) (ort : ∀ i j, i ≠ j → ⟪g i,g j⟫ = 0) :
    (∑ i, ‖S.starProjection (g i)‖^2) ≤ dR S * r^2 := by
  by_cases z : r = 0
  · have h (i) : g i = 0 := norm_eq_zero.mp ((n i).trans z)
    simp [h,z]
  let u := fun i => r⁻¹ • g i
  have on : Orthonormal ℝ u := by
    constructor
    · intro i
      have p : 0 ≤ r := (norm_nonneg _).trans_eq (n i)
      rw [show u i = r⁻¹ • g i from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p),n i,
        inv_mul_cancel₀ z]
    intro i j ne
    rw [show u i = r⁻¹ • g i from rfl,show u j = r⁻¹ • g j from rfl,real_inner_smul_left,
      real_inner_smul_right,ort i j ne,mul_zero,mul_zero]
  have b (x : F) (h : ‖x‖ = 1) : ∑ i, ⟪g i,x⟫^2 ≤ r^2 := by
    have p := mul_le_mul_of_nonneg_left (on.sum_inner_products_le (s := univ) x) (sq_nonneg r)
    rw [h,one_pow,mul_one,mul_sum] at p
    refine le_trans ?_ p
    refine sum_le_sum fun i _ => le_of_eq ?_
    rw [Real.norm_eq_abs,sq_abs,← mul_pow,← real_inner_smul_left,
      show r • u i = g i by exact smul_inv_smul₀ z _]
  simp_rw [project_norm_formula S]
  rw [sum_comm]
  have s := sum_le_sum (s := univ) fun i _ =>
    b ((stdOrthonormalBasis ℝ S) i) ((stdOrthonormalBasis ℝ S).orthonormal.norm_eq_one i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,dR] using s

theorem residual_balance (law : Law E) (T : Submodule ℝ (E ⊗[ℝ] E)) (X : E ⊗[ℝ] E) :
    residualAd law T X +
      law.mean (fun U => ‖T.starProjection (adRot U⁻¹ X)‖^2) = ‖X‖^2 := by
  rw [residualAd,add_comm,← Law.mean_add]
  simp_rw [← norm_sq_eq_add_norm_sq_starProjection,LinearIsometryEquiv.norm_map,Law.mean_const]

theorem residual_bessel (n : ∀ i, ‖f i‖ = r) (ort : ∀ i j, i ≠ j → ⟪f i,f j⟫ = 0)
    (bound : ∀ i, residualAd law T (f i) ≤ ε)
    (dim : 2 * finrank ℝ T < Fintype.card I) :
    r^2 ≤ 2 * ε := by
  let g := fun i (U : Rot E) => ‖T.starProjection (adRot U⁻¹ (f i))‖^2
  have h (i) : r^2 - ε ≤ law.mean (g i) := by
    have p := residual_balance law T (f i)
    rw [n i] at p
    exact sub_le_iff_le_add'.mpr (p.ge.trans (add_le_add (bound i) le_rfl))
  have e : ∑ i, law.mean (g i) ≤ dR T * r^2 := by
    rw [← expect_sum]
    apply Law.mean_le
    intro U
    exact project_bessel (g := fun i => adRot U⁻¹ (f i)) T
      (fun i => (LinearIsometryEquiv.norm_map _ _).trans (n i))
      (fun i j ne => ((adRot U⁻¹).inner_map_map _ _).trans (ort i j ne))
  have p := (sum_le_sum (s := univ) fun i _ => h i).trans e
  rw [sum_const,card_univ,nsmul_eq_mul] at p
  have c : 2 * dR T < Fintype.card I := by unfold dR; exact_mod_cast dim
  have pos : 0 < (Fintype.card I:ℝ) := (by unfold dR; positivity : 0 ≤ 2*dR T).trans_lt c
  apply le_of_mul_le_mul_left _ pos
  linarith only [p,mul_le_mul_of_nonneg_right c.le (sq_nonneg r)]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The rectangular components on different pairs are orthogonal by an independent sign change on a line appearing exactly once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {X Y : E ⊗[ℝ] E} {r s : ℝ}

theorem sign_even (o : fieldLine J K (U x) ≤ Pᗮ) (a : Admissible Q J K U)
    (v : E) (h : v ∈ fieldLine J K x) : negateOn P (U v) = (1:ℝ) • U v := by
  rw [one_smul]
  exact negateOn_fix (o (fieldLine_map a.left a.right x v h))

theorem sign_odd (a : Admissible Q J K U)
    (v : E) (h : v ∈ fieldLine J K x) :
    negateOn (fieldLine J K (U x)) (U v) = (-1:ℝ) • U v := by
  rw [neg_one_smul]
  exact negateOn_flip (fieldLine_map a.left a.right x v h)

theorem pair_antisymmetry (U : Rot E)
    (a : adRot U X = ((-1:ℝ)*1) • X) (b : adRot U Y = ((1:ℝ)*1) • Y) : ⟪X,Y⟫ = 0 := by
  have w := (adRot U).inner_map_map X Y
  simp only [a,b,mul_one,neg_one_smul,one_smul,inner_neg_left] at w
  linarith

variable {n : ℕ} {g : (Fin n × Fin n) → Rot E}

theorem GridSlots.orthogonal (a : LinePair J K Q x y)
    (w : ∀ p, Admissible Q J K (g p)) (v : GridSlots J K x y g)
    (X : E ⊗[ℝ] E) (p q : Fin n × Fin n) (ne : p ≠ q) :
    ⟪adRot (g p) (crossSlots (fieldLine J K x) (fieldLine J K y) X),
      adRot (g q) (crossSlots (fieldLine J K x) (fieldLine J K y) X)⟫ = 0 := by
  by_cases h : p.1 ≠ q.1
  · have b := cross_character a.apart (sign_odd (w p))
      (sign_even (perp_symmetry (v.2.2 p p)) (w p)) X
    exact pair_antisymmetry _ b (cross_character a.apart
      (sign_even (perp_symmetry (v.1 p q h)) (w q))
      (sign_even (perp_symmetry (v.2.2 p q)) (w q)) X)
  have e : p.2 ≠ q.2 := fun m => ne (Prod.ext (not_not.mp h) m)
  have b := cross_character a.apart (sign_even (v.2.2 p p) (w p)) (sign_odd (w p)) X
  rw [mul_comm (1:ℝ)] at b
  exact pair_antisymmetry _ b (cross_character a.apart (sign_even (v.2.2 q p) (w q))
    (sign_even (perp_symmetry (v.2.1 p q e)) (w q)) X)

variable {R : Submodule ℝ (E ⊗[ℝ] E)} {law : Law E}

theorem LinePair.small_cross (a : LinePair J K Q x y)
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E)
    (small : 2*finrank ℝ R < n^2)
    (res : ∀ V, Admissible Q J K V → residualAd law R (adRot V X) ≤ r) :
    ⟪mat X x,y⟫^2 ≤ 2*r := by
  obtain ⟨g,m,w⟩ := a.grid units dim
  let P := fieldLine J K x
  let S := fieldLine J K y
  let Z := crossSlots P S X
  have h (p) : residualAd law R (adRot (g p) Z) ≤ 16*r := by
    have e (V W : Rot E) (v : Admissible Q J K V)
        (b : Admissible Q J K W) :
        residualAd law R (adRot V (X-adRot W X)) ≤ 4*r := by
      rw [map_sub]
      have c : adRot V (adRot W X) = adRot (V*W) X := by rw [map_mul]; rfl
      rw [c]
      linarith only [residual_sub law R (adRot V X) (adRot (V*W) X),
        res V v,res _ (v.product b)]
    unfold Z crossSlots
    rw [map_sub]
    have c (Y : E ⊗[ℝ] E) : adRot (g p) (adRot (negateOn S) Y) =
        adRot (g p * negateOn S) Y := by rw [map_mul]; rfl
    rw [c]
    refine (residual_sub _ _ _ _).trans ?_
    have v := field_sign units a.first
    have b := (m p).product (field_sign units a.second)
    linarith only [e _ _ (m p) v,e _ _ b v]
  have b := residual_bessel (f := fun p => adRot (g p) Z)
    (fun p => (adRot _).norm_map _) (w.orthogonal a m X) h (by
      rw [Fintype.card_prod,Fintype.card_fin,← sq]; exact small)
  have v : |⟪Z,y ⊗ₜ[ℝ] x⟫| ≤ ‖Z‖ :=
    inner_estimate Z (show ‖y ⊗ₜ[ℝ] x‖ ≤ 1 from by rw [norm_tmul,a.left,a.right,mul_one])
  have c := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs,cross_entry a.apart (fieldLine_self _ _ _) (fieldLine_self _ _ _)] at c
  rw [mat_inner]
  linarith only [b,c]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! For a fixed real unit column, only its own field line and the exceptional space have to be recorded. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {X Y : E ⊗[ℝ] E} {r s : ℝ}

omit [FiniteDimensional ℝ E] in
theorem unit_detect {w : E} (p : 0 ≤ r) (m : w ∈ P)
    (h : ∀ y ∈ P, ‖y‖ = 1 → |⟪w,y⟫| ≤ r) : ‖w‖ ≤ r := by
  by_cases z : w = 0
  · rwa [z,norm_zero]
  have d := norm_pos_iff.mpr z
  have y : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.le),inv_mul_cancel₀ d.ne']
  have b := h _ (P.smul_mem _ m) y
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ d.ne',
    abs_of_pos d] at b
  exact b

def OnPairs (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (A : E →L[ℝ] E) (r : ℝ) :=
  ∀ x y, LinePair J K Q x y → |⟪A x,y⟫| ≤ r

theorem OnPairs.column (p : 0 ≤ r) (h : OnPairs J K Q A r) (s : ScalarList J K)
    (a : x ∈ (forbidden J K Q)ᗮ) (n : ‖x‖ = 1) :
    ‖A x‖ ≤ ‖(forbidden J K Q ⊔ fieldLine J K x : Submodule ℝ E).starProjection (A x)‖ + r := by
  let B := forbidden J K Q
  let L := fieldLine J K x
  let S := B ⊔ L
  have m : ‖Sᗮ.starProjection (A x)‖ ≤ r := by
    refine unit_detect p (Sᗮ.starProjection_apply_mem _) ?_
    intro y v w
    have u : y ∈ Bᗮ := orthogonal_le (show B ≤ S from le_sup_left) v
    have b : y ∈ Lᗮ := orthogonal_le (show L ≤ S from le_sup_right) v
    rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr v]
    exact h x y ⟨n,w,field_free s a,field_free s u,perp_symmetry (field_orthogonal s b)⟩
  have e := (norm_add_le (S.starProjection (A x)) (Sᗮ.starProjection (A x))).trans
    (add_le_add le_rfl m)
  rw [starProjection_add_starProjection_orthogonal] at e
  exact e

omit [FiniteDimensional ℝ E] in
theorem OnPairs.perturb {B : E →L[ℝ] E}
    (a : OnPairs J K Q A r) (b : ‖B-A‖ ≤ s) :
    OnPairs J K Q B (r+s) := by
  intro x y h
  have v : |⟪(B-A) x,y⟫| ≤ s :=
    (inner_estimate _ h.right.le).trans (((B-A).le_opNorm _).trans
      (by rw [h.left,mul_one]; exact b))
  rw [sub_apply,inner_sub_left] at v
  exact (abs_sub_abs_le_abs_sub _ _).trans v |> fun d => by linarith only [d,a x y h]

omit [FiniteDimensional ℝ E] in
theorem relative_norm (U V : Rot E) : ‖offset (U⁻¹*V)‖ = ‖op V-op U‖ := by
  have e : offset (U⁻¹*V) = op (U⁻¹*V) - op (U⁻¹*U) := by
    rw [offset,inv_mul_cancel,map_one]
  rw [e]
  exact le_antisymm (by
    simpa only [mul_inv_cancel_left] using rot_shift_le U (U⁻¹*V) (U⁻¹*U))
    (rot_shift_le U⁻¹ V U)

omit [FiniteDimensional ℝ E] in
theorem OnPairs.unbase (a : OnPairs J K Q (offset (U⁻¹*V)) (r * ‖offset (U⁻¹*V)‖))
    (v : ‖offset U‖ ≤ r) :
    OnPairs J K Q (op V-op U) (2*r*‖op V-op U‖) := by
  rw [← relative_norm,two_mul,add_mul]
  refine a.perturb ?_
  have e : op V - op U - offset (U⁻¹*V) = offset U * offset (U⁻¹*V) := by
    rw [offset,offset,sub_mul,one_mul,mul_sub,mul_one,← map_mul,mul_inv_cancel_left]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
