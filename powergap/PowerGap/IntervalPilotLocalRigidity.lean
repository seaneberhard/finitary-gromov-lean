/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotFieldReflection
public import PowerGap.PilotPrelude

/-! Choose orthogonal field lines one at a time. Each new line costs at most four real dimensions. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Two disjoint rows of orthogonal lines give a square array of images of a prescribed ordered pair. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Two sign differences extract the two off-diagonal rectangles. The computation needs only the action on pure tensors. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An orthogonal family of equal norms cannot lie close in mean square to a smaller space of half the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The rectangular components on different pairs are orthogonal by an independent sign change on a line appearing exactly once. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! For a fixed real unit column, only its own field line and the exceptional space have to be recorded. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A record of the exceptional columns and the short list of coordinates required on each remaining column. -/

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

variable {r s : ℝ} {B : E →L[ℝ] E}

def columnSpace (J K : E →L[ℝ] E) (P : Submodule ℝ E) (i : Fin (finrank ℝ Pᗮ)) :=
  P ⊔ fieldLine J K ((stdOrthonormalBasis ℝ Pᗮ) i)

abbrev ColumnRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) :=
  (Fin (finrank ℝ P) → E) × ((i : Fin (finrank ℝ Pᗮ)) → columnSpace J K P i)

def columnRecord (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    ColumnRecord J K P :=
  (fun i => A ((stdOrthonormalBasis ℝ P) i),fun i =>
    (columnSpace J K P i).orthogonalProjectionOnto (A ((stdOrthonormalBasis ℝ Pᗮ) i)))

theorem record_difference (J K : E →L[ℝ] E) (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    columnRecord J K P (A-B) = columnRecord J K P A - columnRecord J K P B := by
  apply Prod.ext
  · rfl
  funext i
  exact map_sub (columnSpace J K P i).orthogonalProjectionOnto _ _

theorem record_small (J K : E →L[ℝ] E) (P : Submodule ℝ E) (U : Rot E) :
    ‖columnRecord J K P (op U)‖ ≤ 1 := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact (U.norm_map _).le.trans ((stdOrthonormalBasis ℝ P).orthonormal.norm_eq_one i).le
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply ((columnSpace J K P i).orthogonalProjectionOnto.le_opNorm
    (U ((stdOrthonormalBasis ℝ Pᗮ) i))).trans
  rw [U.norm_map,norm_coe,(stdOrthonormalBasis ℝ Pᗮ).orthonormal.norm_eq_one,mul_one]
  exact (columnSpace J K P i).orthogonalProjectionOnto_norm_le

theorem column_rank (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    finrank ℝ (ColumnRecord J K P) ≤ (2*finrank ℝ P + 4)*finrank ℝ E := by
  have a (i) : finrank ℝ (columnSpace J K P i) ≤ finrank ℝ P+4 :=
    (add_rank_bound _ _).trans (Nat.add_le_add le_rfl (line_rank_le _ _ _))
  unfold ColumnRecord
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
  apply (Nat.add_le_add le_rfl (sum_le_sum fun i _ => a i)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have d : finrank ℝ Pᗮ ≤ finrank ℝ E := Pᗮ.finrank_le
  apply (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ d)).trans
  exact le_of_eq (by ring)

theorem column_image {w : E} (h : w ∈ P) (p : 0 ≤ r)
    (c : ∀ i, ‖A ((stdOrthonormalBasis ℝ P) i)‖ ≤ r) :
    ‖A w‖ ≤ dR P * r * ‖w‖ := by
  let b := stdOrthonormalBasis ℝ P
  let v : P := ⟨w,h⟩
  have m (i) : ‖⟪b i,v⟫ • A (b i)‖ ≤ r*‖w‖ := by
    rw [norm_smul,mul_comm]
    apply mul_le_mul (c i) _ (norm_nonneg _) p
    exact (norm_inner_le_norm (𝕜 := ℝ) (b i) v).trans_eq (by
      rw [b.orthonormal.norm_eq_one,one_mul]; rfl)
  have e : (∑ i, ⟪b i,v⟫ • A (b i)) = A w := by
    have t := congrArg (A.comp P.subtypeL) (b.sum_repr' v)
    simp only [map_sum,map_smul] at t
    exact t
  rw [← e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => m i).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Recover the operator norm from the exceptional columns and the short records, using the off-diagonal estimate for all other coordinates. -/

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

variable {r s : ℝ} {B : E →L[ℝ] E}

theorem column_op_norm (a : ScalarList J K) (p : 0 ≤ r) (h : OnPairs J K Q A r)
    (d : ‖columnRecord J K (forbidden J K Q) A‖ ≤ s) : ‖A‖ ≤ dR E * (s+r) := by
  let P := forbidden J K Q
  have b : 0 ≤ s := (norm_nonneg _).trans d
  have v := add_nonneg b p
  have left (i) : ‖A ((stdOrthonormalBasis ℝ P) i)‖ ≤ s+r :=
    (pi_norm_le_iff_of_nonneg b |>.mp ((norm_fst_le _).trans d) i).trans (le_add_of_nonneg_right p)
  have right (i) : ‖A ((stdOrthonormalBasis ℝ Pᗮ) i)‖ ≤ s+r := by
    let e := stdOrthonormalBasis ℝ Pᗮ
    have m := (pi_norm_le_iff_of_nonneg b).mp ((norm_snd_le _).trans d) i
    exact (h.column p a (e i).prop (e.orthonormal.norm_eq_one i)).trans (add_le_add m le_rfl)
  apply opNorm_le_bound _ (mul_nonneg (dR_nonneg E) v)
  intro z
  have f (S : Submodule ℝ E)
      (c : ∀ i, ‖A ((stdOrthonormalBasis ℝ S) i)‖ ≤ s+r) :
      ‖A (S.starProjection z)‖ ≤ dR S * (s+r) * ‖z‖ := by
    refine (column_image (S.starProjection_apply_mem z) v c).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (dR_nonneg _) v))
    exact (S.starProjection.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) S.starProjection_norm_le)
  have k := (norm_add_le _ _).trans (add_le_add (f P left) (f Pᗮ right))
  rw [← map_add,starProjection_add_starProjection_orthogonal,← add_mul,← add_mul,
    dR,dR,← Nat.cast_add,finrank_add_finrank_orthogonal] at k
  exact k

theorem column_separate (a : ScalarList J K) (p : 0 ≤ r)
    (small : 4*dR E*r ≤ 1) (h : OnPairs J K Q (A-B) (2*r*‖A-B‖))
    (large : 4*dR E*s < ‖A-B‖) :
    s+s ≤ ‖columnRecord J K (forbidden J K Q) A - columnRecord J K (forbidden J K Q) B‖ := by
  rw [← record_difference]
  by_contra! e
  have b := column_op_norm a (by positivity) h e.le
  linarith only [b,large,mul_le_mul_of_nonneg_right small (norm_nonneg (A-B))]

theorem count_local (a : ScalarList J K) {F : Finset (Rot E)} {l : ℕ}
    (p : 0 ≤ r) (small : 4*dR E*r ≤ 1) (e : 0 < s) (fit : 1+s ≤ 2^l*s)
    (near : ∀ U ∈ F, ‖offset U‖ ≤ r)
    (large : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → 4*dR E*s < ‖op U - op V‖)
    (pair : ∀ U ∈ F, ∀ V ∈ F, U ≠ V →
      OnPairs J K Q (offset (U⁻¹*V)) (r*‖offset (U⁻¹*V)‖)) :
    F.card ≤ 2^(l*((8*finrank ℝ Q+4)*finrank ℝ E)) := by
  let P := forbidden J K Q
  let f := fun U : Rot E => columnRecord J K P (op U)
  have recs (V) (v : V ∈ F) (U) (u : U ∈ F) (ne : V ≠ U) :
      s+s ≤ ‖f V - f U‖ :=
    column_separate a p small ((pair U u V v ne.symm).unbase (near U u)) (large V v U u ne)
  refine (ball_count F f e fit (fun U _ => record_small _ _ _ U) recs).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  refine Nat.mul_le_mul_left _ ((column_rank J K P).trans (Nat.mul_le_mul_right _ ?_))
  have v : finrank ℝ P ≤ 4*finrank ℝ Q := forbidden_rank J K Q
  omega

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An operator-norm tube around a subspace gives a mean-square bound for the normalized vectors of the conjugated displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E} {i h : ℕ} {big : 6000001 ≤ t}

def asTensor : (E →L[ℝ] E) →ₗ[ℝ] E ⊗[ℝ] E where
  toFun := vec
  map_add' x y := mat_injective (by rw [mat_vec,map_add,mat_vec,mat_vec])
  map_smul' c x := mat_injective (by simp only [mat_vec,map_smul,RingHom.id_apply])

theorem span_residual (h : ∀ z ∈ law.atoms, ∃ D ∈ H, ‖act z.2⁻¹ B - D‖ ≤ ε) :
    ∃ T : Submodule ℝ (E ⊗[ℝ] E), finrank ℝ T ≤ finrank ℝ H ∧
      residualAd law T (frame B) ≤ ε^2 := by
  let T := H.map asTensor
  refine ⟨T,finrank_map_le _ _,?_⟩
  refine le_trans ?_ (law.mean_const (ε^2)).le
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (law.pos _ hi)
  obtain ⟨D,d,m⟩ := h _ hi
  have u : frame D ∈ T := T.smul_mem _ (show vec D ∈ T from ⟨D,d,rfl⟩)
  have v : Tᗮ.starProjection (frame D) = 0 := by
    rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
    exact u
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [ad_frame,← sub_zero (Tᗮ.starProjection _),← v,← map_sub,← frame_sub]
  exact (Tᗮ.norm_starProjection_apply_le _).trans ((frame_small _).trans m)

omit [FiniteDimensional ℝ E] in
theorem act_displacement (V U : Rot E) :
    act V (offset U) = offset (V*U*V⁻¹) := by
  rw [act,offset,offset,map_mul op,map_mul op,mul_sub,mul_one,sub_mul,
    ← map_mul op (V) (V⁻¹),mul_inv_cancel,map_one]

omit [FiniteDimensional ℝ E] in
theorem act_invariant_norm (V : Rot E) (A : E →L[ℝ] E) : ‖act V A‖ = ‖A‖ := by
  have h := act_isometry V A 0
  simpa [act] using h

omit [FiniteDimensional ℝ E] in
theorem rescale_tube (p : 0 < ‖A‖) (v : ∃ D ∈ H, ‖act V A-D‖ ≤ ε*‖A‖) :
    ∃ D ∈ H, ‖act V (‖A‖⁻¹ • A) - D‖ ≤ ε := by
  obtain ⟨D,d,m⟩ := v
  refine ⟨_,H.smul_mem ‖A‖⁻¹ d,?_⟩
  rw [act,mul_smul_comm,smul_mul_assoc,← smul_sub,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr p.le),inv_mul_le_iff₀ p,mul_comm]
  exact m

variable {x y : E} [Nontrivial E]

theorem entry_scale (p : 0 < ‖A‖) (u : 0 ≤ r)
    (h : ⟪mat (frame (‖A‖⁻¹ • A)) x,y⟫^2 ≤ r^2) :
    |⟪A x,y⟫| ≤ (√(dR E)*r)*‖A‖ := by
  have a := le_of_sq_le_sq ((sq_abs _).le.trans h) u
  rw [frame,map_smul,mat_vec,smul_apply,smul_apply,real_inner_smul_left,
    real_inner_smul_left,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr (sqrt_pos_of_pos dR_pos)),
    abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ (sqrt_pos_of_pos dR_pos),
    inv_mul_le_iff₀ p,mul_comm ‖A‖] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A short law of degree four and a packing bound for powers force tiny displacements to have only small coefficients between orthogonal field lines. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

theorem residual_uniform (d : MomentLaw law t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (err : dR E^8 * (tower t 20610)⁻¹ ≤ ε^2)
    (p : ‖X‖ ≤ 1) (base : residualAd law T X ≤ ε^2)
    (V : Rot E) (v : Admissible Q J K V) :
    residualAd law T (adRot V X) ≤ ε^2+ε^2 := by
  have a : dR Tᗮ ≤ dR E^2 := by
    have w := Tᗮ.finrank_le
    rw [finrank_tensorProduct] at w
    unfold dR
    rw [sq]
    exact_mod_cast w
  refine (residual_rotate d ord p v T).trans (add_le_add base (le_trans ?_ err))
  rw [show (8:ℕ)=2+6 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity))
    (inv_nonneg.mpr (tower_pos _ _).le)

variable [Nontrivial E]

theorem small_displacement (d : MomentLaw law t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E) (fee : 2*k ≤ n^2)
    (err : dR E^8 * (tower t 20610)⁻¹ ≤ ε^2)
    (p : 0 ≤ ε) (cost : √(dR E)*(2*ε) ≤ r)
    (norm : 0 < ‖A‖)
    (rank : finrank ℝ H < k)
    (tube : ∀ z ∈ law.atoms, ∃ D ∈ H, ‖act z.2⁻¹ A - D‖ ≤ ε*‖A‖) :
    OnPairs J K Q A (r*‖A‖) := by
  obtain ⟨T,w,b⟩ := span_residual (law := law) (H := H) (B := ‖A‖⁻¹ • A)
    (ε := ε) fun z hz => rescale_tube norm (tube z hz)
  have y := frame_small (‖A‖⁻¹ • A)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr norm.le),inv_mul_cancel₀ norm.ne'] at y
  intro x z a
  have l := a.small_cross units dim (by omega : 2 * finrank ℝ T < n^2)
    (residual_uniform d ord err y b)
  exact (entry_scale norm (show 0 ≤ 2*ε by positivity) (l.trans_eq (by ring))).trans
    (mul_le_mul_of_nonneg_right cost norm.le)

variable [DecidableEq (Rot E)] {P : Finset (Rot E)}

def SmallPacking (P : Finset (Rot E)) (k m : ℕ) (δ : ℝ) :=
  ∀ D ⊆ P^(k*m), (∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ‖op U-op V‖) → D.card < m^k

theorem local_rigidity (d : MomentLaw law t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E) (fee : 2*k ≤ n^2)
    (err : dR E^8 * (tower t 20610)⁻¹ ≤ ε^2)
    (p : 0 ≤ ε) (cost : √(dR E)*(2*ε) ≤ r)
    (one : 1 ∈ P) (cap : SmallPacking P k m δ) (dn : 0 ≤ δ)
    (word : ∀ z ∈ law.atoms, z.2⁻¹ * U * (z.2⁻¹)⁻¹ ∈ P)
    (norm : 0 < ‖offset U‖)
    (room : δ+2*((k*m:ℕ)*‖offset U‖)^2 ≤ ε*‖offset U‖) :
    OnPairs J K Q (offset U) (r*‖offset U‖) := by
  obtain ⟨H,b,h⟩ := tiny_span one dn cap norm.le room
  refine small_displacement d ord units dim fee err p cost norm b ?_
  intro z hz
  rw [act_displacement]
  exact h _ (word z hz) (by rw [← act_displacement,act_invariant_norm])

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
