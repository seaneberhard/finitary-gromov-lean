/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CrossSlots
public import PowerGap.ProjectedBessel

/-! The rectangular components on different pairs are orthogonal by an independent sign change on a line appearing exactly once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
end BGT.Gap.Power.Rotations
