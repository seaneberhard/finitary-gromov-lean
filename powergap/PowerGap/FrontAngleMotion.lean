/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNearOrthogonal

/-! The subspace satisfying both constraints moves by at most four commutator errors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {x y w : E} {G : Submodule ℝ E} {R₀ : Rot E}


variable (c₀ : ∀ x, P.starProjection (R₀ x) = R₀ (P.starProjection x))
  (d : ∀ x, ‖Q.starProjection (R₀ x)-R₀ (Q.starProjection x)‖ ≤ ε*‖x‖)

include c₀ d in
theorem Angled.outer (a : Angled P Q) (h : x ∈ (P ⊔ Q)ᗮ) :
    ‖(P ⊔ Q).starProjection (R₀ x)‖ ≤ 2*ε*‖x‖ := by
  have p : P.starProjection x = 0 :=
    (starProjection_apply_eq_zero_iff _).mpr (orthogonal_le le_sup_left h)
  have q : Q.starProjection x = 0 :=
    (starProjection_apply_eq_zero_iff _).mpr (orthogonal_le le_sup_right h)
  have f := d x
  rw [q,map_zero,sub_zero] at f
  refine (a.total _).trans ?_
  rw [c₀,p,map_zero,norm_zero,mul_zero,zero_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left f (by norm_num)

include c₀ d in
theorem Angled.inner (a : Angled P Q) (ep : 0 ≤ ε) (h : x ∈ P ⊔ Q) :
    ‖(P ⊔ Q)ᗮ.starProjection (R₀ x)‖ ≤ 2*ε*‖x‖ := by
  obtain ⟨y,hy,u,hu,e,_,r⟩ := a.divide h
  have p : R₀ y ∈ P ⊔ Q := (show P ≤ P ⊔ Q from le_sup_left)
    (starProjection_eq_self_iff.mp (by rw [c₀,starProjection_eq_self_iff.mpr hy]))
  have q : Q.starProjection (R₀ u) ∈ P ⊔ Q :=
    (show Q ≤ P ⊔ Q from le_sup_right) (proj_mem _ _)
  have f := d u
  rw [starProjection_eq_self_iff.mpr hu,norm_sub_rev] at f
  conv_lhs => rw [← e]
  rw [map_add,map_add,starProjection_orthogonal_apply_eq_zero p,zero_add]
  have l := (P ⊔ Q)ᗮ.norm_starProjection_apply_le (R₀ u-Q.starProjection (R₀ u))
  rw [map_sub,starProjection_orthogonal_apply_eq_zero q,sub_zero] at l
  exact l.trans (f.trans ((mul_le_mul_of_nonneg_left r ep).trans_eq (by ring)))

include c₀ d in
theorem Angled.motion (a : Angled P Q) (ep : 0 ≤ ε) (x : E) :
    ‖(P ⊔ Q)ᗮ.starProjection x - R₀ ((P ⊔ Q)ᗮ.starProjection x)‖ ≤
      ‖x - R₀ x‖ + 4*ε*‖x‖ := by
  let V := P ⊔ Q
  let y := Vᗮ.starProjection x
  let w := V.starProjection x
  have eq : R₀ x = R₀ y + R₀ w := by
    rw [← map_add]
    simp only [y,w,starProjection_orthogonal_val,sub_add_cancel]
  have r := (a.outer c₀ d (proj_mem Vᗮ x)).trans
    (mul_le_mul_of_nonneg_left (Vᗮ.norm_starProjection_apply_le _) (by positivity))
  have l := (a.inner c₀ d ep (proj_mem V x)).trans
    (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le _) (by positivity))
  have w₀ : y - R₀ y =
      Vᗮ.starProjection (x-R₀ x)+Vᗮ.starProjection (R₀ w)-V.starProjection (R₀ y) := by
    rw [eq,map_sub,map_add,starProjection_orthogonal_val (R₀ y)]
    change y - R₀ y = y - _ + _ - _
    abel
  change ‖y - R₀ y‖ ≤ _
  rw [w₀]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (Vᗮ.norm_starProjection_apply_le _) l)) r).trans_eq ?_)
  ring


end Front
end BGT.Gap.Power.Rotations
