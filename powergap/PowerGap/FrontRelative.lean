/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNarrow

/-! Passing from a two-sided approximation to a separated model on relative products. -/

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

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

variable {D : I → Rot E}

def Approx (s : Finset I) (B D : I → Rot E) (Z : Rot E) (δ : ℝ) :=
  ∀ i ∈ s, ud (B i) (Z * D i) ≤ δ

omit [DecidableEq (Rot E)] in
theorem Approx.apart (h : Approx s B D Z δ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/2000 < ud (B i) (B j))
    (small : ρ+2*δ ≤ 1/2000) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ < ud (D i) (D j) := by
  intro i hi j hj d
  have e := three_distances (op (B i)) (op (B j)) (op (Z*D i)) (op (Z*D j))
  rw [left_eq] at e
  have u := h i hi
  have v := h j hj
  have a := sep i hi j hj d
  unfold ud at u v a ⊢
  linarith only [e,u,v,a,small]

theorem Approx.admits (h : Approx s B D Z δ) (a : ∀ i ∈ s, B i ∈ G) :
    Admits LinearIsometry.id (relatives s D) G 2 (2*δ) := by
  intro U u
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack u
  have base (x : I) (hx : x ∈ s) : B x ∈ (symmetric G)^1 := by
    rw [pow_one]
    exact mem_insert_of_mem (mem_union_left _ (a _ hx))
  refine ⟨(B i)⁻¹ * B j,?_,?_⟩
  · rw [show (2:ℕ)=1+1 by decide,pow_add]
    exact mul_mem_mul (shadow_inv (base i hi)) (base j hj)
  have d : ud ((B i)⁻¹ * B j) ((D i)⁻¹ * D j) ≤ 2*δ := by
    have c : (Z * D i)⁻¹ * (Z * D j) = (D i)⁻¹ * D j := by
      rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    rw [← c,two_mul]
    refine (ud.tri _ ((Z*D i)⁻¹*B j) _).trans ?_
    rw [ud.right,ud.inv,ud.left]
    exact add_le_add (h _ hi) (h _ hj)
  exact component_near d

end Front
end BGT.Gap.Power.Rotations
