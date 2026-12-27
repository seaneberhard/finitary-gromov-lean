/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReps
public import PowerGap.FrontFourth

/-! Refinement multiplies the number of occupied centres by the number of labels of the rescaled family. -/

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

variable [Finite I] [DecidableEq (Rot E)] {C W : Finset (Rot E)}

theorem merged (D T : I → Rot E) (inside : ∀ i ∈ s, D i ∈ C)
    (meet : ∀ i ∈ s, ∀ j ∈ s, D i = D j → ‖op (T i)-op (T j)‖ ≤ η →
      ‖op (B i)-op (B j)‖ ≤ ρ) :
    price s B ρ ≤ C.card*price s T η := by
  classical
  obtain ⟨g,n,c⟩ := realization s (fun i => op (T i)) η
  obtain ⟨z,inj⟩ := number_labels ↥C
  let f : Rot E → ℕ := fun x => if h : x ∈ C then z ⟨x,h⟩ else 0
  have e (x) (hx : x ∈ C) : f x = z ⟨x,hx⟩ := dite_eq_left hx
  refine cells.bound ⟨fun i => Nat.pair (f (D i)) (g i),?_,?_⟩
  · refine le_trans (card_le_card
      (t:=((C.image f) ×ˢ (s.image g)).image Nat.pairEquiv) ?_)
      (card_image_le.trans ((card_product _ _).le.trans (Nat.mul_le_mul card_image_le n)))
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(f (D i),g i),mem_product.mpr
      ⟨mem_image_of_mem _ (inside i hi),mem_image_of_mem _ hi⟩,rfl⟩
  intro i hi j hj ne eq
  obtain ⟨e1,e2⟩ := Nat.pair_eq_pair.mp eq
  rw [e _ (inside i hi),e _ (inside j hj)] at e1
  exact meet i hi j hj (congrArg Subtype.val (inj e1)) (c i hi j hj ne e2)

omit [DecidableEq (Rot E)] in
theorem crude (s : Finset I) (B : I → Rot E) : price s B 2 ≤ 1 := by
  refine cells.bound ⟨fun _ => 0,?_,?_⟩
  · exact (card_le_card (show s.image (fun _ => (0:ℕ)) ⊆ {0} from by
      intro j h
      obtain ⟨_,_,rfl⟩ := mem_image.mp h
      exact mem_singleton_self _)).trans_eq (card_singleton _)
  intro i _ j _ _ _
  exact (norm_sub_le _ _).trans ((add_le_add (norm_op _) (norm_op _)).trans (by norm_num))

end Front
end BGT.Gap.Power.Rotations
