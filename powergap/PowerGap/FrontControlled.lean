/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCapsJoin

/-! A joint model with a low cost for words nearly fixing the marked coordinates. -/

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

open Submodule
variable [FiniteDimensional ℝ E] {r y : ℕ}

def Controlled (s : Finset I) (B : I → Rot E) (q r y p : ℕ) (δ : ℝ) :=
  ∃ (m : Model E) (Z : Rot E) (f : I → m.Letters),
     Fintype.card m.idx*r ≤ finrank ℝ E ∧
     (∀ i ∈ s, ‖op (B i)-op (Z*m.act (f i))‖ ≤ δ) ∧
     Capped s m f q p (finrank ℝ E*y)

theorem Controlled.stop (big : 80000 ≤ p) (size : r ≤ finrank ℝ E) (pos : 0 ≤ δ)
    (stop : finrank ℝ E ≤ q ∨ FixedOn s B) : Controlled s B q r y p δ := by
  refine ⟨Model.single E,1,fun i _ => B i,?_,?_,?_⟩
  · change Fintype.card Unit * r ≤ _
    rw [Fintype.card_unit,one_mul]
    exact size
  · intro i _
    change ‖op (B i)-op (1 * B i)‖ ≤ _
    rwa [one_mul,sub_self,norm_zero]
  apply Capped.all big
  intro j
  exact stop

omit [FiniteDimensional ℝ E] in
theorem Controlled.sub {t : Finset I} (h : Controlled s B q r y p δ) (ts : t ⊆ s) : Controlled t B q r y p δ := by
  obtain ⟨m,Z,f,w,a,b⟩ := h
  exact ⟨m,Z,f,w,fun i hi => a i (ts hi),b.sub ts⟩

variable {P : Submodule ℝ E} {M : Rot E}
    {D : I → Rot P} {T : I → Rot Pᗮ}

theorem Controlled.merge (a : Follows s B M P D δ) (b : Follows s B M Pᗮ T δ) (pos : 0 ≤ δ)
    (x : Controlled s D q r y p η) (right : Controlled s T q r y p η) (fit : 2*δ + η ≤ ρ) :
    Controlled s B q r y p ρ := by
  obtain ⟨u,G,f,c₁,w₁,k₁⟩ := x
  obtain ⟨v,H,g,c₂,w₂,k₂⟩ := right
  refine ⟨u.combine v,M * pair P G H,fun i => u.union v (f i) (g i),?_,?_,?_⟩
  · change Fintype.card (u.idx ⊕ v.idx) * r ≤ _
    rw [Fintype.card_sum,add_mul]
    exact (Nat.add_le_add c₁ c₂).trans_eq P.finrank_add_finrank_orthogonal
  · intro i hi
    rw [Model.act_union]
    exact (join_price a b pos hi (w₁ _ hi) (w₂ _ hi)).trans fit
  rw [← P.finrank_add_finrank_orthogonal,add_mul]
  intro K _ a Y
  exact k₁.both k₂ a Y

end Front
end BGT.Gap.Power.Rotations
