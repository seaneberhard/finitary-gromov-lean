/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietSum
public import PowerGap.FrontGateAttach

/-! Orthogonal models with a finite chain of covers. -/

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

def Layered (k : ℕ) (s : Finset I) (B : I → Rot E) (q r y p : ℕ) (δ : ℝ) :=
  ∃ (m : Model E) (Z : Rot E) (f : I → m.Letters),
     Fintype.card m.idx*r ≤ finrank ℝ E ∧
     (∀ i ∈ s, ‖op (B i)-op (Z*m.act (f i))‖ ≤ δ) ∧
     QuietPath s m f p (finrank ℝ E*y) k (Flag s m f q) (fun _ => True)

omit [FiniteDimensional ℝ E] in
theorem Controlled.layers {a : ℕ} (x : Controlled s B q r y p δ) (lo : a ≤ r) :
    Layered k s B q a y p δ := by
  obtain ⟨m,Z,f,k,w,c⟩ := x
  exact ⟨m,Z,f,(Nat.mul_le_mul_left _ lo).trans k,w,c.path _⟩

omit [FiniteDimensional ℝ E] in
theorem Layered.sub {t : Finset I} (h : Layered k s B q r y p δ) (ts : t ⊆ s) : Layered k t B q r y p δ := by
  obtain ⟨m,Z,f,w,a,b⟩ := h
  exact ⟨m,Z,f,w,fun i hi => a i (ts hi),b.relax ts (fun _ h => h.sub ts) le_rfl⟩

variable {P : Submodule ℝ E} {M : Rot E}
    {D : I → Rot P} {T : I → Rot Pᗮ}

theorem Layered.merge (a : Follows s B M P D δ) (b : Follows s B M Pᗮ T δ) (pos : 0 ≤ δ)
    (x : Layered k s D q r y p η) (right : Layered k s T q r y p η) (fit : 2*δ + η ≤ ρ) :
    Layered k s B q r y p ρ := by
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
  exact k₁.join k₂

end Front
end BGT.Gap.Power.Rotations
