/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontControlled
public import PowerGap.FrontGate

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! A product model with two successive tests. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {r y : ℕ}

def Gated (s : Finset I) (B : I → Rot E) (q r y p : ℕ) (δ : ℝ) :=
  ∃ (m : Model E) (Z : Rot E) (f : I → m.Letters),
     Fintype.card m.idx*r ≤ finrank ℝ E ∧
     (∀ i ∈ s, ‖op (B i)-op (Z*m.act (f i))‖ ≤ δ) ∧
     ∃ J, Gate s m f J q p (finrank ℝ E*y)

omit [FiniteDimensional ℝ E] in
theorem Controlled.gated {a : ℕ} (x : Controlled s B q r y p δ) (lo : a ≤ r) :
    Gated s B q a y p δ := by
  obtain ⟨m,Z,f,k,w,c⟩ := x
  exact ⟨m,Z,f,(Nat.mul_le_mul_left _ lo).trans k,w,_,c.gate⟩

omit [FiniteDimensional ℝ E] in
theorem Gated.sub {t : Finset I} (h : Gated s B q r y p δ) (ts : t ⊆ s) : Gated t B q r y p δ := by
  obtain ⟨m,Z,f,w,a,J,b⟩ := h
  exact ⟨m,Z,f,w,fun i hi => a i (ts hi),J,b.sub ts⟩

variable {P : Submodule ℝ E} {M : Rot E}
    {D : I → Rot P} {T : I → Rot Pᗮ}

theorem Gated.merge (a : Follows s B M P D δ) (b : Follows s B M Pᗮ T δ) (pos : 0 ≤ δ)
    (x : Gated s D q r y p η) (right : Gated s T q r y p η) (fit : 2*δ + η ≤ ρ) :
    Gated s B q r y p ρ := by
  obtain ⟨u,G,f,c₁,w₁,J,k₁⟩ := x
  obtain ⟨v,H,g,c₂,w₂,J',k₂⟩ := right
  refine ⟨u.combine v,M * pair P G H,fun i => u.union v (f i) (g i),?_,?_,?_⟩
  · change Fintype.card (u.idx ⊕ v.idx) * r ≤ _
    rw [Fintype.card_sum,add_mul]
    exact (Nat.add_le_add c₁ c₂).trans_eq P.finrank_add_finrank_orthogonal
  · intro i hi
    rw [Model.act_union]
    exact (join_price a b pos hi (w₁ _ hi) (w₂ _ hi)).trans fit
  rw [← P.finrank_add_finrank_orthogonal,add_mul]
  exact ⟨_,k₁.both k₂⟩

end

/-! Combine an unrefined summand with a refinement on its complement. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
open scoped Classical
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}
    {D : I → Rot P} {T : I → Rot Pᗮ} {r y b : ℕ} {t : Finset I}

def Panel (s : Finset I) (B : I → Rot E) (q z y p : ℕ) (δ : ℝ) :=
  ∃ (m : Model E) (Z : Rot E) (f : I → m.Letters),
     (Fintype.card m.idx*z ≤ finrank ℝ E ∨ Fintype.card m.idx = 1) ∧
     Approx s B (fun i => m.act (f i)) Z δ ∧
     Capped s m f q p (finrank ℝ E*y)

omit [FiniteDimensional ℝ E] in
theorem Controlled.panel (v : Controlled s B q r y p δ) : Panel s B q r y p δ := by
  obtain ⟨m,X,f,k,e,g⟩ := v
  exact ⟨m,X,f,Or.inl k,e,g⟩

omit [FiniteDimensional ℝ E] in
theorem Panel.controlled (v : Panel s B q r y p δ) (d : r ≤ finrank ℝ E) :
    Controlled s B q r y p δ := by
  obtain ⟨m,X,f,k,e,g⟩ := v
  refine ⟨m,X,f,?_,e,g⟩
  rcases k with a|a
  · exact a
  rwa [a,one_mul]

theorem Panel.single (big : 80000 ≤ p) (size : finrank ℝ E ≤ q) (pos : 0 ≤ δ) :
    Panel s B q r y p δ := by
  refine ⟨Model.single E,1,fun i _ => B i,Or.inr Fintype.card_unit,?_,?_⟩
  · intro i _
    change ‖op (B i)-op (1 * B i)‖ ≤ _
    rwa [one_mul,sub_self,norm_zero]
  exact Capped.all big (fun _ => Or.inl size)

theorem Gated.attach [DecidableEq (Rot E)] {a z : ℕ}
    (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (u : Follows s B Z P D δ) (v : Follows s B Z Pᗮ T δ)
    (pos : 0 ≤ δ) (pos' : 0 ≤ η) (fit : 2*δ+η ≤ ρ)
    (cheap : Panel s T q z y p η)
    (num : a+a ≤ finrank ℝ E)
    (allow : 2*a ≤ z)
    (poor : ¬ RichCorner s B P p (finrank ℝ E*y)) :
    Gated s B q a y p ρ := by
  obtain ⟨m,H,f,k,w,c⟩ := cheap
  let g := joined D m f
  have e : Approx s B (fun i => ((Model.single P).combine m).act (g i)) (Z*pair P 1 H) ρ := by
    intro i hi
    exact (join_price u v pos hi (show ‖op (D i) - op (1 * D i)‖ ≤ η by
      rwa [one_mul,sub_self,norm_zero]) (w _ hi)).trans fit
  refine ⟨_,_,g,?_,e,_,Capped.pair_gate (c.mono (Nat.mul_le_mul_right y
    (show finrank ℝ Pᗮ ≤ finrank ℝ E by have := P.finrank_add_finrank_orthogonal; omega)))
      big tiny e poor⟩
  change Fintype.card (Unit ⊕ m.idx) * a ≤ _
  rw [Fintype.card_sum,Fintype.card_unit,add_mul,one_mul]
  rcases k with u | w
  · have le := (Nat.mul_le_mul_left (Fintype.card m.idx) allow).trans u
    rw [mul_left_comm] at le
    have := P.finrank_add_finrank_orthogonal
    omega
  · rwa [w,one_mul]

end

end Front
end BGT.Gap.Power.Rotations
