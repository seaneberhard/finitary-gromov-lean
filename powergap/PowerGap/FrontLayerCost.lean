/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLayerPromote
public import PowerGap.FrontPairMerge

/-! Three further units per dimension suffice for another subdivision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g Q e : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0} {c₁ : Schedule Q 1 z 0}

structure LayerSize (a : Schedule n 1 r 0) (Q z e p : ℕ) (β σ : ℝ) : Prop where
  big : 80000 ≤ p
  tiny : σ ≤ ((p:ℝ)^24)⁻¹
  high : z ≤ r
  large : r ≤ Q
  part : 2*e ≤ z
  pos : 0 < e
  upper : ∀ i, i*r < n → 2*a.δ i ≤ a.τ i ∧ a.τ i ≤ σ/4 ∧ 2*a.τ i ≤ β

def layerFee (c d r h : ℕ) := ((c+3)*d-r)*h

theorem layer_cover (d : r ≤ n) (s : i ≤ n) :
    r*h + c*i*h ≤ layerFee c n r h := by
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  rw [add_mul]
  have := Nat.mul_le_mul_left c s
  omega

theorem layer_fork {d u : ℕ} (b : r ≤ d) (m : r ≤ u) :
    r*h + layerFee c d r h + layerFee c u r h = layerFee c (d+u) r h := by
  unfold layerFee
  rw [← add_mul,← add_mul,mul_add]
  have s : d ≤ (c+3)*d := Nat.le_mul_of_pos_left d (by omega)
  have t : u ≤ (c+3)*u := Nat.le_mul_of_pos_left u (by omega)
  congr 1
  omega

def LayerCost (k c : ℕ) (s : Finset I) (B : I → Rot E) (q r e h p : ℕ) (η : ℝ) :=
  ∃ t, Shrink s t (2^layerFee c (finrank ℝ E) r h) ∧ Layered k t B q e h p η

omit [Finite I] [FiniteDimensional ℝ E] in
theorem LayerCost.raise (v : LayerCost k c s B q r e h p δ) (b : δ ≤ η) :
    LayerCost k c s B q r e h p η := by
  obtain ⟨t,u,m,Z,f,num,close,small⟩ := v
  exact ⟨t,u,m,Z,f,num,fun i hi => (close i hi).trans b,small⟩

omit [Finite I] in
theorem LayerCost.combine {P : Submodule ℝ E} {D : I → Rot P} {T : I → Rot Pᗮ}
    (ts : Shrink s t (2^(r*h))) {M : Rot E}
    (a : Follows t B M P D δ) (b : Follows t B M Pᗮ T δ) (pos : 0 ≤ δ)
    (x : r ≤ finrank ℝ P) (y : r ≤ finrank ℝ Pᗮ) (fit : 2*δ+η ≤ ρ)
    (left : LayerCost k c t D q r e h p η)
    (right : ∀ v ⊆ t, v.Nonempty → LayerCost k c v T q r e h p η) :
    LayerCost k c s B q r e h p ρ := by
  obtain ⟨v,u,w⟩ := left
  obtain ⟨z,k,o⟩ := right v u.1 u.2.1
  have f := add_cost (add_cost ts u) k
  rw [layer_fork x y,P.finrank_add_finrank_orthogonal] at f
  have sub := k.1.trans u.1
  exact ⟨z,f,Layered.merge (M:=M) (fun i hi => a i (sub hi))
    (fun i hi => b i (sub hi)) pos (w.sub k.1) o fit⟩

end Front
end BGT.Gap.Power.Rotations
