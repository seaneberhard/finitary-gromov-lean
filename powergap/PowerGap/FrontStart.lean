/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCluster

/-! Starting the simultaneous count after damping the frozen coordinates by the displacement argument. -/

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

variable {P J : ℕ} [FiniteDimensional ℝ E] [Nontrivial E]
    {u : Model E} {d f : Finset u.idx}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem symmetric_eq (T : Finset (Rot E)) : (symmetric T)⁻¹ = symmetric T := by
  unfold symmetric
  rw [Finset.inv_insert,inv_one]
  have h : ∀ X ∈ T ∪ T⁻¹, X⁻¹ ∈ T ∪ T⁻¹ := by
    intro X x
    rcases mem_union.mp x with v|v
    · exact mem_union_right _ (Finset.mem_inv.mpr ⟨X,v,rfl⟩)
    obtain ⟨Y,y,rfl⟩ := Finset.mem_inv.mp v
    rw [inv_inv]
    exact mem_union_left _ y
  congr 1
  ext X
  constructor
  · intro x
    obtain ⟨Y,y,rfl⟩ := Finset.mem_inv.mp x
    exact h _ y
  exact fun x => Finset.mem_inv.mpr ⟨X⁻¹,h X x,inv_inv _⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [DecidableEq (Rot E)] in
theorem after_damping (many : 2^(b*t^4 + t^16*n) ≤ s.card) (dim : finrank ℝ E ≤ n)
    (pos : 0 < t) (loss : s.card ≤ T.card^(t^4)*2^(t^16*finrank ℝ E)) :
    2^b ≤ T.card := by
  have bnd := many.trans (loss.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (t^16) dim))))
  rw [pow_add,pow_mul] at bnd
  exact (Nat.pow_le_pow_iff_left (by positivity : t^4 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right bnd (by positivity))

theorem Grid.damped (a : Grid t n k b P J q p v D R z w r η ε)
    (dim : finrank ℝ E ≤ n) (sub : ∀ X ∈ C, X ∈ u.act.range)
    (sym : symmetric C = C) (gap : Narrow C (P^4) η)
    (dur : 2^(t^8) ≤ P)
    (two : ∀ j, j ∈ d ∨ j ∈ f)
    (dims : ∀ i ∈ d, finrank ℝ (u.block i).pts ≤ q) (size : d.card ≤ J)
    (inside : T ⊆ nearby u.readAt f C (2^(t^8)) (((2:ℝ)^k)⁻¹))
    (sep : UDSeparated T (invPower n 5)) (many : 2^b ≤ T.card) : False := by
  classical
  have short : T ⊆ C^(2^(t^8)) := inside.trans (filter_subset _ _)
  have subT : ∀ X ∈ T, X ∈ u.act.range := fun _ x => closed_word sub (short x)
  have motion := sym_small (b:=f) u.actions subT (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹)
    (fun _ x => (mem_filter.mp (inside x)).2)
  have length : (symmetric T)^(P^3) ⊆ C^(P^4) := by
    have bnd : 2^(t^8)*P^3 ≤ P^4 := by rw [show P^4=P*P^3 by ring]; gcongr
    rw [← sym]
    exact sym_words (by rwa [sym]) bnd
  exact a.exclude dim (sym_in subT) (mem_insert_self _ _) (symmetric_eq _)
    (gap.sub length) (fun _ x => mem_insert_of_mem (mem_union_left _ x))
    sep many two motion dims size

end Front
end BGT.Gap.Power.Rotations
