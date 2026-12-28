/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapGrid

/-! Using the two estimates after damping the fixed coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

open scoped Classical
variable {P J y : ℕ} [FiniteDimensional ℝ E]
    {u : Model E} {d f : Finset u.idx}

variable {Base β γ : ℕ}

theorem Grid.after_first (a : Grid t n k b P J q p v D R z w r η ε)
    (hi : n ≤ 2^t) (time : ∃ r' : ℕ, w^r' ≤ P ∧ (n^60)^3 < (v/2)^r'*Base)
    (rich : 4*cardRate t^z*β ≤ Base)
    (room₀ : (q*(2*v^R)*J+(γ*t^4+β))*cardRate t^z < Base)
    (dim : finrank ℝ E ≤ n) (dur : firstLength t ≤ P)
    (moves : MovesWithin C u.readAt (P^4) t k (invPower n 300) β)
    (pay : FineCells (C^(P^4)) ε (invPower n 300) (2^Base))
    (halt : ∀ U ⊆ C^(P^4), UDSeparated U (invPower n 300) →
      (∀ X ∈ U, Motion u.readAt (f ∪ d) X (((2:ℝ)^k)⁻¹)) → U.card ≤ 2^γ)
    (dims : ∀ i ∈ d, finrank ℝ (u.block i).pts ≤ q) (size : d.card ≤ J)
    (sub : ∀ X ∈ C, X ∈ u.act.range) (one : 1 ∈ C) (sym : C⁻¹ = C)
    (inside : T ⊆ nearby u.readAt f C (firstLength t) (((2:ℝ)^k)⁻¹))
    (sep : UDSeparated T (invPower n 300)) (many : 2^Base ≤ T.card) : False := by
  classical
  have short : T ⊆ C^(firstLength t) := inside.trans (filter_subset _ _)
  have subT : ∀ X ∈ T, X ∈ u.act.range := fun _ x => closed_word sub (short x)
  have motion := sym_small (b:=f) u.actions subT (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹)
    (fun _ x => (mem_filter.mp (inside x)).2)
  have bnd : firstLength t*P^3 ≤ P^4 := by
    rw [show P^4=P*P^3 by ring]
    exact Nat.mul_le_mul_right _ dur
  have bp : firstLength t*P ≤ P^4 :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) P)).trans bnd
  have d₀ := sym_subset one sym short
  have length : (symmetric T)^(P^3) ⊆ C^(P^4) :=
    fun _ x => pow_subset_pow_right one bnd (word_charge d₀ x)
  have paid : FineCells ((symmetric T)^P) ε (invPower n 300) (2^Base) := by
    intro S h
    exact pay S (fun _ x => pow_subset_pow_right one bp (word_charge d₀ (h x)))
  have first : 1 ∈ symmetric T := mem_insert_self _ _
  have inv := symmetric_inverse T
  exact a.paid hi time rich room₀ dim (sym_in subT) first inv (moves bp d₀ first inv)
    paid (fun _ x => mem_insert_of_mem (mem_union_left _ x)) sep many
    (fun U z => halt U (z.trans length)) motion dims size

end Front
end BGT.Gap.Power.Rotations
