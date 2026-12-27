/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMarked

/-! Only a small joint kernel is required in the count on independent summands. -/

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

open scoped Classical
variable {P J y : ℕ} [FiniteDimensional ℝ E] [Nontrivial E]
    {u : Model E} {d f : Finset u.idx}

theorem Grid.exclude_part (a : Grid t n k b P J q p v D R z w r η ε)
    (dim : finrank ℝ E ≤ n) (sub : ∀ X ∈ C, X ∈ u.act.range)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (gap : Narrow C (P^3) η)
    (inside : S ⊆ C) (sep : UDSeparated S (invPower n 5)) (many : 2^b ≤ S.card)
    (halt : Halt u (d ∪ f) (C^(P^3)) k n y)
    (room₀ : (q*(2*v^R)*J+(n*y*t^4+t^16*n))*cardRate t^z < b)
    (fixed : ∀ X ∈ C, Motion u.readAt f X (((2:ℝ)^k)⁻¹))
    (dims : ∀ i ∈ d, finrank ℝ (u.block i).pts ≤ q) (size : d.card ≤ J) : False := by
  classical
  obtain ⟨sm,pos,room,prod⟩ := a.bounds size
  have short : Narrow C P η :=
    gap.sub (pow_subset_pow_right one (Nat.le_self_pow (by decide : 3 ≠ (0:ℕ)) P))
  have g := a.params
  obtain ⟨T,subT,sepT,sh,high⟩ := all_chunks u.actions sub one sym
    g.large g.lower g.upper dim g.tiny g.fine (short.gap one sm le_rfl)
    (short.pay a.fine a.eps b) inside sep many (fun i _ => u.contract i)
    pos pos room a.wp a.len a.endpt prod a.reach a.slack a.small a.allow
    a.ind dims le_rfl a.pr a.start a.first a.vg a.wage a.rich
  have np : 0 < T.card^(cardRate t^z) := lt_of_lt_of_le (by positivity) high
  have ne : T.Nonempty := by
    have big := g.large
    have cp : 0 < cardRate t ^ z := by unfold cardRate; positivity
    apply card_pos.mp
    by_contra! empty
    rw [show T.card=0 by omega,zero_pow cp.ne'] at np
    omega
  have bound := u.count_marked g dim sub one sym (gap.gap one sm le_rfl) a.wide halt fixed
    a.short ne subT sepT sh
  have upper := high.trans (Nat.pow_le_pow_left bound (cardRate t^z))
  rw [← pow_mul] at upper
  have fail := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp upper
  apply room₀.not_ge
  exact fail.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ size) _))

end Front
end BGT.Gap.Power.Rotations
