/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEvasion

/-! Starting selection in any dimension. The one-piece case is covered by the same product estimate. -/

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
variable {P J y : ℕ} [FiniteDimensional ℝ E]
    {u : Model E} {d f : Finset u.idx}

omit [FiniteDimensional ℝ E] in
theorem Case.positive {c₀ : ℕ} (v₀ : Case G W l n h c₀) (exp : 0 < h) : Nontrivial E := by
  have two : 1 < G.card := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2:ℕ)) exp.ne') v₀.high
  obtain ⟨X,_,Y,_,diff⟩ := one_lt_card.mp two
  by_contra! u
  apply diff
  ext x
  exact Subsingleton.elim _ _

theorem Grid.direct {c₀ r₀ : ℕ} (a : Grid t n k b P J q p v D R z w r η ε)
    (v₀ : Case G W l n h c₀) (dur : 2^(t^8) ≤ P)
    (length : P^4*2 ≤ l)
    (exp : 0 < h) (lower : r₀ ≤ q) (bound : n ≤ J*r₀)
    (sched : Schedule n 1 r₀ 0) (big : 80000 ≤ P)
    (cap : ∀ i, i*r₀ < n → 2*sched.δ i ≤ sched.τ i ∧ sched.τ i ≤ σ)
    (apart : invPower n 5 + 2*(2*σ) ≤ 1/2000)
    (fit : 2*((P:ℝ)^4*(2*(2*σ))+((l:ℝ)^100)⁻¹) ≤ η) (tiny : η ≤ 1/4000)
    (idK : (2:ℝ)^k=(P:ℝ)^8) (sm : η ≤ invPower n 5)
    (room₀ : (q*(2*v^R)*J+(n*y*t^4+t^16*n))*cardRate t^z < b)
    (cost : b*t^4+t^16*n + 3*n*y ≤ h) :
    Hit sched q y P G.attach (fun x => (x : Rot E)) := by
  classical
  have : Nontrivial E := v₀.positive exp
  have hi := v₀.high
  have ne : G.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hi)
  have pos : 0 ≤ σ := by
    obtain ⟨v,w⟩ := cap 0 (by rw [zero_mul]; exact sched.np)
    linarith only [v,w,sched.initial]
  let B : ↥G → Rot E := fun x => x.1
  by_cases rank : r₀ ≤ finrank ℝ E
  · exact a.find_hit v₀ dur length rank bound sched big cap apart fit tiny idK sm room₀ cost
  have jpos : 0 < J := Nat.pos_of_ne_zero fun g => by
    rw [g,zero_mul] at bound
    exact sched.np.not_ge bound
  have num : 2^h ≤ G.attach.card := by rw [card_attach]; exact hi
  have many := (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.le_add_right _ _).trans cost)).trans num
  have off : Controlled G.attach B q (finrank ℝ E) y P (2*σ) :=
    Controlled.stop big le_rfl (by positivity) (.inl (by omega))
  exact (a.no_control v₀ dur length (Nat.le_mul_of_pos_left _ jpos)
    (Module.finrank_pos_iff.mpr this) (by positivity) apart fit tiny
    (attach_nonempty_iff.mpr ne) many
    (fun i _ j _ d => v₀.packed _ i.2 _ j.2 (fun e => d (Subtype.ext e)))
    (fun i _ => i.2) idK sm room₀ off).elim


end Front
end BGT.Gap.Power.Rotations
