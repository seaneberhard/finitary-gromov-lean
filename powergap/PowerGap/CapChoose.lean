/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapModel

/-! Selecting a block with the two estimates on approximating models. -/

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

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem nontrivial_of_letters (high : 2^h ≤ G.card) (exp : 0 < h) : Nontrivial E := by
  have two : 1 < G.card := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2:ℕ)) exp.ne') high
  obtain ⟨X,_,Y,_,diff⟩ := one_lt_card.mp two
  by_contra! u
  apply diff
  ext x
  exact Subsingleton.elim _ _

set_option maxHeartbeats 900000 in
theorem Grid.hit_covered {r₀ : ℕ} (table : Grid t n k b P J q p v D R z w r η ε)
    (hi : n ≤ 2^t) (time : ∃ r' : ℕ, w^r' ≤ P ∧ (n^60)^3 < (v/2)^r'*Base)
    (rich : 4*cardRate t^z*β ≤ Base)
    (room₀ : (q*(2*v^R)*J+(linkBits t (n*y) β 0*t^4+β))*cardRate t^z < Base)
    (dim : finrank ℝ E ≤ n) (dur : firstLength t ≤ P)
    (source : Carries G P t k n Base β ε (2*σ))
    (apart : invPower n 300 + 2*(2*σ) ≤ 1/2000)
    (idK : (2:ℝ)^k=(P:ℝ)^8)
    (fine : ((2:ℝ)^k)⁻¹+((2:ℝ)^k)⁻¹ ≤ invPower n 300)
    (high : 2^h ≤ G.card) (exp : 0 < h) (packed : Packed G)
    (lower : r₀ ≤ q) (bound : n ≤ J*r₀)
    (sched : Schedule n 1 r₀ 0) (big : 80000 ≤ P)
    (cap : ∀ i, i*r₀ < n → 2*sched.δ i ≤ sched.τ i ∧ sched.τ i ≤ σ)
    (cost : Base*t^4+β + 3*n*y ≤ h) :
    Hit sched q y P G.attach (fun x => (x : Rot E)) := by
  classical
  have nt : Nontrivial E := nontrivial_of_letters high exp
  have ne : G.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) high)
  have pos : 0 ≤ σ := by
    obtain ⟨v,w⟩ := cap 0 (by rw [zero_mul]; exact sched.np)
    linarith only [v,w,sched.initial]
  let B : ↥G → Rot E := fun x => x.1
  have span : firstLength t*P^3*(2*2^(t^8))^0 ≤ P^4 := by
    rw [pow_zero,mul_one,show P^4=P*P^3 by ring]
    exact Nat.mul_le_mul_right _ dur
  have num : 2^h ≤ G.attach.card := by rw [card_attach]; exact high
  have sep : ∀ i ∈ G.attach, ∀ j ∈ G.attach, i ≠ j → 1/2000 < ud (B i) (B j) :=
    fun i _ j _ d => packed _ i.2 _ j.2 (fun e => d (Subtype.ext e))
  by_cases rank : r₀ ≤ finrank ℝ E
  · rcases test_all (q:=q) (h:=y) (B:=B) (attach_nonempty_iff.mpr ne) rank
        dim big cap with win|lost
    · exact win
    obtain ⟨s,u,o⟩ := lost
    have fee₀ : fee (finrank ℝ E) r₀ y ≤ 3*n*y :=
      Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ dim))
    have many := keep_many num u ((Nat.add_le_add (le_refl (Base*t^4+β)) fee₀).trans cost)
    exact (table.no_model hi time rich room₀ dim dur source apart idK fine span
      (dim.trans bound) sched.rp u.2.1 many
      (fun i a j b => sep i (u.1 a) j (u.1 b)) (fun i _ => i.2) (o.layers le_rfl)).elim
  have jpos : 0 < J := Nat.pos_of_ne_zero fun g => by
    rw [g,zero_mul] at bound
    exact sched.np.not_ge bound
  have many := (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.le_add_right _ _).trans cost)).trans num
  have off : Controlled G.attach B q (finrank ℝ E) y P (2*σ) :=
    Controlled.stop big le_rfl (by positivity) (.inl (by omega))
  exact (table.no_model hi time rich room₀ dim dur source apart idK fine span
    (Nat.le_mul_of_pos_left _ jpos) (Module.finrank_pos_iff.mpr nt)
    (attach_nonempty_iff.mpr ne) many sep (fun i _ => i.2) (off.layers le_rfl)).elim

end Front
end BGT.Gap.Power.Rotations
