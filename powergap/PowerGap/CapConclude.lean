/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapMake

/-! Forbidding a complete chain of approximating models. -/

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

theorem Grid.no_cheap_chain {steps charge e : ℕ} (table : Grid t n k b P J q p v D R z w r η ε)
    (hi : n ≤ 2^t) (time : ∃ r' : ℕ, w^r' ≤ P ∧ (n^60)^3 < (v/2)^r'*Base)
    (rich : 4*cardRate t^z*β ≤ Base)
    (room₀ : (q*(2*v^R)*J+(linkBits t (n*y) β steps*t^4+β))*cardRate t^z < Base)
    (dim : finrank ℝ E ≤ n) (dur : firstLength t ≤ P)
    (source : Carries G P t k n Base β ε (2*σ))
    (apart : invPower n 300 + 2*(2*σ) ≤ 1/2000)
    (idK : (2:ℝ)^k=(P:ℝ)^8)
    (fine : ((2:ℝ)^k)⁻¹+((2:ℝ)^k)⁻¹ ≤ invPower n 300)
    (span : firstLength t*P^3*(2*2^(t^8))^steps ≤ P^4)
    (high : 2^h ≤ G.card) (exp : 0 < h) (packed : Packed G)
    (bound : n ≤ J*e) (ep : 0 < e) (start : 0 ≤ ρ)
    (cost : Base*t^4+β+charge*n*y ≤ h) :
    ¬ LayerBound G.attach (fun i => (i:Rot E)) n q e y P steps charge ρ (2*σ) := by
  classical
  have : Nontrivial E := nontrivial_of_letters high exp
  have ne : G.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) high)
  let B : ↥G → Rot E := fun x => x.1
  have num : 2^h ≤ G.attach.card := by rw [card_attach]; exact high
  intro model
  have tr : Tracks G.attach B B LinearIsometry.id LinearIsometry.id ρ := by
    intro i hi v
    change ‖B i v - B i v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg start (norm_nonneg _)
  obtain ⟨u,g,m⟩ := model dim Subset.rfl (attach_nonempty_iff.mpr ne) tr
  have rp : 0 < finrank ℝ E := Module.finrank_pos_iff.mpr this
  have lim : finrank ℝ E ≤ J*min e (finrank ℝ E) := by
    have jpos : 0 < J := Nat.pos_of_ne_zero fun w => by
      rw [w,zero_mul] at bound
      exact rp.not_ge (dim.trans bound)
    rcases le_total e (finrank ℝ E) with x|x
    · rw [min_eq_left x]; exact dim.trans bound
    rw [min_eq_right x]
    exact Nat.le_mul_of_pos_left _ jpos
  have goal : Layered steps u B q (min e (finrank ℝ E)) y P (2*σ) := by
    obtain ⟨m,Z,f,c,d,v⟩ := m
    refine ⟨m,Z,f,?_,d,v⟩
    rcases c with x|x
    · exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans x
    rw [x,one_mul]
    exact min_le_right _ _
  have pay := raise_cost g (Nat.mul_le_mul_right y (Nat.mul_le_mul_left charge dim))
  exact table.no_model hi time rich room₀ dim dur source apart idK fine span lim (lt_min ep rp)
    g.2.1 (keep_many num pay cost)
    (fun i _ j _ d => packed _ i.2 _ j.2 (fun e => d (Subtype.ext e))) (fun i _ => i.2) goal

end Front
end BGT.Gap.Power.Rotations
