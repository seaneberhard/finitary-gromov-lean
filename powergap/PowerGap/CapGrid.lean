/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapClose
public import PowerGap.FrontExclude

/-! The simultaneous estimate with a conditional price after marking. -/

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

theorem Grid.paid (a : Grid t n k b P J q p v D R z w r η ε)
    (hi : n ≤ 2^t) (time : ∃ r' : ℕ, w^r' ≤ P ∧ (n^60)^3 < (v/2)^r'*Base)
    (rich : 4*cardRate t^z*β ≤ Base)
    (room₀ : (q*(2*v^R)*J+(γ*t^4+β))*cardRate t^z < Base)
    (dim : finrank ℝ E ≤ n) (sub : ∀ X ∈ C, X ∈ u.act.range)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (shift : MoveAt C u.readAt P t k (invPower n 300) β)
    (pay : FineCells (C^P) ε (invPower n 300) (2^Base))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower n 300)) (many : 2^Base ≤ S.card)
    (halt : ∀ U ⊆ C^(P^3), UDSeparated U (invPower n 300) →
      (∀ X ∈ U, Motion u.readAt (f ∪ d) X (((2:ℝ)^k)⁻¹)) → U.card ≤ 2^γ)
    (fixed : ∀ X ∈ C, Motion u.readAt f X (((2:ℝ)^k)⁻¹))
    (dims : ∀ i ∈ d, finrank ℝ (u.block i).pts ≤ q) (size : d.card ≤ J) : False := by
  classical
  obtain ⟨_,pos,room,prod⟩ := a.bounds size
  obtain ⟨r',len,last⟩ := time
  have grow : n ≤ n^60 := Nat.le_self_pow (by decide) _
  have high : n^60 ≤ (2^t)^14900000 := (Nat.pow_le_pow_left hi 60).trans
    (Nat.pow_le_pow_right (by positivity) (by decide))
  have id : invPower (n^60) 5 = invPower n 300 := inv_scaled _ _ _
  rw [← id] at shift pay sep halt
  obtain ⟨T,subT,sepT,sh,gain⟩ := window_chunks u.actions sub one sym
    a.params.large (a.params.lower.trans grow) high (dim.trans grow)
    shift pay inside sep many (fun i _ => u.contract i)
    pos pos room a.wp len last prod a.reach a.slack a.small a.allow
    a.ind dims le_rfl a.pr a.start a.first a.vg a.wage rich
  have useP : (P+P)*2^(t^8) ≤ P^3 :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans a.wide
  have bound := closed_cell (c:=d) (b:=f) shift
    (fun U z => halt U (z.trans (pow_subset_pow_right one useP)))
    (fun _ i => (u.actions.word sub fixed i).mono a.short) subT sepT sh
  have upper := gain.trans (Nat.pow_le_pow_left bound (cardRate t^z))
  rw [← pow_mul] at upper
  have fail := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp upper
  apply room₀.not_ge
  exact fail.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ size) _))

end Front
end BGT.Gap.Power.Rotations
