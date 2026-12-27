/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontExponents

/-! Uniform bounds valid simultaneously for every sufficiently accurate small corner of a counterexample. -/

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

variable {Q t u w z r a d : ℕ}

theorem Economy.mono [FiniteDimensional ℝ F] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} (m : Economy G p n j H) (up : H ≤ q) : Economy G p n j q := by
  constructor
  · intro I E _ _ _ _ s B L δ dim z acc lift
    exact (m.lifts s B L δ dim z acc lift).trans up
  intro I E _ _ _ s A B L R δ ρ σ ne mem tr dim z acc pos fit
  exact (m.corners s A B L R δ ρ σ ne mem tr dim z acc pos fit).trans
    (Nat.mul_le_mul_right _ up)

def Reduced (t r j a d w : ℕ) : Prop :=
  ∃ (i u : ℕ) (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (_ : DecidableEq (Rot F))
    (G : Finset (Rot F)) (C : Finset (F →L[ℝ] F)), i < j ∧ AtScale t r i u ∧
      Case G C (2^(t^a)) (t^d) (u^(2*r)) (u^(2*r+4)) ∧
      t^51000000 < finrank ℝ F ∧
      Economy G (2^(t^(17*w))) (t^51000000) (t^20) (2^(u^(2*r-10)))

theorem Trouble.reduced (bad : Trouble t r j a d)
    (h : Prior Q w z) (big : 4 ≤ t) (floor : Q ≤ t) (lo : 20 < 17*w)
    (room : 17*w < a) (save : 19*z+30 ≤ 2*r) (cap : 2*r+4 ≤ 19*(z+4)) :
    Reduced t r j a d w := by
  obtain ⟨i,u,F,f,g,m,e,G,C,hi,scale,v⟩ := bad
  have base := scale.lower
  have pilot : CoveredProducts (2^(t^(17*w))) (t^51000000) (2^(u^(19*z))) (u^(19*(z+4))) :=
    h.at_scale big floor base
  have count : u^(2*r+4) ≤ u^(19*(z+4)) := Nat.pow_le_pow_right (by omega) cap
  have budget : 2^(u^(19*z)) ≤ (2:ℕ)^(u^(2*r)) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega))
  have pl : 2 ≤ (2:ℕ)^(t^(17*w)) := Nat.le_self_pow (by positivity) _
  have len : 2^(t^(17*w)) ≤ (2:ℕ)^(t^a) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) room.le)
  refine ⟨i,u,F,f,g,m,e,G,C,hi,scale,v,v.large pilot count budget (by positivity) len,?_⟩
  exact (economy pilot v.full.2 (v.num.trans (Nat.pow_le_pow_right (by decide) count))
    pl (scale_space big room) (scale_mesh big lo)).mono (scale_price big base save)

end Front
end BGT.Gap.Power.Rotations
