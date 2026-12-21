/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermPlane
public import PowerGap.TermSeed
public import PowerGap.TermBundle
public import PowerGap.LocalHypothesis

/-! The full high-dimensional cell estimate using the light word and the common plane. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable [DecidableEq (Rot E)]
  {F₀ G₀ : Finset (Rot P)}

variable {c : Finset (Finset (Spectrum.Axis P))}

variable {u t w e h : ℕ}
set_option exponentiation.threshold 120000000


omit [FiniteDimensional ℝ E] in
theorem term_sublength (one : 1 ∈ T) (u : ℕ) : T ⊆ (T^8)^(lastHorizon u) := by
  rw [← pow_mul]
  have g : 1 ≤ 8*lastHorizon u := by change 0 < 8*lastHorizon u;unfold lastHorizon;positivity
  simpa only [pow_one] using pow_subset_pow_right one g

set_option maxHeartbeats 800000 in
theorem terminal_cell [Nontrivial E]
    (p : TerminalSize u (finrank ℝ E) e h)
    (pilot : FastPilot u) (base : divisorBase ≤ u)
    (one : 1 ∈ T) (sym : T⁻¹ = T) (seed : W ∈ T)
    (light : Disc.AtLevel u 912000 W)
    (s : ScalarList J K)
    (centr : ∀ Y ∈ (T^8)^(lastHorizon u), J*op Y = op Y*J)
    (pl : ScalarPlane ((T^8)^(lastHorizon u)) (termSmall ((T^8)^(lastHorizon u)) u)
      J P r (termE u 904180))
    (small : r ≤ u^h)
    (sub : C ⊆ T) (a : Apart C (fixedR u))
    (y : ∀ V ∈ C, separation (turn W U) (turn W V) ≤ fixedS u) :
    C.card ≤ 2^(finrank ℝ E*u^1617999) := by
  classical
  have b := p.big
  have bound := pl.codim.trans (Nat.mul_le_mul_left 160 small)
  obtain ⟨rich,grow,width,low⟩ := p.prices bound
  have z := P.finrank_add_finrank_orthogonal
  let : Nontrivial P := finrank_pos_iff.mp (by omega : 0 < finrank ℝ P)
  have v := pl.terminal s centr low
  have a' : ∀ X ∈ T, commError P.starProjection X ≤ termE u 904180 :=
    fun _ x => pl.invariant _ (term_sublength one u x)
  have e := (termE_small b).2.2.1
  have q := termE_pos u 904180
  obtain ⟨L,l⟩ := plane_polar (a' _ seed) (by linarith only [e])
  have m := shadows_relax l (show 2*termE u 904180 ≤ 4*termE u 904180 by linarith only [q])
  obtain ⟨c,f,x,h⟩ := p.choose m light (a' _ seed) (by linarith only [e]) pilot
  obtain ⟨t,bt,lo,hi⟩ := terminal_log (divisorBase_log.trans base) primeCutoff_large
  have d := terminal_bundle one sym seed v a' m f x h bt lo hi p.dim rich grow width sub a y
  refine d.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [Nat.mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

end Sketch
end BGT.Gap.Power.Rotations
