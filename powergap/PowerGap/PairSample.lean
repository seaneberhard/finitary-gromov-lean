/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleCost

/-! Combining the two-slot obstruction with finite sign averaging at the selected dimension and tensor order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1200000
variable {X I D E : Type} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {t i h : ℕ} {big : 600001 ≤ t}
  {L : Type} [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E}

def moves {Y : Type} (s : Finset Y) (A : Y → Rot E) (v : X → E) (ε : ℝ) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (c : OrthonormalBasis X ℝ F),
    ∀ y ∈ s, ∃ W : Rot F, 2*‖pack c v-congrIsometry (A y) W (pack c v)‖ ≤ ε

omit [DecidableEq (Rot E)] in
theorem moves.comm {Y : Type} {u : Finset Y} {A : Y → Rot E} {v : X → E} {ε : ℝ}
    (a : moves u A v ε) (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    Fixed u A (mat (raw v)) ε := by
  intro y hy
  obtain ⟨F,_,_,_,b,z⟩ := a
  obtain ⟨W,q⟩ := z y hy
  rw [← pack_cov b]
  refine (marginal_comm ?_ (A y) W).trans q
  apply le_of_sq_le_sq _ zero_le_one
  rwa [pack_norm,one_pow]

theorem sample_from_pairs (a : Ready big i h s U J K) (b : OrthonormalBasis D ℝ E)
    (ord : Fintype.card I ≤ t^15000)
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : ∀ j : I,
      moves (relatives s U) (fun V => congrIsometry V V) (reframe (splitAt j D) b v)
        (scalarTrack t i h*tower t 109190))
    (harm : ∀ j : I, ∀ y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    ∃ u : I → Table (Fin (t^194000)) D,
      ‖sampled u v - raw v‖^2 ≤
        (power t 300517)⁻¹ * samplingScale (power t 300000) (finrank ℝ E) ∧
      padEnergy u v ≤ 4*Fintype.card (I → Fin (t^194000)) := by
  apply choose_lists big ord norm b a.rank a.dim flat
  intro j
  obtain ⟨F,_,_,_,c,k⟩ := fixed j
  exact slice_bound (splitAt j D) b c v a norm k flat (harm j)

end Sketch
end BGT.Gap.Power.Rotations
