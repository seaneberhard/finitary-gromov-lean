/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramRemoval
public import PowerGap.GramDisplacement
public import PowerGap.GramVector

/-! The simultaneous family of all small reduced matrices passes the contraction tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 1200000

variable {t n h : ℕ} {big : 600001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

def Tested (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (H : ℕ) (ε : ℝ) (T : (I → D) → ℝ) :=
  ∀ S : Finset I, S.card ≤ H → ∀ i : S,
    pureCut q S T ≤ 8*links b J K (.inl i) (doubled q S T) + ε

theorem tests [Nonempty D] {H : ℕ} (a : Ready big n h l U J K)
    (ord : 2*H ≤ t^15000) (rank : finrank ℝ Q ≤ t^199100)
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^199100)
      (scalarTrack t n h*tower t 114150) (tower t 114030)⁻¹ Q)
    {T : (I → D) → ℝ} (norm : energy T ≤ 1)
    (fix : ∀ V ∈ relatives l U,
      4*energy (fun x => T x - turn b V T x) ≤ (scalarTrack t n h*tower t 114149)^2) :
    Tested b J K q H (tower t 19000)⁻¹ T := by
  intro S g i
  let c := EuclideanSpace.basisFun (S ⊕ S → D) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^15000 := by
    rw [Fintype.card_sum,Fintype.card_coe]
    omega
  have d : ‖vector c (reduced S T)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [vector_size,one_pow]
    exact reduced_small norm S
  have w (V) (v : V ∈ relatives l U) :
      ‖vector c (reduced S T) - liftRot b c V (vector c (reduced S T))‖ ≤
      scalarTrack t n h*tower t 114149 := by
    apply le_of_sq_le_sq _
      (mul_nonneg ((stage_δ big n).le.trans (track_base big n h)) (tower_pos _ _).le)
    rw [vector_motion]
    exact (reduced_motion _ _ norm S).trans (fix V v)
  have e := removal c a size (.inl i) rank good captures _ d w
  rw [purity_eq_energy]
  simpa only [vector_at,reduced_shadow] using e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
