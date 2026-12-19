/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceAction

/-! A single nearly fixed tensor cannot be harmonic in every pair involving the distinguished slot while its first covariance is flat. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1200000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

def FirstHarmonic (J K : E →L[ℝ] E) (T : E ⊗[ℝ] F) :=
  ∀ j : I, ∀ y, PairHarmonic J K
    (reframe (splitAt j D) b (fun x => mat T (c x)) y)

theorem regroup_moves (s : Finset (Rot E))
    (f : ∀ V ∈ s, 2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε) (j : I) :
    moves s (fun V => congrIsometry V V) (reframe (splitAt j D) b v) ε := by
  let W := EuclideanSpace ℝ ({i // i ≠ j} → D)
  let d : OrthonormalBasis ({i // i ≠ j} → D) ℝ W :=
    EuclideanSpace.basisFun _ _
  refine ⟨W,inferInstance,inferInstance,inferInstance,d,fun V hV => ⟨liftRot b d V,?_⟩⟩
  refine le_trans ?_ (f V hV)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact ((slice_displacement j b d v V).trans (displacement b c v V).symm).le

variable {t i h : ℕ} {big : 600001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

theorem no_flat (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^15000)
    (norm : ‖T‖ = 1) (flat : (finrank ℝ E : ℝ)*‖marginal T‖ ≤ 10)
    (harm : FirstHarmonic b c J K T) :
    ∃ V ∈ relatives s U,
      scalarTrack t i h*tower t 109190 < 2*‖T-rotateFirst b c V T‖ := by
  by_contra! fixed
  let v := fun x => mat T (c x)
  have p : pack c v = T := rebuild c _
  have m : ∑ x, ‖v x‖^2 = 1 := by rw [← pack_norm c,p,norm,one_pow]
  have f (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ scalarTrack t i h*tower t 109190 := by
    rw [p]
    exact fixed V hV
  rw [← p,pack_cov] at flat
  exact no_sample a ord m flat ⟨F,inferInstance,inferInstance,inferInstance,c,fun V hV => ⟨liftRot b c V,f V hV⟩⟩
    (fun V hV => tracked b c v V (f V hV)) (regroup_moves b c _ f) harm

end Sketch
end BGT.Gap.Power.Rotations
