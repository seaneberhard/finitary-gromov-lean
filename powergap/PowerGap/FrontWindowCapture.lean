/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRankWindow

/-! One nearly fixed field space works for all later tests on a further family. It contains the initially chosen space exactly. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


structure Extension (J K : E →L[ℝ] E) (D : Finset (Rot E)) (P C : Submodule ℝ E)
    (r N : ℕ) (η σ δ : ℝ) : Prop where
  le : P ≤ C
  rank : finrank ℝ C ≤ r
  added : N*finrank ℝ (extra P C) ≤ r
  field : forbidden J K C = C
  fixed : Fixed D id C.starProjection σ
  cap : Captures D id r η δ C

theorem WindowAt.capture (a : WindowAt s B J K r b N θ i u P)
    (cut : Shrink u v (2^b)) (jk : ScalarList J K)
    (left : Central s B J) (right : Central s B K)
    (hard : Rigid (relatives v B) (fun U => op U) r ρ) (size : 5*r ≤ finrank ℝ E)
    (big : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (ep : 0 ≤ η) (low : θ i ≤ η) (high : 9*((m:ℝ)^30*η) ≤ θ (i+1))
    (upper : θ (i+1) ≤ ρ) :
    ∃ C, Extension J K (relatives v B) P C r N η (θ (i+1))
      (3*((m:ℝ)⁻¹+(m:ℝ)⁻¹)) := by
  have one : 1 ≤ (m:ℝ) := by linarith
  have p := a.sub.1
  have l : Central v B J := fun _ h => left _ (p (cut.1 h))
  have k : Central v B K := fun _ h => right _ (p (cut.1 h))
  have e : η ≤ (m:ℝ)^30*η := le_mul_of_one_le_left ep (one_le_pow₀ one)
  have g : (m:ℝ)^30*η ≤ θ (i+1) := by linarith
  obtain ⟨Q,rk,f,fix,cap⟩ := field_capture jk (fun _ x => central_rel l x)
    (fun _ x => central_rel k x) hard size big dim ep (g.trans upper)
  have fp : Fixed (relatives v B) id P.starProjection η :=
    fun _ x => (a.fixed _ (rel_sub cut.1 x)).trans low
  have num := inv_small big (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at num
  have near := contained cap (by positivity) (by linarith only [num]) a.rank fp
  have mn := near.merge_rank.trans rk
  have field := merge_field jk a.field f
  have fixed : Fixed (relatives v B) id (mergeSpace P Q).starProjection (θ (i+1)) :=
    fun _ x => (near.merge_fixed (ep.trans e) (fun _ y => (fp _ y).trans e) fix _ x).trans high
  refine ⟨mergeSpace P Q,le_sup_left,mn,?_,field,fixed,near.merge_capture cap⟩
  apply a.next v cut _ mn field fixed
  exact (finrank_add_inf_finrank_orthogonal (show P ≤ mergeSpace P Q from le_sup_left)).le

end Front
end BGT.Gap.Power.Rotations
