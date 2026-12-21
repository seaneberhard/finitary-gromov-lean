/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandColumns

/-! Recover the ambient distance from actions on a subspace and its complement. -/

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
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

structure Both (P : Submodule ℝ E) (U : Rot E) (L : Rot P) (R : Rot Pᗮ) (ε : ℝ) : Prop where
  main : Shadows P.subtypeₗᵢ U L ε
  tail : Shadows Pᗮ.subtypeₗᵢ U R ε

section
omit [FiniteDimensional ℝ E]

theorem Both.mul (a : Both P U L R ε) (b : Both P V N T₀ δ) :
    Both P (U*V) (L*N) (R*T₀) (δ+ε) :=
  ⟨a.main.mul b.main,a.tail.mul b.tail⟩

theorem Both.inv (a : Both P U L R ε) : Both P U⁻¹ L⁻¹ R⁻¹ ε :=
  ⟨a.main.symm,a.tail.symm⟩

theorem Both.mono (a : Both P U L R ε) (h : ε ≤ δ) : Both P U L R δ :=
  ⟨shadows_relax a.main h,shadows_relax a.tail h⟩

theorem Both.one (P : Submodule ℝ E) (p : 0 ≤ ε) : Both P 1 1 1 ε := by
  constructor <;> intro v <;> simp [mul_nonneg p (norm_nonneg _)]

theorem main_distance
    (a : Shadows P.subtypeₗᵢ U L ε) (b : Shadows P.subtypeₗᵢ V N ε)
    (h : ud L N ≤ δ) (v : P) :
    ‖U (v:E)-V (v:E)‖ ≤ (2*ε+δ)*‖v‖ := by
  have q := ((op L-op N).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  have t := three_distances (U (P.subtypeₗᵢ v)) (V (P.subtypeₗᵢ v))
    (P.subtypeₗᵢ (L v)) (P.subtypeₗᵢ (N v))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map] at t
  exact t.trans ((add_le_add (add_le_add (a v) q) (b v)).trans_eq (by ring))

end

theorem Both.distance (a : Both P U L R ε) (b : Both P V N T₀ ε) (p : 0 ≤ ε)
    (h : ud L N ≤ δ) (w : ud R T₀ ≤ σ) : ud U V ≤ 4*ε+δ+σ := by
  have d := (ud.nonneg _ _).trans h
  have g := (ud.nonneg _ _).trans w
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have t := main_distance a.main b.main h (P.orthogonalProjectionOnto x)
  have y := main_distance a.tail b.tail w (Pᗮ.orthogonalProjectionOnto x)
  have i := t.trans (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) (by positivity))
  have j := y.trans (mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le x) (by positivity))
  change ‖U x-V x‖ ≤ _
  calc
    _ = ‖(U (P.starProjection x)-V (P.starProjection x))+
        (U (Pᗮ.starProjection x)-V (Pᗮ.starProjection x))‖ := by
          rw [← add_sub_add_comm,← map_add,← map_add,starProjection_add_starProjection_orthogonal]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add i j).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations
