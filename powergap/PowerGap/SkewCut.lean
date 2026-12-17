/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankError

/-! A skew-adjoint approximate commutant is either small up to low rank or yields an almost fixed complex structure on a subspace of small codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I} {A : I → Rot E} {r : ℕ}
  {D Y Q : E →L[ℝ] E} {P : Submodule ℝ E} {τ g ε : ℝ}

def Fixed (s : Finset I) (A : I → Rot E) (Y : E →L[ℝ] E) (ε : ℝ) : Prop :=
  ∀ i ∈ s, commError Y (A i) ≤ ε

def cutError (d : ℕ) (g ε : ℝ) := (d:ℝ)^2 * (g⁻¹ * (2*ε))
def polarError (d : ℕ) (g ε : ℝ) := (d:ℝ)^2 * ((g^3)⁻¹ * (2*ε)) + ε*g⁻¹

theorem HighCut.tiny (cut : HighCut (adjoint Y*Y) P Q g) :
    ‖Y * Pᗮ.starProjection‖ ≤ √((finrank ℝ E : ℝ)*g) := by
  apply Real.le_sqrt_of_sq_le
  rw [← norm_gram,transpose_mul,proj_adj,mul_assoc,← mul_assoc (adjoint Y)]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans cut.lower)

theorem HighCut.estimates (cut : HighCut (adjoint Y*Y) P Q g)
    (gp : 0 < g) (bound : ‖Y‖ ≤ 1) (h : Fixed s A Y ε) :
    Fixed s A P.starProjection (cutError (finrank ℝ E) g ε) ∧
    Fixed s A (Y*Q) (polarError (finrank ℝ E) g ε) := by
  constructor
  · intro i hi
    refine (cut.proj (op (A i))).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (commError_gram bound (h i hi)) (by positivity)) (by positivity)
  intro i hi
  have q : commError Q (A i) ≤ (finrank ℝ E : ℝ)^2 * ((g^3)⁻¹*(2*ε)) :=
    (cut.multiplier _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (commError_gram bound (h _ hi)) (by positivity)) (by positivity))
  simpa only [one_mul,polarError] using commError_mul (h i hi) q bound cut.bound

structure Extension (s : Finset I) (A : I → Rot E) (r : ℕ) (g ε : ℝ)
    (P : Submodule ℝ E) (J : E →L[ℝ] E) : Prop where
  small : finrank ℝ Pᗮ < r
  skew : ComplexOn P J
  proj : Fixed s A P.starProjection (cutError (finrank ℝ E) g ε)
  structure_fixed : Fixed s A J (polarError (finrank ℝ E) g ε)

theorem Rigid.skew (hard : Rigid s (fun i => op (A i)) r τ)
    (gp : 0 < g) (small : g ≤ 1) (fit : cutError (finrank ℝ E) g ε ≤ τ)
    (skew : adjoint Y = -Y) (bound : ‖Y‖ ≤ 1) (fixed : Fixed s A Y ε) :
    RankError Y r (√((finrank ℝ E : ℝ)*g)) ∨
      ∃ P J, Extension s A r g ε P J ∧
        ∀ K : E →L[ℝ] E, Y*K = -(K*Y) →
          P.starProjection*K = K*P.starProjection ∧ J*K = -(K*J) := by
  obtain ⟨P,Q,cut⟩ := gram_cut Y gp small
  obtain ⟨p,j⟩ := cut.estimates gp bound fixed
  rcases hard P (fun i hi => (p i hi).trans fit) with low|high
  · exact Or.inl (rankError_domain low.le cut.tiny)
  exact Or.inr ⟨P,Y*Q,⟨high,cut.skew skew,p,j⟩,fun _ anti => cut.anti skew anti⟩

end BGT.Gap.Power.Rotations
