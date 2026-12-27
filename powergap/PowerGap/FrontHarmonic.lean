/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontHarmonicScale

/-! A harmonic matrix supported on the large complement is uniformly near a low-rank matrix. -/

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


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


theorem Selected.harmonic (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (n : ‖vec W‖ ≤ 1)
    (move : Fixed (relatives v B) id W (testScale t * rankTime t k η i))
    (harm : PairHarmonic J K (vec W)) (supp : Pᗮ.starProjection*W = W) :
    ApproxRank W (t^31500000) (9*(power t 11200000)⁻¹) := by
  obtain ⟨a,e,f,g,h⟩ := d.scalar z cap stop sub n move
  obtain ⟨dim,fit,tiny⟩ := z.mass_scale
  have l := z.room.2.2.1
  have r := d.rank
  exact harmonic_rank (z.units.scaled a e f g) (by omega) (harm a e f g)
    n supp h dim fit tiny


end Front
end BGT.Gap.Power.Rotations
