/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontArrayCost

/-! A nearly invariant harmonic tensor forces a large compressed three-slot covariance. -/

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


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


open CutGram
variable [DecidableEq Ω]


variable [Finite I]

theorem Selected.steady_triple (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (spread : Spread (t^53935000) (mat (raw x))) :
    ∃ o : Finset Ω, o.card = 2 ∧ invPower t 4600000 <
      purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) := by
  obtain ⟨_,a,b,c,f⟩ := d.time_cost z (by omega)
  have g := move.relax (a.trans (b.trans (c.trans f)))
  exact d.force_triple z stop ext al en support harm move.pairs ord spread
    (g.first en) g.tracks

end Front
end BGT.Gap.Power.Rotations
