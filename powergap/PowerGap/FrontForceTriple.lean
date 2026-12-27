/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOneVariance

/-! A tensor meeting the sign and harmonicity conditions has a large three-slot marginal. -/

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

theorem Selected.force_triple (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : ∀ a, moves (relatives u B) (fun U => congrIsometry U U)
      (reframe (Sketch.splitAt a D₀) b₀ x) (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (spread : Spread (t^53935000) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η (k+1)))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η (k+1))) :
    ∃ o : Finset Ω, o.card = 2 ∧ invPower t 4600000 <
      purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) := by
  have hi := (rank_range (k:=k) z.big z.room.2.1.le (Nat.succ_le_of_lt d.step)).2
  have fix : Fixed (relatives u B) id C.starProjection (clockAt t η (k+1)) :=
    fun _ h => (ext.fixed _ h).trans hi
  refine (z.low_orders (d.keep z.room.1 le_rfl d.same) (by omega : k+1+36 ≤ t) ord
    ext.rank fix al en spread first test).resolve_left ?_
  rintro ⟨o,h,lt⟩
  exact lt.not_ge (d.one_variance z (by omega) ext al en support harm move o h)

end Front
end BGT.Gap.Power.Rotations
