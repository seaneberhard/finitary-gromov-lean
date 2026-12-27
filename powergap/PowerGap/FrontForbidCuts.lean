/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSteadyTriple

/-! The second sign test needs no harmonicity assumption and uses the identity projection. -/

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


omit [FiniteDimensional ℝ E] [DecidableEq Ω] [DecidableEq (Rot E)] [Nonempty D₀] [Fintype Ω] in
theorem full_screen (x : (Ω → D₀) → E) (o : Finset Ω) :
    screened univ o ((⊥ : Submodule ℝ E)ᗮ.starProjection ∘ x) = x := by
  ext i
  simp [screened,walshMask,gate,starProjection_eq_self_iff]

theorem Selected.forbid_cuts (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+37 ≤ t)
    (sub : Shrink u v (2^b))
    (en : ∑ j, ‖x j‖^2 = 1)
    (supp : ∀ j, x j ∈ Pᗮ)
    (move : Steady (relatives v B) b₀ x (passTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (flat : power t 31500000 * ‖mat (raw x)‖ ≤ 1/8)
    (cuts : ∀ o : Finset Ω, o.card = 1 ∨ o.card = 2 →
      purity (splitSet o D₀) x ≤ invPower t 31499699) : False := by
  have stop₀ : k+1 ≤ t := by omega
  have h := d.wide_spread z cap stop₀ sub (by rw [en];norm_num) en.le supp flat (move.first en.le)
  have e := move.relax (d.time_cost z stop₀).2.2.2.2
  have al : Aligned b₀ univ ⊥ := by intro i;simp [gate,starProjection_eq_self_iff]
  have a : Fixed (relatives v B) id (⊥ : Submodule ℝ E).starProjection (clockAt t η (k+1)) := by
    intro U _
    simp only [commError,starProjection_bot,zero_mul,mul_zero,sub_self,norm_zero]
    exact (z.positive _).le
  rcases z.low_orders (d.keep z.room.1 cap sub) (by omega : k+1+36 ≤ t)
    ord (by simp) a al en.le h (e.first en.le) e.tracks with ⟨o,k₀,f⟩|⟨o,k₀,f⟩
  · rw [full_screen] at f
    exact f.not_ge (cuts o (.inl k₀))
  rw [full_screen] at f
  exact f.not_ge ((cuts o (.inr k₀)).trans
    (invPower_mono (by have := z.big;omega) (by decide)))

end Front
end BGT.Gap.Power.Rotations
