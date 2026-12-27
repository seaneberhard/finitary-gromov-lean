/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontAscentData

/-! Apply finite backward counting to the action on all the light bands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

variable [DecidableEq ι]

open Growth.Sieve.Phases
variable {s₁ s₂ : Finset (BandGroup e π₀)} {d : ℕ}


theorem BandPlan.ascend [DecidableEq (BandGroup e π₀)] [Nonempty ι]
    (plan : BandPlan d n) (dim : Fintype.card ι = d)
    (miss : ((bandLoss π₀ n).card:ℝ) ≤ plan.c*d)
    (one : 1 ∈ s₁) (sym : ∀ x ∈ s₁, x⁻¹ ∈ s₁)
    (loc : ∀ U ⊆ s₁^plan.span,
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖) →
      (∀ x ∈ U, ∀ y ∈ U, ‖vec (bandOp e π₀ x-bandOp e π₀ y)‖^2 ≤ (27*plan.c)*d) →
      U.card ≤ 2^(plan.v*4))
    (sub : s₂ ⊆ s₁)
    (sep : ∀ x ∈ s₂, ∀ y ∈ s₂, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖) :
    s₂.card < 2^(plan.q 0) := by
  subst d
  let F := bandMotion e π₀
  refine F.from_blocks (Q:=bandSet π₀) (r:=lightIds π₀ n)
    (q:=plan.q) (K:=plan.K) (H:=plan.H)
    one sym (motion_stable e π₀) plan.hc plan.ha plan.hb plan.small plan.many
    plan.budget plan.jk plan.scale plan.dyadic plan.dim plan.enough plan.eta plan.pos
    ((band_id_bound _ _).trans plan.blocks) plan.fit plan.precision
    (plan.miss miss) ?_ plan.hp plan.hw plan.grid plan.last plan.cost plan.price
    plan.saving ?_ sub ?_
  · intro U hu ap sm
    apply loc U hu
    · intro x hx y hy ne
      rw [← motion_norm];exact ap x hx y hy ne
    · intro x hx y hy
      rw [← motion_square];exact sm x hx y hy
  · intro i hi b hb
    exact one_band_step b (plan.step i hi) (mem_filter.mp hb).2 plan.fine
  · intro x hx y hy ne
    rw [motion_norm];exact sep _ hx _ hy ne

end Front
end BGT.Gap.Power.Rotations
