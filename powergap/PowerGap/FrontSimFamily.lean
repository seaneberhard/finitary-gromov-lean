/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCommonScale

/-! One separated family for all nearly fixed exceptional spaces, including spaces chosen after the family. -/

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

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

variable {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {M N : E' →ₗᵢ[ℝ] E} {J₁ K₁ : E' →L[ℝ] E'}
  {v₁ v₂ : Finset ↥G} {D₁ : ↥G → Rot E'} {st : Stage t w G W s₀ B₀ L R δ ρ}

variable (cut : Chosen st h v₁ D₁ M N J₁ K₁)
include cut


variable [DecidableEq (Rot E')]

theorem Chosen.simultaneous (u : Shrink v₁ v₂ (2^(t^81122800))) (small : k+30 ≤ t) :
    let p := duration_p t w 18
    let c := tower t 22830000
    let D := relatives v₂ D₁
    ∃ (P : Submodule ℝ E') (T : Finset (Rot E')), finrank ℝ P ≤ t^53935000 ∧
      forbidden J₁ K₁ P = P ∧
      Fixed D id P.starProjection (st.frames.track h*c^(k+30)) ∧
      Captures D id (t^53935000) (st.frames.track h*c^k) (c⁻¹+c⁻¹) P ∧
      T ⊆ D^(p^4) ∧ UDSeparated T (1/20000) ∧
      2^(finrank ℝ E'*t^27187900) < T.card ∧
      (∀ X ∈ T, ∀ v ∈ P, ‖X v-v‖ ≤ ((p:ℝ)^6)⁻¹*‖v‖) ∧
      ∀ Q : Submodule ℝ E', 2*finrank ℝ Q ≤ finrank ℝ E' →
        Fixed D id Q.starProjection (st.frames.track h*c^k) →
          ∀ X ∈ T, ∀ v ∈ Q, ‖X v-v‖ ≤ 5*c⁻¹*‖v‖ := by
  obtain ⟨P,rk,m,fix,g⟩ := cut.capture u small
  have reserve := cut.reserve small
  obtain ⟨T,e,d,n,a⟩ := cut.quiet u
    (rk.trans (Nat.pow_le_pow_right st.powers.2.1 (by decide)))
    (fun _ hi => (fix _ hi).trans reserve)
  refine ⟨P,T,rk,m,fix,g,e,d,n,a,?_⟩
  intro Q low f X hx v hv
  have r := small_fixed (cut.rigid u) ((cut.reserve (by omega : k ≤ t)).trans cut.limits.2.2) low f
  have pos := tower_pos t 22830000
  exact (Front.simultaneous g (by positivity) (by positivity) r f (a _ hx) v hv).trans
    (mul_le_mul_of_nonneg_right cut.probe.2 (norm_nonneg _))


end Front
end BGT.Gap.Power.Rotations
