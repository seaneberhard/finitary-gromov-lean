/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldRanks

/-! Every affordable subfamily admits a common scalar-compatible exceptional subspace. -/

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

theorem Chosen.capture (u : Shrink v₁ v₂ (2^(t^81122800))) (small : k+30 ≤ t) :
    ∃ P : Submodule ℝ E', finrank ℝ P ≤ t^53935000 ∧ forbidden J₁ K₁ P = P ∧
      Fixed (relatives v₂ D₁) id P.starProjection
        (st.frames.track h*(tower t 22830000)^(k+30)) ∧
      Captures (relatives v₂ D₁) id (t^53935000)
        (st.frames.track h*(tower t 22830000)^k)
        ((tower t 22830000)⁻¹+(tower t 22830000)⁻¹) P := by
  have left : Central v₂ D₁ J₁ := fun _ hi => cut.left _ (u.1 hi)
  have right : Central v₂ D₁ K₁ := fun _ hi => cut.right _ (u.1 hi)
  have cast : ((2^(t^22830000):ℕ):ℝ) = tower t 22830000 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,tower]
  obtain ⟨rk,dim,test⟩ := cut.limits
  obtain ⟨e,f⟩ := cut.limit small
  have z := field_capture cut.units (fun _ v => central_rel left v)
    (fun _ v => central_rel right v) (cut.rigid u) rk
    (m:=2^(t^22830000)) (by rw [cast]; exact tower_big st.powers.1 _ (by decide))
    (by rw [cast]; exact dim) (mul_nonneg cut.time.1.le
      (pow_nonneg (tower_pos _ 22830000).le k)) (by rw [cast]; exact e.trans (f.trans test))
  rw [cast] at z
  obtain ⟨P,a,b,c,d⟩ := z
  exact ⟨P,a,b,fun X hx => (c _ hx).trans e,d⟩


end Front
end BGT.Gap.Power.Rotations
