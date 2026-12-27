/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyStart

/-! The initial energy of any nonempty set of the chosen conjugates. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}


theorem seed_algebra (big : 120000000 ≤ t) (lo : k ≤ 40000000)
    (h : invPower t k ≤ a+(tower t 10000)⁻¹) : invPower t (k+k+1) ≤ a^2 := by
  have g : 6000001 ≤ t := by omega
  have u : (tower t 10000)⁻¹ ≤ invPower t 100000000 :=
    (inv_step big (by decide : 4 ≤ 10000)).trans (energy_precision big)
  have v := invPower_gain g (by omega : k < 100000000) (by norm_num : (2:ℝ) ≤ 6000001)
  have w := invPower_gain g (by omega : k+k < k+k+1) (by norm_num : (4:ℝ) ≤ 6000001)
  rw [← invPower_mul t k k] at w
  have e : invPower t k ≤ 2*a := by linarith only [u,h,v]
  linarith only [w,pow_le_pow_left₀ (invPower_pos g _).le e 2]

theorem Shield.seed [Nontrivial E] (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (one : 1 ∈ D)
    (u : A₁ ⊆ normalRange D T q n)
    (r : A₂ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (ne : A₂.Nonempty)
    (lo : k ≤ 40000000) (h : invPower t k ≤ |tau (P.starProjection*op X)|) :
    invPower t (k+k+1) ≤ level P A₂ := by
  have b : n*q ≤ heightN t 500000*n*q :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (height_pos _ _))
  refine seed_algebra big lo (h.trans (projected_mean ne ?_))
  intro Y y
  obtain ⟨U,p,rfl⟩ := mem_image.mp (r y)
  have e := pow_subset_pow_right one b (in_range.mp (u p)).1
  exact projected_turn (v.fix U e) X

end Front
end BGT.Gap.Power.Rotations
