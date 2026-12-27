/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerChoice

/-! A power of high quality preserves the trace, with no return at one or two. -/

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

omit [DecidableEq (Rot E)]


open Sketch.Spectrum

theorem GoodPower.strengths [Nontrivial E] (h : GoodPower J P X t k)
    (big : 120000000 ≤ t) (clear : ¬ Resonance J (t^13200000) X) :
    strength P X 1 ≤ strength P X k ∧ invPower t 6600000 ≤ strength P X k ∧
      bias J (X^k) ≤ 1/100 ∧ bias J ((X^k)^2) ≤ 1/100 := by
  obtain ⟨_,_,u,v,_⟩ := h
  have m : 0 < (orderCap t:ℝ) := Nat.cast_pos.mpr (pow_pos (by omega : 0 < t) _)
  have w : (3:ℝ) ≤ (↑(t^18:ℕ):ℝ)^3 := by
    exact_mod_cast (show 3 ≤ (t^18)^3 from
      le_trans (by omega : 3 ≤ t) ((Nat.le_self_pow (by decide) t).trans
        (Nat.le_self_pow (by decide) _)))
  have z : localOrder (returns J X) (orderCap t) 1=orderCap t :=
    initial_order (fun j jp jj h => clear ⟨j,mem_Icc.mpr ⟨jp,jj⟩,h⟩)
  unfold quality at u v
  rw [z] at u
  have r := (strength_unit P X k).1
  have l := (strength_unit P X k).2
  have d := w.trans v
  have a : 2 < localOrder (returns J X) (orderCap t) k := by
    have f := d.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ r l))
    exact lt_of_lt_of_le (by decide : 2 < 3) (by exact_mod_cast f)
  have b := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (local_bound (returns J X) (orderCap t) k)) (sq_nonneg (strength P X k))
  refine ⟨le_of_sq_le_sq (le_of_mul_le_mul_left (u.trans b) m) r,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ r
    apply le_of_mul_le_mul_left _ m
    unfold orderCap at m
    rw [sq (invPower t _),invPower_mul,invPower,power,orderCap,
      show 6600000+6600000=13200000 by decide,mul_inv_cancel₀ m.ne']
    exact le_trans (by norm_num : (1:ℝ) ≤ 3) (d.trans b)
  · have g := local_clear (by decide : 0 < 1) (lt_trans (by decide : 1 < 2) a)
    rw [mul_one] at g
    exact le_of_not_gt g
  rw [← pow_mul]
  exact le_of_not_gt (local_clear (by decide) a)

end Front
end BGT.Gap.Power.Rotations
