/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnPoint

/-! Starting from the angular rank test, with the projected trace. -/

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

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}


open Sketch.Spectrum

theorem projected_mass [Nontrivial E] (big : 120000000 ≤ t)
    (r : finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E) : 1/2 ≤ tau P.starProjection := by
  have h := invPower_tiny (by omega : 6000001 ≤ t) (by decide : 1 ≤ 50000)
  rw [invPower,power,Nat.cast_pow] at h
  exact le_trans (by linarith only [h]) (projection_lower r (by omega))

theorem start_count {d : ℕ} (big : 120000000 ≤ t) (p : 0 < d) :
    2^(d*t^27180080)*2^84 ≤ 2^(d*t^27187899) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have a := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega : 0 < t)
    (by decide : 27180080+1 ≤ 27187899))
  rw [pow_succ,← mul_assoc] at a
  have l : 0 < d*t^27180080 := Nat.mul_pos p (pow_pos (by omega) _)
  exact le_trans (by nlinarith only [l, big]) a

theorem FamilyRules.start [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11))
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^58260000)
    (r : finrank ℝ Pᗮ*t^50000 ≤ finrank ℝ E)
    (size : 2^(finrank ℝ E*t^27187899) < A₁.card) :
    ∃ X ∈ A₁, ∃ Y ∈ A₁, ¬ Resonance J (t^13200000) (X⁻¹*Y) ∧
      invPower t 15560001 ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  obtain ⟨B,a,b,c⟩ := h.thin s e
  have l := projected_mass big r
  have v := lt_of_lt_of_le (lt_of_le_of_lt (start_count big finrank_pos) size) c
  have u : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*t^58260000 := by
    rw [finrank_tensorProduct]
    exact Nat.mul_le_mul_left _ dim
  obtain ⟨X,x,Y,y,_,d,f⟩ := detect_pair big s B id (h.restrict a).safe b
    (fun U => scaledPoint P (op U*P.starProjection))
    (fun U _ => scaled_unit (lt_of_lt_of_le (by norm_num) l) U) dim u
    (Nat.lt_of_mul_lt_mul_right v)
  refine ⟨X,a x,Y,a y,d,?_⟩
  have p : 0 < tau P.starProjection := by linarith only [l]
  rw [scaled_pair,abs_mul,abs_of_pos (inv_pos.mpr p),lt_inv_mul_iff₀ p] at f
  have w : 6000001 ≤ t := by omega
  have g := invPower_gain w (by decide : 15560000 < 15560001) (by norm_num : (2:ℝ) ≤ 6000001)
  linarith only [g,f,mul_le_mul_of_nonneg_right l (invPower_pos w 15560000).le]

end Front
end BGT.Gap.Power.Rotations
