/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhMassScale
public import PowerGap.FrontTwentySeventhMassFrame
public import PowerGap.FrontTwentySeventhMassTravel
public import PowerGap.FrontTwentySeventhMassSlots

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Recover both the motion bound and the improved marginal bound from the same contraction. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {D : Finset (Rot E)} {τ : ℝ}

theorem TwoIndex.band (h : TwoIndex i j)
    (flat : SliceFlat (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ u) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, u j ∈ P) (en : ∑ k, ‖u k‖^2 ≤ 1)
    (move : Steady D b₀ u (20*δ))
    (big : 80000 ≤ τ) (dp : 0 < (finrank ℝ E:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ τ)
    (ep : 0 < η) (high : η^2 ≤ purity (splitSet o D₀) u)
    (q : 1 ≤ η^3*τ) (nn : 0 ≤ δ) :
    ∃ (v : (Twin o → D₀) → E) (y : ((↥o → D₀) × D₀) × D₀ → E ⊗[ℝ] E) (c : ℝ),
      Listed (leading i) b₀ v (h.rest D₀) y ∧ (∀ j, v j ∈ P) ∧ (∑ j, ‖v j‖^2 ≤ 1) ∧
      Steady D b₀ v (τ^20*δ) ∧ TripleFlat y (c*(3/(finrank ℝ E:ℝ))) ∧
      (purity (splitSet o D₀) u)^3 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 ∧
      η^3*c^2 ≤ 16*(finrank ℝ E:ℝ)*‖raw y‖^2 := by
  have mix := h.mixing b₀ en
  have l := h.listed b₀ u
  have a := twin_norm b₀ o u (rowBasis (Twin o) D₀)
  rw [pack_norm] at a
  have m : ∑ f, ‖twinRows b₀ o u f‖^2 ≤ 1 :=
    a.le.trans ((purity_le _ u).trans (pow_le_one₀ (by positivity) en))
  have p : 0 < purity (splitSet o D₀) u := lt_of_lt_of_le (by positivity) high
  refine l.band (twin_support support b₀ o) ((move.twin en o).relax (by linarith)) m
    (fun _ bp cost => h.slots_twice b₀ bp cost en flat)
    (mix.slots (by positivity) flat across) ep high
    (mix.moment (h.retained b₀ u).le (l.energy.symm.trans a) p) big dp dim q nn

end

/-! Allow the two rescaling bounds to use different powers. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

theorem mass_pay_weak {w d m : ℝ} {i j k : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i ≤ a) (nn : 0 ≤ w) (dn : 0 ≤ d) (mn : 0 ≤ m)
    (cost : a^j*w ≤ 16*d*m) (room : i*j < k) :
    w ≤ d*power t k*m := by
  have v := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (invPower_pos big i).le high j) nn).trans cost
  rw [invPower_pow,invPower,inv_mul_le_iff₀ (power_pos big _)] at v
  calc
    _ ≤ power t (i*j)*(16*d*m) := v
    _ = d*(16*power t (i*j))*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (power_gain big room (by norm_num)) dn) mn

theorem mass_normalize_band {d m c : ℝ} {i j k h : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i < a) (dp : 0 < d) (mn : 0 ≤ m)
    (cost : a^3 ≤ 16*d*m) (light : (invPower t h)^3*c^2 ≤ 16*d*m)
    (r : i*3 < k) (s : h*3 < j) :
    ∃ e : ℝ, 0 < e ∧ e^2*m = 1 ∧ e^2 ≤ d*power t k ∧ (e*c)^2 ≤ d*power t j := by
  have p := mass_pay_weak big high.le zero_le_one dp.le mn (by rwa [mul_one]) r
  obtain ⟨e,h,b,l⟩ := normalization (mul_pos dp (power_pos big k)) p
  refine ⟨e,h,b,l,?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mass_pay_weak big le_rfl (sq_nonneg c) dp.le mn light s)
    (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,b,mul_one]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
