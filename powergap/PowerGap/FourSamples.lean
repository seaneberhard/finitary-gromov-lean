/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RecoveryStep

/-! Apply four sampling rounds to the successive remaining spaces. Only the final remaining space itself has to be recorded. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

variable {θ ε : ℝ}

open ContinuousLinearMap
variable {H : Submodule ℝ F}

variable {U₀ W₀ : Submodule ℝ F} {Y : Finset (Rot F)} {j : ℕ}

variable [Nontrivial F]
omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] [FiniteDimensional ℝ F] in
theorem recovery_rank (big : 6000001 ≤ t) (dim : finrank ℝ F ≤ t^300000)
    (a : (finrank ℝ H:ℝ) ≤ dR F*invPower t 6600) :
    finrank ℝ H ≤ t^293589 := by
  have v : dR F ≤ power t 300000 := Nat.cast_le.mpr dim
  refine Nat.cast_le (α := ℝ) |>.mp (a.trans ?_)
  rw [invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
  change dR F ≤ power t 293589*power t 6600
  rw [power_mul]
  exact v.trans (power_mono big (by decide))

theorem Selected.adaptive_record (s : Selected big k u B ν x M T)
    (v : k*t^280668 < t^300000)
    (deg : ∀ H : Submodule ℝ F, ∀ e : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F,
      arraySq (dyadArray e (projected H (kept ν t x M T))) ≤
      invPower t 8500*meanSq (projected H (kept ν t x M T))) :
    ∃ H U₀ : Submodule ℝ F, finrank ℝ (U₀ ⊔ H : Submodule ℝ F) ≤ t^293590 ∧
      Recovers t (relatives u B) H U₀ 120000 := by
  let J := Fin (t^293589)
  let : NeZero (t^293589) := ⟨(pow_pos (by omega : 0 < t) _).ne'⟩
  let b : OrthonormalBasis J ℝ (EuclideanSpace ℝ J) := EuclideanSpace.basisFun _ _
  have nc : Fintype.card J = t^293589 := Fintype.card_fin _
  have d : (finrank ℝ Tᗮ:ℝ) ≤ dR F*invPower t 0 := by
    rw [invPower,power,pow_zero,Nat.cast_one,inv_one,mul_one]
    exact Nat.cast_le.mpr Tᗮ.finrank_le
  obtain ⟨H₁,U₁,h₁,d₁,l₁,r₁⟩ := s.recovery_step b nc v deg (i := 600000) (by decide)
    (by decide) le_rfl d (recover_zero big _ _ _)
  obtain ⟨H₂,U₂,h₂,d₂,l₂,r₂⟩ := s.recovery_step b nc v deg (i := 440000) (by decide)
    (by decide) h₁ d₁ r₁
  obtain ⟨H₃,U₃,h₃,d₃,l₃,r₃⟩ := s.recovery_step b nc v deg (i := 280000) (by decide)
    (by decide) h₂ d₂ r₂
  obtain ⟨H₄,U₄,_,d₄,l₄,r₄⟩ := s.recovery_step b nc v deg (i := 120000) (by decide)
    (by decide) h₃ d₃ r₃
  refine ⟨H₄,U₄,?_,r₄⟩
  have g := recovery_rank big s.family.dim d₄
  have t₀ := s.cut.rank
  have p := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 280668 ≤ 293589)
  have h := finrank_sup_add_finrank_inf_eq U₄ H₄
  have w : 7*t^293589 ≤ t^293590 := by
    rw [pow_succ' t 293589]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem Selected.adaptive_price (s : Selected big k u B ν x M T)
    (v : k*t^280668 < t^300000) {ρ : ℝ} (r : 1/10000 ≤ ρ)
    (deg : ∀ H : Submodule ℝ F, ∀ e : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F,
      arraySq (dyadArray e (projected H (kept ν t x M T))) ≤
      invPower t 8500*meanSq (projected H (kept ν t x M T))) :
    price u B ρ ≤ 2^(finrank ℝ F*t^293595) := by
  obtain ⟨H,U₀,d,m⟩ := s.adaptive_record v deg
  exact controlled_price big s.family.dim d r (fun _ => m.final big)

end Sketch
end BGT.Gap.Power.Rotations
