/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Recovery

/-! One adaptive round. Spend the input columns, pass the rejected directions alone to the next round and retain a uniform recovery guarantee. -/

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
  {a r : ℝ} {x y z w g h : F}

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

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]
  {i : ℕ}

theorem Selected.recovery_step (s : Selected big k u B ν x M T)
    (b : OrthonormalBasis D ℝ X) (nc : Fintype.card D = t^293589) (v : k*t^280668 < t^300000)
    (deg : ∀ H : Submodule ℝ F, ∀ e : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F,
      arraySq (dyadArray e (projected H (kept ν t x M T))) ≤
      invPower t 8500*meanSq (projected H (kept ν t x M T)))
    (up : j ≤ 4950) (l : i ≤ 600000) (h : H ≤ Tᗮ)
    (d : (finrank ℝ H:ℝ) ≤ dR F*invPower t j)
    (prev : Recovers t (relatives u B) H U₀ (i+160000)) :
    ∃ H' U' : Submodule ℝ F, H' ≤ Tᗮ ∧ (finrank ℝ H':ℝ) ≤ dR F*invPower t (j+1650) ∧
      finrank ℝ U' ≤ finrank ℝ U₀ + t^293589 ∧ Recovers t (relatives u B) H' U' i := by
  obtain ⟨P,p,e⟩ := s.residual_sample b nc up d (deg H)
  obtain ⟨Q,q,m⟩ := s.residual_lower up h e
  let N := signedSample b (outerField (projected H (kept ν t x M T))) P
  let Z := captured H Q N
  let L := LinearMap.range (mat P).toLinearMap
  refine ⟨H ⊓ Zᗮ,U₀ ⊔ L,inf_le_left.trans h,
    (Nat.cast_le.mpr (remaining_rank (invPower_pos big _) m)).trans q,?_,?_⟩
  · have r := finrank_sup_add_finrank_inf_eq U₀ L
    have l : finrank ℝ L ≤ t^293589 := (LinearMap.finrank_range_le _).trans
      ((finrank_eq_card_basis b.toBasis).trans nc).le
    omega
  intro W w V a r z z₀
  exact s.smooth.residual_motion b v p (le_sup_right.trans w) a r z₀ l
    (prev W (le_sup_left.trans w) V a r z z₀) m

end Sketch
end BGT.Gap.Power.Rotations
