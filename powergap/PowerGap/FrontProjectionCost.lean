/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFirstJoint

/-! Uniform space for pair insertions and first-slot projections over the full range of orders. -/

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


variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}


theorem FieldData.rank_ratio (z : FieldData t p s B J K η) (rank : finrank ℝ P ≤ t^53935000) :
    1000000 * (finrank ℝ P:ℝ) ≤ (finrank ℝ E:ℝ) := by
  have g := z.big
  have a : 1000000*finrank ℝ P ≤ finrank ℝ E :=
    (Nat.mul_le_mul (by omega : 1000000 ≤ t) rank).trans ((pow_succ' _ _).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by decide)).trans z.high.le))
  exact_mod_cast a

omit [DecidableEq Ω] in
theorem FieldData.insertion_cost (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^13350000) :
    2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ) ∧
    1000000 * (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ (finrank ℝ E:ℝ) := by
  have g := z.big
  have a : 6000001 ≤ t := by omega
  have units : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
    simpa only [UnitIndex,Fintype.card_fin] using
      (show (finrank ℝ (pairSpace J K):ℝ) ≤ 4 by exact_mod_cast pair_dim J K)
  have n : (Fintype.card (Ω × UnitIndex J K):ℝ) ≤ 4 * power t 13350000 := by
    rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
    exact mul_le_mul units (Nat.cast_le.mpr ord) (Nat.cast_nonneg _) (by norm_num)
  have m := (power_gain a (by decide : 13350000 < 13350001)
    (by norm_num : (4000000:ℝ) ≤ 6000001))
  have bound : 1000000*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ power t 13350001 := by
    linarith only [m,n]
  have lower : power t 53999000 ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr z.high.le
  refine ⟨Real.le_sqrt_of_sq_le ?_,bound.trans ((power_mono a (by decide)).trans lower)⟩
  have s₀ : 2*(Fintype.card (Ω × UnitIndex J K):ℝ) ≤ power t 13350001 :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)).trans bound
  refine (pow_le_pow_left₀ (by positivity) s₀ 2).trans ?_
  rw [sq,power_mul]
  exact (power_mono a (by decide)).trans lower


end Front
end BGT.Gap.Power.Rotations
