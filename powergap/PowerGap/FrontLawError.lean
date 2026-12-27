/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLawSpan

/-! Dimension dependence of the approximation to tensor averages. -/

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



theorem law_columns (big : 120000000 ≤ t) (dim : n ≤ t^58260000) (ord : q ≤ t^13350000)
    (ep : 0 ≤ η) : (n:ℝ)^q*(q*η) ≤ clockAt t η 4 := by
  have hi : 6000001 ≤ t := by omega
  have p := tower_pos t 22830000
  have q₀ := (dim_ceiling big (ord.trans (Nat.pow_le_pow_right (by omega)
    (by decide : (13350000:ℕ) ≤ 58260000)))).trans (tower_mono hi (by decide : 3 ≤ 22830000))
  have n₀ := (pow_le_pow_left₀ (Nat.cast_nonneg _) (dim_ceiling big dim) q).trans
    (tensor_power (c:=22830000) hi ord (by decide))
  rw [clockAt,mul_comm (q:ℝ),mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul n₀ q₀ (by positivity) p.le).trans ?_) ep
  rw [← sq]
  exact pow_le_pow_right₀ (tower_one _ _) (by decide)

theorem FieldData.column_error (z : FieldData t p s B J K η)
    (e : δ ≤ clockAt t η 4) :
    2*clockAt t η 4+(1+clockAt t η 4)*δ+2*clockAt t η 4 ≤ clockAt t η 5 := by
  have b := z.big
  have l := (z.later (by omega : 4 ≤ t)).2.2.2
  have p := (z.positive 4).le
  have g := tower_big (by omega : 6000001 ≤ t) 22830000 (by decide)
  rw [show (5:ℕ)=4+1 by decide,clock_add,pow_one]
  linarith only [p, mul_le_mul_of_nonneg_left g p, mul_le_mul_of_nonneg_left e
    (show 0 ≤ 1+clockAt t η 4 by positivity),mul_le_of_le_one_right p l]

end Front
end BGT.Gap.Power.Rotations
