/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelUniform
public import PowerGap.CommonGuard
public import PowerGap.ProbeBudget

/-! The exceptional rank pays for the normalized error from any aligned pair, including all its controlled powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

theorem arc_fee (big : 6000001 ≤ t) (lo : t^e ≤ d) (fit : ((Rotations.splitAt e)+25)+j+j < e) :
    320*(↑(t^((Rotations.splitAt e)+25):ℕ):ℝ) ≤ (d:ℝ)*(invPower t j)^2 := by
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,le_div_iff₀ (power_pos big _)]
  change 320*power t ((Rotations.splitAt e)+25) * power t (j+j) ≤ (d:ℝ)
  rw [mul_assoc,power_mul]
  exact (power_gain big (by omega : ((Rotations.splitAt e)+25)+(j+j) < e) (by norm_num)).trans
    (Nat.cast_le.mpr lo)

theorem arc_fit (big : 6000001 ≤ t) (hi : d ≤ t^3000001) (lo : t^e ≤ d)
    (fit : ((Rotations.splitAt e)+25)+j+j < e) :
    8*(((t^((Rotations.splitAt e)+25)+t^((Rotations.splitAt e)+25):ℕ)):ℝ) + 2*(d:ℝ)*(3*(tower t 50)⁻¹)^2 ≤
      (d:ℝ)*(invPower t j)^2 := by
  have a : (d:ℝ)*(3*(tower t 50)⁻¹)^2 ≤ 1 := by
    refine le_trans ?_ (core_walk big hi)
    have w : 1 ≤ (coreM t:ℝ) := by rw [coreM_cast];exact tower_one _ _
    have v := tower_pos t 50
    gcongr
    linarith only [w]
  rw [Nat.cast_add]
  have l : 1 ≤ (↑(t^((Rotations.splitAt e)+25):ℕ):ℝ) := power_one big _
  linarith only [a,arc_fee big lo fit,l]

variable [DecidableEq (Rot E)]

theorem ArcScale.control (big : 6000001 ≤ t) (g : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (a : CoreAccess D J (coreH t) (coreM t) C)
    (b : Early D J (arcThreshold t e) θ) (fit : ((Rotations.splitAt e)+25)+j+j < e) :
    ArcControl E C J K (t^((Rotations.splitAt e)+25)) (tower t 50)⁻¹ (tower t 40)⁻¹ (invPower t j) :=
  ⟨s,⟨D,_,_,_,_,a,b,common_budget big g⟩,(invPower_pos big j).le,invPower_one big _,
    arc_fit big g.max g.lower fit,
    (arc_fee big g.lower fit).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (invPower_pos big _).le (invPower_one big _)))⟩

end Sketch
end BGT.Gap.Power.Rotations
