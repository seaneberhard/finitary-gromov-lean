/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AlphabetSpread
public import PowerGap.MeanPacking

/-! Every sufficiently large subfamily of the orbit has its mean bounded away from the unit sphere. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 600001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem mean_ceiling (p : Ready big i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (ep : 0 < ε) (tiny : 2*ε^2 ≤ invPower t 63760)
    (fine : 2*resolution t (j+1) ≤ intermediate t j) (gap : 4*resolution t (j+1) ≤ ε)
    (size : c.card ≤ 2^k*a.card) (budget : k+1 ≤ finrank ℝ E*t^236246) :
    ε^2/32 < 1-meanScore a := by
  let := Ready.nontrivial p
  by_contra! high
  obtain ⟨f,sf,large,diam⟩ := half_diameter ne ep high
  obtain ⟨s,ss,more,ap⟩ := Ready.letter_packing p ep tiny
  obtain ⟨x,w⟩ := card_pos.mp ((by positivity : 0 < (2:ℕ)^(finrank ℝ E*t^236246)).trans more)
  let T (y : A) := (R x)⁻¹ * R y
  have sep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → ε < separation (T y) (T z) := by
    intro y hy z hz d
    rw [show separation (T y) (T z) = separation (R y) (R z) from separation_left _ _ _]
    exact ap y hy z hz d
  have far : Apart f (intermediate t j) :=
    fun _ e _ g d => o.apart _ (sub (sf e)) _ (sub (sf g)) d
  have len : 1 ≤ orbitLength t q j :=
    (show 1 ≤ q+1 by omega).trans (by simpa using orbit_poly big q j 0 (by decide))
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count sep far diam fine gap ?_
    intro y hy X hx
    apply o.net.covers
    have u : T y ∈ relatives S R :=
      mem_image.mpr ⟨(x,y),mem_product.mpr ⟨ss w,ss hy⟩,rfl⟩
    refine pow_subset_pow_right (Ready.has_one p)
      (show 1+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add,pow_one]
    exact mul_mem_mul u (o.words (sub (sf hx)))
  have b := (cost.trans size).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_succ] at b
  have fp : 0 < f.card := Nat.pos_of_mul_pos_left (ne.card_pos.trans_le large)
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fp).not_ge b

end Sketch
end BGT.Gap.Power.Rotations
