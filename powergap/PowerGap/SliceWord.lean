/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceWindow

/-! Every sufficiently small word is close to a scalar off the exceptional subspace. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem slice_span_bound (big : 6000001 ≤ t) :
    32*(2^(t^765785)+2^(t^765785)+1)+4*t^766624+2 ≤ 16^(t^765815) := by
  have a : t^766624 ≤ (2:ℕ)^(t^765785) := by
    have u := polynomial_le_tower big (by decide : 766624 ≤ 10000000) 765785 (by decide)
    unfold tower at u
    exact_mod_cast u
  have p : 1 ≤ t^766624 := one_le_pow₀ (by omega)
  refine le_trans (b := 128*(2:ℕ)^(t^765785)) (by omega) ?_
  refine (Nat.mul_le_mul (show 128 ≤ (2:ℕ)^7 by decide) le_rfl).trans ?_
  rw [← pow_add]
  apply le_trans _ (Nat.pow_le_pow_left (show 2 ≤ 16 by decide) _)
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add_right (by omega : 7 ≤ t) _).trans ?_
  simpa only [pow_one] using power_add (by omega : 2 ≤ t)
    (by decide : 1 < 765815) (by decide : 765785 < 765815)

theorem Design.slice_word (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 4512415 ≤ 2*e) (step : j ≤ t^766580)
    {L : ℕ} (size : L+4*t^766624+2 ≤ 16^(t^765815))
    (w : Y ∈ ((relatives S R)^orbitLength t q j)^L)
    (limit : ‖offset Y‖*(power t 18000000)^4 ≤ 1) :
    ∃ u : ℂ, SliceNorm (forbidden J K Q)ᗮ (op Y-scaleMatrix J u)
      (13*(tower t 766624)⁻¹) := by
  let := Ready.nontrivial p
  have a := d.slice_data scale p
  have b := d.slice_limit scale p (norm_nonneg _) limit
  have hn : ‖offset Y‖ < 1 := by
    have v : (2:ℝ) ≤ (power t 18000000)^4 :=
      (le_trans (by norm_num) a.base).trans
        (le_self_pow₀ (le_trans (by norm_num) a.base) (by decide))
    linarith only [limit,mul_le_mul_of_nonneg_left v (norm_nonneg (offset Y))]
  have rise : ‖offset Y‖ < 2^(t^766624)*(tower t 766624)⁻¹ := by
    rw [show (2:ℝ)^(t^766624) = tower t 766624 from rfl,
      mul_inv_cancel₀ (tower_pos _ _).ne']
    exact hn
  have short : ∀ r ∈ law.atoms, r.2 ∈ (relatives S R)^orbitLength t q j := by
    intro r hr
    have c := orbit_poly big q j 1 (by decide)
    rw [pow_one] at c
    have u := Nat.mul_le_mul_right (q+1) (show 2 ≤ t by omega)
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (atom_word p d hr)
  have f : ∀ k, ∀ U ∈ ((relatives S R)^orbitLength t q j)^k, Commute J (op U) := by
    intro k U u
    rw [← pow_mul] at u
    exact word_central p.left u
  obtain ⟨u,y⟩ := a.relative_fit (Y:=Y) (L:=L)
    (S:=(relatives S R)^orbitLength t q j) (j:=t^766624) (N:=16^(t^765815)) b (one_mem_pow (Ready.has_one p))
    (by rw [← inv_pow,relatives_inv]) short f (d.slice_cap scale p high step)
    size rise w le_rfl
  refine ⟨1+u,?_⟩
  have add : op Y-scaleMatrix J (1+u) = offset Y-scaleMatrix J u := by
    simp only [scaleMatrix,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      zero_add,add_smul,one_smul,offset]
    abel
  rw [add]
  exact y.action

end Sketch
end BGT.Gap.Power.Rotations
