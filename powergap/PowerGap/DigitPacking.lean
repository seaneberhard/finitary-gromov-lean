/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DigitLength

/-! Apply the available packing cap to all words built from conjugates of a relative element of a net cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E} {i h e : ℕ} {big : 600001 ≤ t}

variable [Nontrivial E] [DecidableEq (Rot E)]
  {F D a b : Finset (Rot E)} {l j L : ℕ} {c : ℝ}

omit [Nontrivial E] in
theorem Design.digit_cap (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^87390) :
    SmallPacking ((relatives s₀ R)^(6*orbitLength t q j))
      (digitRank t e) (digitBase t e) (tower t 87650)⁻¹ := by
  intro F u e
  rw [← pow_mul] at u
  refine lt_of_le_of_lt (p.cap _ (digit_limit big scale.lo scale.hi d.length step) F u ?_) (digit_overflow big scale.lo scale.hi)
  intro V v W w ne
  exact (digit_width big scale.lo scale.hi p.index p.stage d.error step).trans_lt (e V v W w ne)

omit [Nontrivial E] in
theorem Design.relative_conjugates (p : Ready big i h s₀ R J K)
    (d : Design law Q q t i h s₀ R J K) (j : ℕ)
    (u : U ∈ (relatives s₀ R)^orbitLength t q j)
    (v : V ∈ (relatives s₀ R)^orbitLength t q j) :
    ∀ z ∈ law.atoms, z.2⁻¹ * (U⁻¹*V) * (z.2⁻¹)⁻¹ ∈
      (relatives s₀ R)^(6*orbitLength t q j) := by
  intro z hz
  have sym := relatives_inv s₀ R
  have f := atom_word p d hz
  have w := mul_mem_mul (mul_mem_mul (word_inv sym f)
    (mul_mem_mul (word_inv sym u) v)) (word_inv sym (word_inv sym f))
  rw [← pow_add,← pow_add,← pow_add] at w
  have m := orbit_poly big q j 0 (by decide)
  rw [pow_zero,one_mul] at m
  exact pow_subset_pow_right (Ready.has_one p) (by omega) w

theorem fine_floor (big : 600001 ≤ t) (step : j ≤ t^87390) :
    (tower t 87400)⁻¹ ≤ resolution t j :=
  (inv_anti₀ (tower_pos _ _) (tower_mono big (by decide : 87400 ≤ 87400))).trans
    (resolution_floor big step)

omit [Nontrivial E] in
theorem Design.local_pairs (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^87390)
    (u : U ∈ (relatives s₀ R)^orbitLength t q j)
    (v : V ∈ (relatives s₀ R)^orbitLength t q j)
    (low : resolution t j < separation U V) (near : separation U V ≤ 2*(tower t ((535200-2*e)+30))⁻¹) :
    OnPairs J K Q (offset (U⁻¹*V)) ((tower t 4)⁻¹ * ‖offset (U⁻¹*V)‖) := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 300000 := Nat.cast_le.mpr p.dim
  have rr := digit_relative big scale.hi (dR_nonneg E) ed
  have dim := digit_dimensions big scale d.rank
  have x : ‖offset (U⁻¹*V)‖ = ‖op U-op V‖ := by rw [relative_norm,norm_sub_rev]
  have a := (fine_floor big step).trans (low.le.trans (separation_le _ _))
  have b := (op_le_separation U V).trans
    ((mul_le_mul_of_nonneg_left near (sqrt_nonneg _)).trans rr.2.2.2)
  rw [← x] at a b
  have g : 4 ≤ momentOrder t (finrank ℝ E) :=
    (show 4 ≤ t by omega).trans ((le_self_pow₀ (by omega) (by decide : 60000 ≠ 0)).trans (moment_order_base big _))
  exact local_rigidity d.moments g p.units dim.1 dim.2 (digit_precision big (dR_nonneg E) ed)
    (inv_nonneg.mpr (tower_pos _ _).le) rr.2.1 (one_mem_pow (Ready.has_one p))
    (d.digit_cap scale p step) (inv_nonneg.mpr (tower_pos _ _).le)
    (d.relative_conjugates p j u v) ((inv_pos.mpr (tower_pos _ _)).trans_le a)
    (digit_room big scale.hi a b)

end Sketch
end BGT.Gap.Power.Rotations
