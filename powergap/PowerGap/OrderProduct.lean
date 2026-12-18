/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.InterpolationPrice
public import PowerGap.SampledOrder

/-! Multiply the interpolating kernels on the chosen tuples. The estimates hold separately for every permutation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {N M m H t : ℕ} {a ε : ℝ}

theorem product_small (np : 0 < N) (ap : 0 ≤ a) (ah : a ≤ 1/2)
    (v : Fin (8*N) → ℂ) (bound : ∀ i, ‖v i‖ ≤ weight N)
    {U : Finset (Fin (8*N))} (large : 4*N ≤ U.card) (small : ∀ i ∈ U, ‖v i‖ ≤ a) :
    ‖∏ i, v i‖ ≤ a^N := by
  have a1 : a ≤ 1 := ah.trans (by norm_num)
  have x : ‖∏ i ∈ univ \ U, v i‖ ≤ 2 := by
    rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => bound i)).trans ?_
    rw [prod_const]
    refine (pow_le_pow_right₀ (weight_one N) ?_).trans (weight_power np)
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have y : ‖∏ i ∈ U, v i‖ ≤ a^(N+N) := by
    rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) small).trans ?_
    rw [prod_const]
    exact pow_le_pow_of_le_one ap a1 (by omega)
  rw [← prod_sdiff (subset_univ U),norm_mul]
  refine (mul_le_mul x y (norm_nonneg _) (by norm_num)).trans ?_
  rw [pow_add,← mul_assoc]
  have b : a^N ≤ 1/2 := (pow_le_of_le_one ap a1 np.ne').trans ah
  exact mul_le_of_le_one_left (by positivity) (by linarith only [b])

variable {B : Type} [Fintype B] [Nonempty B]
  (f : Interpolator M m H (weight N) (Fin (width t)))
  (p : Fin (8*N) → Fin (width t) → B) (i : Fin (width t))

def trial (z : B → ℂ) := ∏ v, f.eval (ratios z i (p v))

omit [Fintype B] [Nonempty B] in
theorem trial_one : trial f p i (1 : B → ℂ) = 1 := by
  have e (v : Fin (8*N)) : ratios (1 : B → ℂ) i (p v) = 1 := by ext1; simp [ratios]
  simp [trial,e,f.exact_one]

omit [Fintype B] [Nonempty B] in
theorem trial_bound (np : 0 < N) (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1) :
    ‖trial f p i z‖ ≤ 2 := by
  rw [trial,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun v _ => f.bound _ (ratios_unit z unit i (p v)))).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact weight_power np

theorem trial_small (np : 0 < N) (ap : 0 ≤ a) (ah : a ≤ 1/2) (hp : 0 < H)
    (u : Adequate (Fin M × Bool) p) {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ M)
    {z : B → ℂ} (mom : Moments z H r ε) (low : 64*width t*ε^2 ≤ 1)
    (room : weight N * (m * (width t * (((128*M:ℕ):ℝ)*(32/H)))) ≤ a) :
    ‖trial f p i z‖ ≤ a^N := by
  obtain ⟨U,hU,hg⟩ := sampled_order u i hp (by omega) hi mom low
  refine product_small np ap ah _ (fun v => f.bound _ (ratios_unit z mom.unit i (p v))) hU ?_
  intro v hv
  have e := f.close lo hi (hg v hv)
  rw [Fintype.card_fin] at e
  exact e.trans room

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
