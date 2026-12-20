/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioRetain

/-! Keeping all short displacements at the same scale as in the absolute argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

variable {d j q : ℕ} {η : ℝ}
variable (O : Orbit P ι N A δ)

set_option exponentiation.threshold 25000000

theorem residual_cost {b c : ℝ} (ap : 0 ≤ A) (ac : A ≤ c)
    (big : 4 ≤ c) (ctrl : b^2*128 ≤ c) :
    b*(√(32*(c^7)⁻¹)+2*(c^200)⁻¹*A) ≤ (c^3)⁻¹ := by
  have cp : 0 < c := by linarith
  have bc : b ≤ c := by nlinarith only [ctrl,big]
  have one : 1 ≤ c := by linarith
  have u : 2*b*√(32*(c^7)⁻¹) ≤ (c^3)⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith only [ctrl]
  have w : 4*b*(c^200)⁻¹*A ≤ (c^3)⁻¹ := by
    calc
      _ ≤ 4*c*(c^200)⁻¹*c := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bc (by norm_num)) (by positivity))
          ac ap (by positivity)
      _ ≤ _ := by
        field_simp
        exact big.trans (le_self_pow₀ one (by decide : 195 ≠ 0))
  linarith only [u,w]

theorem relative_cut (h : Overlap S r P) (ctrl : (r:ℝ)^2*128 ≤ L) (cap : A ≤ L)
    (big : 4 ≤ L) (hd : 2 ≤ d) (le : d ≤ L) (room : 2*L^512 ≤ N)
    (tr : (clipped (O.triangle P (2*L^512))
      (by have : 0 < L := Nat.zero_lt_of_lt big; positivity : 0 < ((L^18:ℕ):ℝ)⁻¹)).A.trace ≤ (d:ℝ)) :
    ∃ Z : Slice O d (((L:ℝ)^200)⁻¹), Z.Q.rank ≤ d ∧
      ∀ s ∈ P.dom, len ((1-Z.Q) *ᵥ O.b s) ≤ ((L:ℝ)^3)⁻¹ := by
  have p : 0 < L := by omega
  have b : 4 ≤ (L:ℝ) := by exact_mod_cast big
  have o : 1 ≤ (L:ℝ) := by linarith
  have cost : 2*(((2*L^512:ℕ):ℝ))^2 * (2*(((L^18:ℕ):ℝ))⁻¹*d) +
      ((2*L^504:ℕ):ℝ)*(2*((2*L^504:ℕ):ℝ)) ≤
      ((2*L^504:ℕ):ℝ)*(((2*L^512:ℕ):ℝ)*((L:ℝ)^7)⁻¹) := by
    push_cast
    exact tail_cost b (by exact_mod_cast le : (d:ℝ) ≤ L)
  have cut : 2*((L:ℝ)^7)⁻¹ ≤ 1 := by
    field_simp
    exact (by linarith : 2 ≤ (L:ℝ)).trans (le_self_pow₀ o (by decide : 7 ≠ 0))
  obtain ⟨Z,rk,res⟩ := average_cut O (h := 2*L^504) (a := ((L:ℝ)^7)⁻¹)
    (by positivity) room (by positivity) hd (by positivity)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide))) (by positivity)
    tr (ratio_comm O h (by linarith only [ctrl,sq_nonneg (r:ℝ)]) big room) cost cut
  exact ⟨Z,rk,fun _ hs => (residual_power O h Z hs res).trans
    (residual_cost O.ap cap b ctrl)⟩

end BGT.Gap.Power.Ratio
