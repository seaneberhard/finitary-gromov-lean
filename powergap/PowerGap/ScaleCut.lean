/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Retain

/-! A concrete choice of scales for the clipped covariance. The rank is
the trace budget, while the two errors have different orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N L d : ℕ} {A δ : ℝ}

set_option exponentiation.threshold 25000000

theorem tail_cost {x y : ℝ} (big : 4 ≤ x) (le : y ≤ x) :
    2*(2*x^512)^2*(2*(x^18)⁻¹*y) + 2*x^504*(2*(2*x^504)) ≤
      2*x^504*(2*x^512*(x^7)⁻¹) := by
  have p : 0 < x := by linarith
  calc
    _ = 4*x^1006*(4*y+2*x^2) := by field_simp; ring
    _ ≤ 4*x^1006*x^3 := by
      have s : 4*y ≤ x^2 := by nlinarith only [big,le]
      have q : 4*x^2 ≤ x^3 := by nlinarith only [mul_le_mul_of_nonneg_right big (sq_nonneg x)]
      exact mul_le_mul_of_nonneg_left (by linarith only [s,q,sq_nonneg x]) (by positivity)
    _ = _ := by field_simp; norm_num

theorem comm_cost {x : ℝ} (big : 4 ≤ x) :
    x*(2/(2*x^512)) ≤ ((2*(x^18)^3)⁻¹)^2 * ((x^200)⁻¹)^2 := by
  have p : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  field_simp
  norm_num
  exact big.trans (le_self_pow₀ one (by decide : 3 ≠ 0))

variable (O : Orbit P ι N A δ)

theorem comm_control (big : 4 ≤ L) (ctrl : P.Controls L) (room : 2*L^512 ≤ N)
    (s : G) (hs : s ∈ P.dom) :
    O.triangleErr P (2*L^512) s ≤
      ((2*((L^18:ℕ):ℝ)^3)⁻¹)^2 * (((L:ℝ)^200)⁻¹)^2 := by
  let l := 2*L^512
  let f := O.triangleErr P l
  have lp : 0 < L := by omega
  have ll : 0 < l := by unfold l; positivity
  have b : (l:ℝ)*P.avg f ≤ 2 := O.triangle_comm P.dominated_self ll (by unfold l; omega)
  have cap : f s ≤ (L:ℝ)*(2/(l:ℝ)) :=
    (ctrl f (fun x _ => O.triangleErr_nn _ _ x) s hs).trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < (l:ℝ))).mpr
        (by rwa [mul_comm])) (Nat.cast_nonneg _))
  refine cap.trans ?_
  unfold l
  push_cast
  exact comm_cost (by exact_mod_cast big)

theorem scale_cut (big : 4 ≤ L) (hd : 2 ≤ d) (le : d ≤ L)
    (ctrl : P.Controls L) (room : 2*L^512 ≤ N)
    (tr : (clipped (O.triangle P (2*L^512))
      (by have : 0 < L := Nat.zero_lt_of_lt big; positivity : 0 < ((L^18:ℕ):ℝ)⁻¹)).A.trace ≤ (d:ℝ)) :
    ∃ Z : Slice O d (((L:ℝ)^200)⁻¹), Z.Q.rank ≤ d ∧
      ∀ s ∈ P.dom, len ((1-Z.Q) *ᵥ O.b s) ≤ ((L:ℝ)^3)⁻¹ := by
  have p : 0 < L := by omega
  have b : 4 ≤ (L:ℝ) := by exact_mod_cast big
  have o : 1 ≤ (L:ℝ) := by linarith
  refine retain O (h := 2*L^504) (a := ((L:ℝ)^7)⁻¹) (by positivity) room
    (by positivity) hd (by positivity)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide))) (by positivity)
    (by positivity) tr (comm_control O big ctrl room) ?_ ?_ ctrl (by positivity) ?_
  · push_cast
    exact tail_cost b (by exact_mod_cast le : (d:ℝ) ≤ L)
  · field_simp
    exact (by linarith : 2 ≤ (L:ℝ)).trans (le_self_pow₀ o (by decide : 7 ≠ 0))
  · field_simp; exact le_rfl

end BGT.Gap.Power.Test
