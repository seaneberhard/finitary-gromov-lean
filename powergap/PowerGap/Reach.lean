/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Source

/-! The wave construction at a polynomial choice of scales. A support
radius of L^5020 suffices for displacement drift at most L^(-5000). -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Wave
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {L w : ℕ}

set_option exponentiation.threshold 25000000

theorem room_wave (big : 4 ≤ L) (le : w ≤ L) :
    w*L^5018 + L^5016 ≤ L^5020 := by
  have p : 0 < L := by omega
  calc
    _ ≤ L^5019 + L^5019 := add_le_add
      ((Nat.mul_le_mul_right _ le).trans_eq (pow_succ' L 5018).symm)
      (Nat.pow_le_pow_right p (by decide))
    _ = 2 * L^5019 := (two_mul _).symm
    _ ≤ L*L^5019 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' L 5019).symm

theorem cost_wave {x : ℝ} (big : 4 ≤ x) :
    (2*x^5020 + 1)*x ≤ (x^5016)^2 * (x^5000)⁻¹ := by
  have p : 0 < x := by linarith
  have o : 1 ≤ x := by linarith
  calc
    _ ≤ (2*x^5020 + x^5020)*x :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (one_le_pow₀ o)) p.le
    _ = 3*x^5021 := by ring
    _ ≤ x^11*x^5021 := mul_le_mul_of_nonneg_right
      ((by linarith : 3 ≤ x).trans (le_self_pow₀ o (by decide : 11 ≠ 0))) (by positivity)
    _ = _ := by field_simp

theorem start_wave {x : ℝ} (big : 4 ≤ x) :
    8*(x^5016)^2*x ≤ (x^5018)^2 := by
  have p : 0 < x := by linarith
  field_simp
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) big 3
  norm_num at a
  linarith

theorem reach (W : Window P ι (L^5020)) (big : 4 ≤ L) (le : w ≤ L)
    (sym : P.Symm) (ctrl : P.Controls L)
    (out : ∃ x ∈ P.dom^(2*L^5020+1), x ∉ P.dom^(2*L^5020))
    (cap : (P.dom^(L^5020)).card < 2^w) :
    Nonempty (Source W L (((L:ℝ)^5000)⁻¹)) := by
  have p : 0 < L := by omega
  have b : (4:ℝ) ≤ L := by exact_mod_cast big
  refine source W sym ctrl (by linarith) out (by positivity : 0 < L^5018)
    (by positivity : 0 < L^5016) ?_ (room_wave big le) cap ?_
  · push_cast
    exact start_wave b
  · push_cast
    exact cost_wave b

end BGT.Gap.Power.Wave
