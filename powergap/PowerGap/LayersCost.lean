/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Lost
public import GrowthGap.SquareKernel

/-! Bounds on the lengths of conjugated generators and on the last
commutator in the derived tower. Compare GrowthGap.SquareKernel. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

set_option exponentiation.threshold 25000000

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
  {w z n L k i j : ℕ}

structure TowerRoom (L w z n : ℕ) : Prop where
  big : 64 ≤ L
  length : (2*w+z)*8^(n+1) ≤ L
  sums : (n+2)*w ≤ L
  depth : L^140 ≤ 2^(2^n)

namespace TowerRoom

variable (h : TowerRoom L w z n)
include h

theorem big_cast : 64 ≤ (L:ℝ) := by exact_mod_cast h.big

theorem room : 6*L ≤ L^5020 := by
  have a := h.big
  have p : 0 < L := by omega
  exact (Nat.mul_le_mul_right L (show 6 ≤ L by omega)).trans
    ((sq L).symm.le.trans (Nat.pow_le_pow_right p (by decide)))

theorem seed_len : 2*w+z ≤ L :=
  (Nat.le_mul_of_pos_right _ (by positivity : 0 < 8^(n+1))).trans h.length

theorem tier_len (s : Alphabet S) (sub : T ⊆ S^z) (hi : i ≤ n+1) :
    tier S (spin S T w) w i ⊆ S^L :=
  (tier_size s (spin_sub s sub w) (by omega) i).trans (pow_subset_pow_right s.unit
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 8) hi)).trans h.length))

theorem spin_len (s : Alphabet S) (sub : T ⊆ S^z) (hi : i ≤ n+1) (hj : j ≤ L) :
    spin S (tier S (spin S T w) w i) j ⊆ S^(3*L) :=
  (spin_sub s (h.tier_len s sub hi) j).trans (pow_subset_pow_right s.unit (by omega))

theorem angle_cost :
    4*((3*L:ℕ):ℝ)*((L:ℝ)^1600)⁻¹ ≤ ((L:ℝ)^150)⁻¹ := by
  have a := h.big_cast
  have p : 0 < (L:ℝ) := by linarith
  have o : 1 ≤ (L:ℝ) := by linarith
  push_cast
  field_simp
  norm_num
  exact (by linarith : 12 ≤ (L:ℝ)).trans (le_self_pow₀ o (by decide : 1449 ≠ 0))

omit h in
theorem last_cost {x : ℝ} (big : 64 ≤ x) :
    2*(x^139)⁻¹*(3*x)*x + 4*(3*x*(x^24)⁻¹ + (3*x)^2*(x^1600)⁻¹*x)
      ≤ (x^22)⁻¹ := by
  have p : 0 < x := by linarith
  have o : 1 ≤ x := by linarith
  have a : 2*(x^139)⁻¹*(3*x)*x ≤ 6*(x^23)⁻¹ := by
    field_simp
    nlinarith only [one_le_pow₀ o (n := 114)]
  have b : (3*x)^2*(x^1600)⁻¹*x ≤ 9*(x^23)⁻¹ := by
    field_simp
    norm_num
    nlinarith only [one_le_pow₀ o (n := 1574)]
  have c : 3*x*(x^24)⁻¹ = 3*(x^23)⁻¹ := by field_simp
  have d : 54*(x^23)⁻¹ ≤ (x^22)⁻¹ := by field_simp; linarith
  linarith only [a,b,c,d]

theorem last_small (M : Compression S L k) {x y : G}
    (hx : x ∈ S^(3*L)) (hy : y ∈ S^(3*L))
    (ax : M.Z.Near x (((L:ℝ)^139)⁻¹)) (ay : M.Z.Near y (((L:ℝ)^139)⁻¹)) :
    len (M.O.b ((y*x)⁻¹*(x*y))) ≤ ((L:ℝ)^22)⁻¹ := by
  have r := h.room
  refine (Displacement.bracket_small M.Z M.keep (by omega : 3*L ≤ L^5020)
    hx hy ax ay (by positivity)).trans ?_
  push_cast
  exact last_cost h.big_cast

end TowerRoom

end BGT.Gap.Power
