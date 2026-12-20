/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Probe
public import PowerGap.Reach
public import PowerGap.Charge
public import PowerGap.ScaleCut

/-! A one-ball hypothesis gives a low-rank piece which almost intertwines
the translations and retains all the generator jumps of a supported vector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks BGT.Gap.Power.Wave

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N L m k : ℕ}

set_option exponentiation.threshold 25000000

theorem trace_rank {W : Window P ι N} (F : Source W L (((L:ℝ)^5000)⁻¹))
    (big : 64 ≤ L) (e : L = 2^m) (cost : 8*(k+1)*m ≤ L) (kp : 0 < k) (small : k ≤ L)
    (size : P.dom.card ≤ L) (room : 2*(L^8)^512 ≤ N)
    (dim : Fintype.card ι ≤ L^k) (vol : (P.dom^(4*N)).card ≤ L^k) :
    (clipped ((F.orbit W.pos le_rfl).triangle P (2*(L^8)^512))
      (by have : 0 < L := Nat.zero_lt_of_lt big; positivity : 0 < (((L^8)^18:ℕ):ℝ)⁻¹)).A.trace ≤
        ((2*k+4:ℕ):ℝ) := by
  have lp : 0 < L := by omega
  have x : 64 ≤ (L:ℝ) := by exact_mod_cast big
  have cnt : (probes F).card ≤ 2*L := (count_probes F).trans (by omega)
  have c := charge x (by exact_mod_cast dim : (Fintype.card ι:ℝ) ≤ (L:ℝ)^k)
    (by exact_mod_cast vol : ((P.dom^(4*N)).card:ℝ) ≤ (L:ℝ)^k)
    (Nat.cast_nonneg (probes F).card) (by exact_mod_cast cnt)
    (by exact_mod_cast small : (k:ℝ) ≤ (L:ℝ))
  push_cast
  refine le_of_lt (trace_test F (by positivity : 0 < (((L:ℝ)^8)^18)⁻¹)
    (by positivity : 0 < 2*(L^8)^512) (by omega) ?_ (size_fit x).1
    (by positivity : 0 < ((L:ℝ)^500)⁻¹) (size_fit x).2 kp c
    (by linarith) (charge_exp e cost big) (charge_low x))
  push_cast
  exact signal_cost x

theorem letter_window (W : Window P ι (L^5020)) (big : 64 ≤ L) (e : L = 2^m)
    (cost : 8*(k+1)*m ≤ L) (kp : 0 < k) (small : 2*k+4 ≤ L)
    (sym : P.Symm) (ctrl : P.Controls L) (size : P.dom.card ≤ L)
    (dim : Fintype.card ι ≤ L^k) (cap : (P.dom^(4*L^5020)).card < L^k)
    (out : ∃ x ∈ P.dom^(2*L^5020+1), x ∉ P.dom^(2*L^5020)) :
    ∃ F : Source W L (((L:ℝ)^5000)⁻¹),
    ∃ Z : Slice (F.orbit W.pos le_rfl) (2*k+4) (((L:ℝ)^1600)⁻¹),
      Z.Q.rank ≤ 2*k+4 ∧ ∀ s ∈ P.dom,
        len ((1-Z.Q) *ᵥ W.jump F.v s) ≤ ((L:ℝ)^24)⁻¹ := by
  have lp : 0 < L := by omega
  have room : 2*(L^8)^512 ≤ L^5020 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ (show 2 ≤ L by omega)).trans
      (((pow_succ' L 4096).symm.le).trans (Nat.pow_le_pow_right lp (by decide)))
  have w : m*k ≤ L := by
    have q : m*k ≤ 8*(k+1)*m := by nlinarith only [Nat.zero_le m,Nat.zero_le (m*k)]
    exact q.trans cost
  have v : (P.dom^(L^5020)).card < 2^(m*k) := by
    rw [pow_mul,← e]
    exact lt_of_le_of_lt (card_le_card
      (pow_subset_pow_right W.unit (by omega : L^5020 ≤ 4*L^5020))) cap
  obtain ⟨F⟩ := Wave.reach W (by omega) w sym ctrl out v
  have tr := trace_rank F big e cost kp (by omega) size room dim cap.le
  have pow : L ≤ L^8 := Nat.le_self_pow (by decide) _
  have c : P.Controls (L^8:ℕ) := by
    intro f nn s hs
    exact (ctrl f nn s hs).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr pow) (P.ge nn))
  have res := scale_cut (F.orbit W.pos le_rfl) (by omega) (by omega)
    (small.trans pow) c room tr
  have a : ((L^8:ℕ):ℝ)^200 = (L:ℝ)^1600 := by rw [Nat.cast_pow,← pow_mul]
  have b : ((L^8:ℕ):ℝ)^3 = (L:ℝ)^24 := by rw [Nat.cast_pow,← pow_mul]
  rw [a,b] at res
  exact ⟨F,res⟩

end BGT.Gap.Power.Test
