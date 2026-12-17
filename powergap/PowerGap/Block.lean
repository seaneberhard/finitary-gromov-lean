/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Ramp
public import PowerGap.Smooth

/-! Selecting a block with small growth and applying the wave estimate.
The support radius can be within polynomial factors of the volume scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Wave
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {n r k B w b : ℕ} {C : ℝ}

theorem block {S : Finset G} (cap : (S^(w*B)).card < 2^w) :
    ∃ b, b+B ≤ w*B ∧ (S^(b+B)).card ≤ 2*(S^b).card := by
  by_contra! bad
  have grow (j : ℕ) (hj : j ≤ w) : 2^j ≤ (S^(j*B)).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,mul_comm _ 2,Nat.succ_mul j B]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans
        (bad (j*B) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj)).le
  exact cap.not_ge (grow w le_rfl)

variable (W : Window P ι r)

theorem initial (room : b+B ≤ r) (p : 0 < B)
    (v : (P.dom^(b+B)).card ≤ 2*(P.dom^b).card) (cp : 0 ≤ C)
    (cost : 8*(k:ℝ)^2*C ≤ (B:ℝ)^2) :
    0 < len (ramp W b B) ∧
      2*(k:ℝ)*sqrt (C*W.en (ramp W b B)) ≤ len (ramp W b B) := by
  have low := ramp_mass W room
  have a : 0 < (P.dom^b).card := card_pos.mpr ⟨1,one_mem_pow W.unit⟩
  have z := lt_of_lt_of_le (by positivity : 0 < ((P.dom^b).card:ℝ)*(B:ℝ)^2) low
  refine ⟨lt_of_le_of_ne (len_nn _) (by intro e; rw [← e] at z; norm_num at z),?_⟩
  apply le_of_sq_le_sq _ (len_nn _)
  rw [mul_pow,sq_sqrt (mul_nonneg cp (W.en_nonneg _))]
  have cap : W.en (ramp W b B) ≤ 2*((P.dom^b).card:ℝ) :=
    (ramp_en W room).trans (by exact_mod_cast v)
  calc
    _ ≤ (2*(k:ℝ))^2*(C*(2*((P.dom^b).card:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap cp) (sq_nonneg _)
    _ = ((P.dom^b).card:ℝ)*(8*(k:ℝ)^2*C) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)).trans low

theorem smoothing (sym : P.Symm) (ctrl : P.Controls C)
    (p : 0 < B) (kp : 0 < k) (cp : 0 ≤ C)
    (cost : 8*(k:ℝ)^2*C ≤ (B:ℝ)^2)
    (room : w*B + k ≤ r) (cap : (P.dom^r).card < 2^w) :
    ∃ g, W.Supported r g ∧ 0 < len g ∧ (k:ℝ)^2 * len (W.drift g) ≤ len g := by
  have v := lt_of_le_of_lt (card_le_card
    (pow_subset_pow_right W.unit (by omega : w*B ≤ r))) cap
  obtain ⟨b,hb,q⟩ := block v
  obtain ⟨pos,slow⟩ := initial W (by omega : b+B ≤ r) p q cp cost
  obtain ⟨g,supp,low,small⟩ := smooth W sym ctrl (ramp_support W b B)
    (by omega : b+B+k ≤ r) slow pos
  have gp : 0 < 4 * len g := lt_of_lt_of_le (by positivity) low
  refine ⟨g,supp,by linarith only [gp],?_⟩
  linarith only [low,mul_le_mul_of_nonneg_left small (sq_nonneg (k:ℝ))]

end BGT.Gap.Power.Wave
