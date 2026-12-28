/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldPack

/-! A finite local amplification lemma for arbitrary operator centres. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Digits
open Finset Real Module ContinuousLinearMap TensorProduct InnerProductSpace Sketch
open scoped Pointwise RealInnerProductSpace commutatorElement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r ε : ℝ} {U V X : Rot E}

omit [FiniteDimensional ℝ E] in
theorem swap_comm (U V : Rot E) : comm U V = (comm V U)⁻¹ := by
  unfold comm
  rw [commutatorElement_def, commutatorElement_def]
  group

/-- If a single short commutator separates W at scale r^m then the same
letters can encode J independent positions below the stated word length.
The covering centres need no separation and need not be rotations. -/
theorem amplify [DecidableEq (Rot E)] {C W : Finset (Rot E)}
    {B : Finset (E →L[ℝ] E)} {m J L N : ℕ}
    (one : 1 ∈ C) (sym : C⁻¹ = C) (x : X ∈ C^L) (letters : W ⊆ C^L)
    (rp : 0 < r) (small : r ≤ 1/8) (dim : √(finrank ℝ E:ℝ)*(4*r) ≤ 1)
    (near : (2*ud X 1)^2 ≤ r) (close : ∀ U ∈ W, ud U 1 ≤ r)
    (sep : ∀ U ∈ W, ∀ V ∈ W, U ≠ V → r^m ≤ ud ⁅U,X⁆ ⁅V,X⁆)
    (room : 4*r*((2*(m+1)*J : ℕ):ℝ) ≤ 1/2)
    (len : L*(1+4^(2*(m+1)))^J ≤ N)
    (scale : √(finrank ℝ E:ℝ)*(2*ε) < r^(m+1+(m+2)*(2*(m+1)*J)))
    (cover : ∀ U ∈ C^N, ∃ Y ∈ B, ‖op U - Y‖ ≤ ε) :
    W.card ^ J ≤ B.card := by
  let w : ↥W → Rot E := fun i => i.val
  have r1 : r ≤ 1 := by linarith only [small]
  have cp : 2*ud X 1 ≤ 1 := by
    exact le_of_sq_le_sq (by rw [one_pow]; exact near.trans r1) zero_le_one
  have tiny : (2*ud X 1)^(2*(m+1))*(2*r) ≤ r^(m+1) := by
    rw [pow_mul]
    apply (mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _) (by linarith only [small])).trans
    exact pow_le_pow_left₀ (sq_nonneg _) near _
  have b : r^(m+1) ≤ r := by
    exact (pow_le_pow_of_le_one rp.le r1 (Nat.le_add_left 1 m)).trans_eq (pow_one r)
  have first_sep (i j : ↥W) (ne : i ≠ j) :
      3*r^(m+1) ≤ ud (comm X (w i)) (comm X (w j)) := by
    have hn : i.val ≠ j.val := fun h => ne (Subtype.ext h)
    rw [swap_comm X (w i), swap_comm X (w j), ud.inv]
    refine le_trans ?_ (sep i.val i.property j.val j.property hn)
    rw [pow_succ, ← mul_assoc, mul_comm 3, mul_assoc]
    exact mul_le_of_le_one_right (pow_nonneg rp.le _) (by linarith only [small])
  have h := conditions (X := X) le_rfl cp tiny (pow_pos rp _) b dim small room
    (fun i => close (w i) i.property) first_sep
  have e := packing (ε := ε) (B := B) h one sym x (fun i => letters i.property) len
  rw [pow_add, pow_mul, pow_succ r (m+1)] at scale
  simpa only [Fintype.card_coe] using e scale cover

end BGT.Gap.Power.Rotations.Digits
