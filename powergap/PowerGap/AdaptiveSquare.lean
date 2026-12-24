/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapConflict
public import PowerGap.JointSample

/-! An error allowance depending on the block dimension, used only for the first moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

open scoped commutatorElement

theorem Design.precise (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n) :
    ∃ U ∈ (relatives s₀ R)^(2*q),
      ‖ctau J (op ⁅V,U⁆) - ((bias J V)^2:ℝ)‖ ≤ 2*invPower t (e-((Rotations.splitAt e)+3)) := by
  let := Ready.nontrivial p
  have j := scalar_skew (scalar_cases p.units).1
  have x : Commute J (op V) := word_central p.left v
  have z := commute_adj x j
  have hi : power t e ≤ dR E := Nat.cast_le.mpr scale.lower
  have rk : dR Q ≤ power t (Rotations.splitAt e) := by
    rw [← scale.split_eq]
    exact Nat.cast_le.mpr d.rank
  have allowance := rank_allowance (s := (2*(Rotations.splitAt e)+1)-e) big hi rk (dR_nonneg Q) (by omega)
  have splitLo := splitSize_lo t (finrank ℝ E)
  rw [scale.split_eq] at splitLo
  have top := scale.hi
  have hr := scale.remaining
  rw [scale.split_eq] at hr
  have ab := relaxed_errors (h := 0) (l := e-((Rotations.splitAt e)+3)) big p.dim d.moments d.sym
    p.units (norm_op V) (show ‖adjoint (op V)‖ ≤ 1 by rw [adj_op_inv]; exact norm_op _)
    (by rw [pow_zero]; exact le_trans (by omega : 10*1+17 ≤ t) ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
    hi allowance (by clear * - top splitLo hr; omega)
  obtain ⟨u,hu,err,_⟩ := one_atom_pair (fun _ => scaledErrors_nonneg big _ _)
    (fun _ => scaledErrors_nonneg big _ _) ab ab
  have c : Commute J (op u.2) := (atom_central p d hu).1
  have m := (read_errors big err).1.meets p.units x (commute_spun c j z)
  exact ⟨u.2,atom_word p d hu,commutator_first p.units c (by simp) m⟩

theorem Design.adaptive_square (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (v : V ∈ (relatives s₀ R)^n) (high : 1/100 < bias J V) :
    ∃ W ∈ (relatives s₀ R)^(2*n+4*q),
      invPower t 1 ≤ tau (op W) ∧
      bias J W ≤ (bias J V)^2 + 2*invPower t (e-((Rotations.splitAt e)+3)) := by
  obtain ⟨U,u,h⟩ := d.precise scale p v
  have sqr : SquaresBias 0 (2*invPower t (e-((Rotations.splitAt e)+3))) J V ⁅V,U⁆ :=
    ⟨h,fun l => False.elim (high.not_ge l),fun _ => by simp [Disc.Light]⟩
  refine ⟨_,word_commutator (relatives_inv _ _) v u,?_,sqr.upper⟩
  have lo : 1512395 ≤ e := le_trans (by decide) scale.lo
  linarith only [sqr.real,pow_le_pow_left₀ (by norm_num) high.le 2,
    invPower_tiny big (by decide : 1 ≤ 1),invPower_tiny big (by clear * - lo; rw [Rotations.splitAt_eq]; omega : 1 ≤ e-((Rotations.splitAt e)+3))]

end Sketch
end BGT.Gap.Power.Rotations
