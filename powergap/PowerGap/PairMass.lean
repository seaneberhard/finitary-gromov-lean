/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairConcentration
public import PowerGap.RectangleMass
public import PowerGap.PairSample

/-! The compression of the first marginal bounds the whole high spectral mass of every two-slot marginal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 25000000

variable {t i h : ℕ} {big : 6000001 ≤ t} {H : Submodule ℝ (E ⊗[ℝ] E)}
  [Finite I] [DecidableEq (Rot E)]

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
  {e : X ≃ A × B} {b : OrthonormalBasis A ℝ E} {v : X → E}

theorem Ready.pair_mass (p : Ready big i h s U J K) (n : ∑ x, ‖v x‖^2 ≤ 1)
    (fix : moves (relatives s U) (fun V => congrIsometry V V) (reframe e b v)
      (blockTrack t i h*tower t 796960))
    (kill : ∀ y, PairHarmonic J K (reframe e b v y)) :
    purity e v ≤ (512*(power t (splitSize t (finrank ℝ E))*‖mat (raw v)‖))^2 + 2*(power t (pairIndex t (finrank ℝ E)))⁻¹ := by
  rw [purity_eq e b]
  let z := reframe e b v
  have mass : ∑ y, ‖z y‖^2 ≤ 1 := (reframe_total e b v).le.trans n
  have c : Covariance (mat (raw z)) := by
    obtain ⟨F,_,_,_,f,_⟩ := fix
    rw [← pack_cov f]
    apply marginal_cov
    apply le_of_sq_le_sq _ zero_le_one
    rwa [pack_norm,one_pow]
  obtain ⟨f,a,d⟩ := exists_diagonal c.symm
  have eq (j) : ⟪mat (raw z) (f j),f j⟫ = a j := by
    rw [d.eval,real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq (f j),f.orthonormal.norm_eq_one,one_pow,mul_one]
  have nn (j) : 0 ≤ a j := (c.positive _).trans_eq (eq j)
  have tr := c.trace f
  simp only [eq] at tr
  have pay : 1 ≤ (↑(t^(pairIndex t (finrank ℝ E)):ℕ):ℝ)*(power t (pairIndex t (finrank ℝ E)))⁻¹ :=
    (mul_inv_cancel₀ (power_pos big (pairIndex t (finrank ℝ E))).ne').ge
  obtain ⟨u,k,sep,lo⟩ := cut_top (inv_pos.mpr (tower_pos t 3)) (inv_pos.mpr (power_pos big _)) pay nn tr
  have stab : Fixed (relatives s U) (fun V => congrIsometry V V)
      (axis f u).starProjection (blockTrack t i h*tower t 797010) := by
    intro V hv
    have h := d.cut (X := op (congrIsometry V V)) sep (inv_pos.mpr (tower_pos t 3))
      (fix.comm mass V hv)
    refine h.trans ?_
    rw [Fintype.card_fin,finrank_tensorProduct]
    exact pair_stability big p.dim _ _
  have tp : 0 < t := by omega
  have scale : 1 ≤ (↑(t^(columnIndex t (finrank ℝ E)) : ℕ):ℝ)^2 * (2*(power t (pairIndex t (finrank ℝ E)))⁻¹) := by
    have e : (↑(t^(columnIndex t (finrank ℝ E)) : ℕ):ℝ)^2 = power t (pairIndex t (finrank ℝ E)) := by
      unfold power
      rw [← Nat.cast_pow,← pow_mul,pairIndex,mul_comm _ 2]
    rw [e,mul_left_comm,mul_inv_cancel₀ (power_pos big _).ne',mul_one]
    norm_num
  rw [show (512:ℝ) = 2*256 by norm_num,mul_assoc (2:ℝ) 256]
  refine selective_squares d nn (by positivity) scale (by have := power_pos big (pairIndex t (finrank ℝ E)); positivity)
    tr (u := u) ?_ ?_
  · intro j hj
    have low := lo j hj
    rw [Fintype.card_fin,finrank_tensorProduct] at low
    have a := Nat.mul_le_mul_right (t^(pairIndex t (finrank ℝ E))) (Nat.mul_le_mul p.dim p.dim)
    rw [← pow_add,← pow_add] at a
    have z := (Nat.cast_le.mpr a : (↑(finrank ℝ E * finrank ℝ E * t^(pairIndex t (finrank ℝ E)):ℕ):ℝ) ≤ power t (3000001+3000001+(pairIndex t (finrank ℝ E)))).trans
      (polynomial_le_tower big (by have := pair_limit t (finrank ℝ E); omega) 3 (by decide))
    rw [Nat.cast_mul] at z
    rw [two_mul]
    refine low.trans (add_le_add le_rfl ?_)
    rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),← div_eq_inv_mul,
      le_div_iff₀ (power_pos big _)]
    exact z
  intro M sub card
  have inc : axis f M ≤ axis f u := Submodule.span_mono (by
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j.val,sub j.prop⟩,rfl⟩)
  obtain ⟨Q,rk,w⟩ := Ready.pair_rows p stab ((axis_rank f u).le.trans k) inc
    ((axis_rank f M).le.trans card)
  exact (pair_trace_bound d kill nn w).trans (mul_le_mul_of_nonneg_left
    ((reframe_rows e b v Q).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr rk) (norm_nonneg _))) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations
