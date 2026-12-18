/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioRamp

/-! A final averaging step gives one power of the marking in the denominator for each translated probe. The drift commutes with this average. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open Wave

section
omit [Group G] [DecidableEq G]
variable (U : Moves P ι)

theorem mean_smul (a : ℝ) (v : ι → ℝ) :
    mean U (a • v) = a • mean U v := by
  simp only [mean,Moves.move,mulVec_smul,P.mean_smul]

theorem mean_drift (v : ι → ℝ) :
    U.drift (mean U v) = mean U (U.drift v) := by
  rw [drift_eq,drift_eq U v]
  simp only [mean,Moves.move,mulVec_sub,P.mean_sub]

theorem mean_contraction (v : ι → ℝ) : len (mean U v) ≤ len v :=
  P.len_mean_le (fun x _ => (U.move_len x v).le)

theorem drift_scale (a : ℝ) (v : ι → ℝ) :
    U.drift (a • v) = a • U.drift v := by
  rw [drift_eq,mean_smul,drift_eq,smul_sub]

theorem mean_low (kp : 2 ≤ (k:ℝ)) (small : (k:ℝ)^2 * len (U.drift v) ≤ len v) :
    len v ≤ 2*len (mean U v) := by
  have z := len_diff v (mean U v)
  rw [len_comm,← drift_eq] at z
  have e : 2 ≤ (k:ℝ)^2 := by nlinarith only [kp]
  linarith only [z,small,mul_le_mul_of_nonneg_right e (len_nn (U.drift v))]

theorem unit_en (en : U.en v = 1) (slow : len (U.drift v) ≤ δ) : 1 ≤ 2 * δ * len v := by
  have a : U.en v = pair U v v := rfl
  rw [pair_eq,show mean U v = U.drift v + v by rw [drift_eq,sub_add_cancel],
    dotProduct_add,dot_self] at a
  linarith only [a,en,(abs_le.mp (dot_le v (U.drift v))).1,
    mul_le_mul_of_nonneg_left slow (len_nn v)]

theorem mean_step (hf : len (U.drift f) ≤ δ)
    (b : ∀ x ∈ P.dom, len (U.jump (mean U f) x) ≤ C)
    (hx : x ∈ P.dom) : len (U.jump f x) ≤ C+2*δ := by
  have e : U.jump f x = U.jump (mean U f) x - U.move x (U.drift f) + U.drift f := by
    rw [drift_eq]
    simp only [Moves.jump,Moves.move,mulVec_sub]
    abel
  rw [e]
  refine (len_add _ _).trans ((add_le_add (len_sub _ _) le_rfl).trans ?_)
  rw [U.move_len]
  linarith only [hf,b x hx]

end

/-- The preimage of the normalized vector is also supplied. -/
structure Averaged (W : Window P ι N) (C δ : ℝ) extends Source W C δ where
  raw : ι → ℝ
  raw_support : W.Supported N raw
  equal : mean W.toMoves raw = v
  raw_size : len raw ≤ 2 * len v
  raw_drift : len (W.drift raw) ≤ δ

end BGT.Gap.Power.Ratio
