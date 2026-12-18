/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioAverage

/-! Normalization after the last diffuse average. The two linear tests and the bound on all individual jumps are independent of cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open Wave
namespace Overlap
variable (h : Overlap S r P) (W : Window P ι N)
include h

theorem normalized (ctrl : (r:ℝ)^2*128 ≤ C) (cp : 1 ≤ C)
    (kp : 2 ≤ (k:ℝ)) (out : ∃ x ∈ P.dom^(2*N+1), x ∉ P.dom^(2*N))
    (supp : W.Supported (N-1) f) (pos : 0 < len f)
    (slow : (k:ℝ)^2 * len (W.drift f) ≤ len f)
    (cost : 2*((2*N+1:ℕ):ℝ) * C ≤ (k:ℝ)^2*δ) :
    Nonempty (Averaged W C δ) := by
  let g := mean W.toMoves f
  have hg : W.Supported N g :=
    W.larger (support_mean W supp (by omega)) (by have := W.pos; omega)
  have low : len f ≤ 2*len g := mean_low W.toMoves kp slow
  have ep : 0 < W.en g := by
    refine lt_of_le_of_ne (W.en_nonneg _) ?_
    intro z
    have e := h.escape W ctrl hg out
    rw [← z,mul_zero,sqrt_zero,mul_zero] at e
    linarith only [low,pos,e]
  let a := (sqrt (W.en g))⁻¹
  have ap : 0 < a := by unfold a; positivity
  let u := a • f
  let v := a • g
  have e : mean W.toMoves u = v := mean_smul W.toMoves a f
  have en : W.en v = 1 := (W.normalized ep).1
  have vs : W.Supported N v := fun i hi => hg i (fun b => hi (by simp [v,b]))
  have us : W.Supported N u := fun i hi =>
    W.larger supp (by omega : N-1 ≤ N) i (fun b => hi (by simp [u,b]))
  have sz : len u ≤ 2*len v := by
    unfold u v
    rw [len_smul,len_smul,abs_of_pos ap,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left low ap.le
  have d : len (W.drift u) ≤ δ := by
    have b := h.escape W ctrl vs out
    rw [en,mul_one] at b
    have t : sqrt C ≤ C := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [sq_sqrt (by linarith : 0 ≤ C)]
      nlinarith only [cp]
    have kp' : 0 < (k:ℝ) := by linarith
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^2)
    calc
      _ = a * ((k:ℝ)^2 * len (W.drift f)) := by
        unfold u
        rw [drift_scale,len_smul,abs_of_pos ap,mul_left_comm]
      _ ≤ a * len f := mul_le_mul_of_nonneg_left slow ap.le
      _ = len u := by unfold u; rw [len_smul,abs_of_pos ap]
      _ ≤ 2 * len v := sz
      _ ≤ _ := by linarith only [cost,b,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) (2*N+1))]
  refine ⟨⟨⟨v,vs,en,?_,?_⟩,u,us,e,sz,d⟩⟩
  · rw [← e,mean_drift]
    exact (mean_contraction _ _).trans d
  intro x hx
  have a' := h.jump W ctrl vs hx
  rw [en,mul_one] at a'
  exact le_of_sq_le_sq (a'.trans (by nlinarith only [cp])) (by linarith)

theorem gain (ctrl : (r:ℝ)^2*128 ≤ C) (cp : 1 ≤ C)
    (kp : 2 ≤ k) (out : ∃ x ∈ P.dom^(2*N+1), x ∉ P.dom^(2*N))
    (p : 0 < B) (start : 8*(k:ℝ)^2*C ≤ (B:ℝ)^2)
    (room : w*B+1+k+1 ≤ N) (cap : (P.dom^N).card < 2^w*P.dom.card)
    (cost : 2*((2*N+1:ℕ):ℝ) * C ≤ (k:ℝ)^2*δ) :
    Nonempty (Averaged W C δ) := by
  obtain ⟨f,supp,pos,small⟩ := h.smooth_wave W ctrl p (by omega : 0 < k) start room cap
  exact h.normalized W ctrl cp (by exact_mod_cast kp) out supp pos small cost

end Overlap

end BGT.Gap.Power.Ratio
