/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioRead
public import PowerGap.AtPeak

/-! Three linear families suffice. The drift is averaged before testing, and a double average compares consecutive translates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

open Wave
namespace Averaged

variable (F : Averaged W C δ)

def tests (j : Fin 3) : G × G → ι → ℝ :=
  ![single W F.raw, single W (W.drift F.raw), diff W F.raw] j

structure Seen (v : ι → ℝ) (t : ℝ) : Prop where
  value : ∀ x ∈ P.dom^(4*N), |v ⬝ᵥ W.move x F.v| ≤ 2*(t+1)*len F.v
  drift : ∀ x ∈ P.dom^(4*N), |v ⬝ᵥ W.move x (W.drift F.v)| ≤ (t+1)*δ
  short : ∀ x ∈ P.dom^(4*N), ∀ y ∈ P.dom, x*y ∈ P.dom^(4*N) →
    |v ⬝ᵥ W.move x (W.jump F.v y)| ≤ (t+1)*(3*(C+2*δ))

theorem seen (h : Overlap S r P) (p : 0 ≤ t)
    (cap : ∀ j, Cost P N v t (F.tests j)) : F.Seen v t := by
  have u : W.Supported N (W.drift F.raw) := by
    rw [drift_eq,F.equal]
    intro i hi
    by_cases e : F.v i = 0
    · exact F.raw_support i (fun a => hi (by simp [e,a]))
    exact F.supp i e
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have a := read W h p F.raw_support hx (v := v) (cap 0)
    rw [F.equal] at a
    exact a.trans ((mul_le_mul_of_nonneg_left F.raw_size (by linarith : 0 ≤ t+1)).trans_eq (by ring))
  · intro x hx
    have a := read W h p u hx (v := v) (cap 1)
    rw [← mean_drift,F.equal] at a
    exact a.trans (mul_le_mul_of_nonneg_left F.raw_drift (by linarith))
  intro x hx y hy hxy
  have b := F.supp
  have c := F.short
  rw [← F.equal] at b c
  have e := read_diff W h p F.raw_support b hx hy hxy
    (fun _ hu => mean_step _ F.raw_drift c hu) (v := v) (cap 2)
  rwa [F.equal] at e

theorem gather (h : Overlap S r P) (p : 0 ≤ t)
    (cap : (∑ i ∈ (univ : Finset (Fin 3)) ×ˢ (Space P N ×ˢ Space P N),
      Penalty (F.tests i.1 i.2) v) ≤ (P.dom.card:ℝ)^2 * exp t) : F.Seen v t := by
  rw [Finset.sum_product] at cap
  refine F.seen h p fun j => ?_
  exact le_trans (single_le_sum (f := fun i => ∑ a ∈ Space P N ×ˢ Space P N,
    Penalty (F.tests i a) v) (fun _ _ => sum_nonneg fun _ _ => penalty_nonneg _ _)
    (mem_univ j)) cap

end Averaged

end BGT.Gap.Power.Ratio
