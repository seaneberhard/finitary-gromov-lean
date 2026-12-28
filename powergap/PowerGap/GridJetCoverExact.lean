/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverScale

/-! Finite interpolation with elementary hypotheses and explicit constants. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin retained retained_card)

open Growth.ScalarGrid.Laurent
open Growth.ScalarGrid.Farey (Controlled)
variable {α : Type} [Fintype α] [DecidableEq α] {N k A L J : ℕ}
    {Z : α → Fin N → ℂ} {r : α → ℕ} {ε t : ℝ}

theorem power_time (kp : 4 ≤ k) (big : 1024 ≤ k*L)
    (p : 0 ≤ t) (q : t ≤ ((↑(k*L):ℝ)^10)⁻¹) : Time (rounds k) L t := by
  have a : timePrice k L * t ≤ 1 := by
    apply (mul_le_mul (time_tenth kp big) q p (by positivity)).trans
    have y : (0:ℝ) < ↑(k*L) := by exact_mod_cast (show 0 < k*L by omega)
    rw [mul_inv_cancel₀ (by positivity)]
  refine ⟨p,?_⟩
  rw [eps,← one_div ((2:ℝ)^(40+10*rounds k)),le_div_iff₀ (by positivity)]
  convert a using 1
  unfold timePrice
  ring

theorem explicit_selector (c : ∀ i, Controlled (r i) (Z i) ε) (φ : α → Fin k ↪ Fin N)
    (dist : Function.Injective (fun i => Z i ∘ φ i))
    (rl : ∀ i, r i ≤ L) (ap : 0 < A) (kp : 4 ≤ k) (big : 1024 ≤ k*L)
    (room : 8*((N:ℝ)+((A+1)/2:ℕ)*ε) ≤ (k:ℝ)*((A+1)/2:ℕ))
    (budget : k ≤ A^2*J) (d : ∀ i, divisorBudget (r i) A J ≤ k) (h : margin k L A J)
    (i : α) :
    ∃ (Q : LP k) (nz : ∀ j a, (Z j ∘ φ j) a ≠ 0),
      (∀ j, Q-(if j = i then 1 else 0) ∈ (RingHom.ker (value (nz j)))^(J+1)) ∧
      Laurent.degree Q ≤ 132489*(k*L) ∧ weight Q ≤ Real.exp (8300*(↑(k*L):ℝ)) := by
  have lp := (c i).pos.trans_le (rl i)
  obtain ⟨Q,nz,ok,de,w⟩ := linear_selector c φ dist rl ap kp room budget
    (fun a => degree_uniform ap (d a) L) (h.small ap kp lp big) i
  refine ⟨Q,nz,ok,?_,w.trans (h.cost ap kp lp big)⟩
  have y : J ≤ k*L := ((Nat.le_succ J).trans (h.jet_le ap big)).trans
    (Nat.le_mul_of_pos_right k lp)
  have z : (J:ℝ) ≤ ↑(k*L) := by exact_mod_cast y
  have u : (Laurent.degree Q:ℝ) ≤ 132489*(↑(k*L):ℝ) := by
    unfold linearBound at de
    linarith only [de,z]
  exact_mod_cast u

end Growth.ScalarGrid.Multiscale

end
