/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalLedger
public import PowerGap.LocalCalibrate

/-! A dimension-linear surcharge suffices when only the finest probes need external records. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {t : ℕ}
set_option exponentiation.threshold 25000000
variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I] [Nontrivial E]

theorem local_budget (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^12000000)
    (dim : finrank ℝ E ≤ n) (sm : η ≤ ((2:ℝ)^(t^8))⁻¹)
    (gap : CentralGap C (2^(t^8)) (invPower n 116) η)
    (sh : OrbitDecay C f (2^(t^7)) (t^2)) (unit : ∀ k ≤ t^2, f k 1)
    (first : ∀ X ∈ C, f 0 X) (ne : s.Nonempty) (eq : relatives s R = C)
    (np : 0 < N)
    (cut : ∀ i₀ ∈ s, ∀ W ∈ (localLevel f (fun i => 16^i) C (t^2))^((n^6130)^(t^4)),
      ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅(R i₀)⁻¹*R i,W⁆) (invPower n 120))
    (sep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → invPower n 5 < ud (R i) (R k)) :
    s.card ≤ N^(t^4)*2^(t^15*finrank ℝ E) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have gain := local_cost_gain big large hi
  have pr := probe_cost_scale (E := E) large dim lo gain (by decide : 116+4 ≤ 990)
  have a := local_probe_size big hi
  have b := local_reach big le_rfl a
  have z := local_meta_small big large hi le_rfl a sm
  have g := (local_power_size big hi (by decide : 643 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)))
  have mp : 1 ≤ (n^6130)^(t^4) := by
    have : 0 < n := by omega
    exact Nat.one_le_pow _ _ (by positivity)
  have h := pr.count (local_meta_bound large dim lo gain z g) mp (by positivity)
    b.1 b.2 gap sh (fun i e => local_ceil big e.le) (fun _ _ => local_step _) unit
    rfl first ne eq np cut (local_last_bound large dim g) sep
  rw [mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_left _ (local_charge big _))

end Sketch
end BGT.Gap.Power.Rotations
