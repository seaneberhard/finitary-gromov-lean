/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdAverage

/-! One positive trace word and one low-dimensional subspace that captures all its approximate commutants. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

theorem ad_size (big : 600001 ≤ t) {d : ℝ} (p : 0 ≤ d) (a : d ≤ power t 300000) :
    2*d^2 / power t 33000 ≤ (↑(8*t^567000:ℕ):ℝ)*(1/2)^2 := by
  rw [div_le_iff₀ (power_pos big _),Nat.cast_mul,Nat.cast_ofNat]
  change 2*d^2 ≤ 8*power t 567000*(1/2)^2*power t 33000
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p a 2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [mul_assoc (8*power t 567000),mul_comm (((1:ℝ)/2)^2) (power t 33000),
    ← mul_assoc (8*power t 567000),mul_assoc (8:ℝ),power_mul,
    sq (power t 300000),power_mul]
  ring

def SparseAd (t : ℕ) (W : Rot E) (P : Submodule ℝ (E ⊗[ℝ] E)) : Prop :=
  invPower t 1519 ≤ tau (op W) ∧ finrank ℝ P ≤ 8*t^567000 ∧
    ‖adAverage W (t^33000)*Pᗮ.starProjection‖ ≤ 1/2

theorem BiasedWord.cut [Nontrivial E] (big : 600001 ≤ t) (d : finrank ℝ E ≤ t^300000)
    (a : BiasedWord t (t^33000) J W) : ∃ P, SparseAd t W P := by
  have h := a.2.trace_bound (pow_pos (by omega : 0 < t) _)
  have dim : dR E ≤ power t 300000 := by unfold dR power; exact_mod_cast d
  obtain ⟨P,k,p⟩ := small_singular (k := 8*t^567000) (by norm_num : (0:ℝ) < 1/2)
    (h.trans (ad_size big (dR_nonneg E) dim))
  exact ⟨P,a.1,k,p⟩

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {q i h : ℕ} {big : 600001 ≤ t}

theorem Design.sparse (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K) :
    ∃ W ∈ (relatives a R)^(t^304001*(q+1)), ∃ P, SparseAd t W P := by
  let := Ready.nontrivial p
  obtain ⟨W,w,b⟩ := d.biased p
  exact ⟨W,w,b.cut big p.dim⟩

end Sketch
end BGT.Gap.Power.Rotations
