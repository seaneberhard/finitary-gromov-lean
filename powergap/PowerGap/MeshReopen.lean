/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BridgeLength
public import PowerGap.TraceBudget
public import PowerGap.ArcWindow

/-! A large terminal mesh permits a shorter trace exponent directly, before the Ramsey step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {U V W : Rot E} {law : Law E} {t : ℕ} {a b c D : Finset (Rot E)}
  {i h q j k n e v z : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E}

theorem terminal_room (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ n+t^812901) :
    2*orbitLength t q j * testedLength t ≤ orbitLength t q (nextOpening t n) := by
  have a : testedLength t ≤ 2^(t^20200) := by
    simpa only [orbitLength,mul_zero,zero_add,mul_one] using tested_fit big 0 0
  have b : t^20200 ≤ t^812901 := Nat.pow_le_pow_right (by omega) (by decide)
  have a₀ : 0 < t^812901 := pow_pos (by omega) _
  have c : 3+(5*j+t^20200)+t^20200 ≤ 5*nextOpening t n+t^20200 := by unfold nextOpening; omega
  unfold orbitLength
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^3)) a).trans ?_
  rw [← mul_assoc,mul_right_comm _ (q+1),← pow_add,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)

theorem Ready.retry (p : Ready big i h S R J K)
    (scale : ArcScale t e (finrank ℝ E))
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (fit : nextOpening t n ≤ t^812902)
    (x : U ∈ (relatives S R)^orbitLength t q (n+t^812901))
    (y : V ∈ (relatives S R)^orbitLength t q (n+t^812901))
    (lo : openIndex e+2 < v) (hi : v ≤ 725016)
    (trace : invPower t (v-3+2) ≤ |tau (op (U⁻¹*V))|)
    (raw : RawOpening t J (U⁻¹*V)) :
    ∃ W ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ r, openIndex e+2 ≤ r ∧
      r < v ∧ OpeningWord t r J W := by
  let := Ready.nontrivial p
  have mem : U⁻¹*V ∈ (relatives S R)^(2*orbitLength t q (n+t^812901)) := by
    rw [two_mul,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) x) y
  have power (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^orbitLength t q (nextOpening t n) := by
    have w := pow_mem_pow (n := m) mem
    rw [← pow_mul] at w
    exact pow_subset_pow_right (Ready.has_one p)
      ((Nat.mul_le_mul_left _ bound).trans (terminal_room big q le_rfl)) w
  have all (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^openingSpan t q := by
    have wide := opening_wide (j := nextOpening t n) big q fit
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (power m bound)
  have idx := openIndex_range e
  obtain ⟨m,hm,r,cap,l,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    all (by omega : openIndex e+2 ≤ v-3+2) (by omega) trace raw.2
  exact ⟨_,power m hm,r,l,by omega,g⟩

theorem terminal_trace_parameters {e v : ℕ} (low : 1003 ≤ v) (hi : v ≤ 725016)
    (top : e ≤ 3000001) (sharp : 2*v+1549999 ≤ e+34) (small : e ≤ 2670000+2*v) :
    let j := e-2*v+40
    let k := j+2000-815400
    3 ≤ k ∧ k ≤ 2000000 ∧ 2+(k+811763+19) ≤ j ∧ j+5 ≤ 815760+k ∧
    j ≤ min (e+1) 3000001 ∧ v-3+2 ≤ 725016 ∧ min (e+1) 3000001 < j+(v-3+(v-3)) := by
  dsimp only
  omega

theorem Ready.terminal_screen (p : Ready big i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (fit : nextOpening t n ≤ t^812902)
    (lo : openIndex e+2 < v) (hi : v ≤ 725016) (sharp : 2*v+1549999 ≤ e+34)
    (small : e ≤ 2670000+2*v)
    (bad : ¬ ∃ W ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ r, openIndex e+2 ≤ r ∧
      r < v ∧ OpeningWord t r J W)
    (mesh : Mesh J ((relatives S R)^orbitLength t q (n+t^812901)) a) :
    a.card ≤ 2^(finrank ℝ E*t^(e-2*v+40+4)) := by
  let := Ready.nontrivial p
  have g : ArcScale t e (finrank ℝ E) := ⟨scale.lo,scale.lower,scale.upto,p.dim⟩
  have idx := openIndex_range e
  have top := scale.hi
  have jle : n+t^812901 ≤ t^812902 := by unfold nextOpening at fit; omega
  have safe : SafeFamily t ((relatives S R)^openingSpan t q) J a id :=
    fun _ x _ y => Ready.safe_orbit p jle (mesh.subset x) (mesh.subset y)
  have thin : ThinFamily a id J := by
    intro U x V y ne
    exact none.small ((safe U x V y).mem (by unfold openingPowers; exact pow_pos (by omega) _)
      (arcLength_pos t)) (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
      (mesh.low U x V y ne)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := terminal_trace_parameters (by omega : 1003 ≤ v) hi top sharp small
  refine terminal_trace_budget (j:=e-2*v+40) (i:=v-3) (k:=e-2*v+40+2000-815400)
    big g p.units none a safe thin h₁ h₂ h₃ h₄ h₅ h₆ h₇ ?_
  intro U x V y trace raw
  exact bad (Ready.retry p g none fit (mesh.subset x) (mesh.subset y) lo hi trace raw)

end Sketch
end BGT.Gap.Power.Rotations
