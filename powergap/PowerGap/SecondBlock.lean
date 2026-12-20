/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DoubleShift
public import PowerGap.DoubleDepth
public import PowerGap.CornerCost
public import PowerGap.Cap

/-! Using the second range of cuts preserves the density needed for the scalar stage. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 1200000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 600001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

def Pressure (big : 600001 ≤ t) (i : ℕ) (s : Finset I) (A : I → Rot F) (c : ℝ) :=
  ∀ q : ℕ, 2*q ≤ 2^(t^206250) →
    Cap s A q (2^(t^506404))
      (2*(c*(q:ℝ)*(outer big).δ i+(((2^(t^206250):ℕ):ℝ)^100)⁻¹))

structure SecondBlock (big : 600001 ≤ t) (i r : ℕ) (ρ : ℝ) (s : Finset I)
    (A : I → Rot F) : Prop where
  dim : finrank ℝ F ≤ t^300000
  index : i < stageCount t
  rank : t^206398 ≤ finrank ℝ F
  range : r = 203300 ∨ r = 220090 ∧ t^250701 ≤ finrank ℝ F
  width : 7/20000 ≤ ρ
  bits : 2^(2*(finrank ℝ F*t^206398)) ≤ price s A ρ
  stable : NoSplitAfter s A (t^r) (3*t^409490) ρ ((outer big).τ i)
  control : Pressure big i s A 4

omit [DecidableEq (Rot F)] in
theorem inner_rank (big : 600001 ≤ t)
    (h : t^457100 ≤ 32*t^250701*d) : t^206398 ≤ d := by
  have tp : 0 < t := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*t^250701)
  refine le_trans ?_ h
  calc
    _ ≤ t*t^250701*t^206398 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = t^457100 := by rw [← pow_succ',← pow_add]

omit [DecidableEq (Rot F)] in
theorem second_stable {m n p k : ℕ} {plan : Schedule n m p (t^409520)}
    (big : 600001 ≤ t) (stop : ¬ Splits plan k s A) :
    NoSplitAfter s A p (3*t^409490) (plan.ρ k) (plan.τ k) := by
  have price : 3*t^409490 ≤ splitPrice n m p (t^409520) (finrank ℝ F) := by
    refine le_trans ?_ split_base
    exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact fun u sub keep b base P l k a c => stop ⟨u,sub,
    keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) price)),b,base,P,l,k,a,c⟩

omit [Finite I] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem Pressure.pass [DecidableEq (Rot E)] (ctrl : Pressure big i s A 2)
    (sub : u ⊆ s) (a : Tracks u A B L R ((outer big).δ j))
    (le : (outer big).δ i ≤ (outer big).δ j) : Pressure big j u B 4 := by
  have p : 0 ≤ (outer big).δ i := by
    change 0 ≤ gap (stageCount t) (2^(t^126240)) _
    unfold gap
    positivity
  intro q hq
  exact (ctrl q hq).pullback a sub (p.trans le) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg q : 0 ≤ (q:ℝ))])

omit [Finite I] [FiniteDimensional ℝ F] in
theorem Pressure.weaken (ctrl : Pressure big i s A 2) : Pressure big i s A 4 := by
  have p : 0 ≤ (outer big).δ i := by
    change 0 ≤ gap (stageCount t) (2^(t^126240)) _
    unfold gap
    positivity
  intro q hq v sub sep
  apply ctrl q hq v sub
  intro X hx Y hy ne
  exact lt_of_le_of_lt (by linarith only [mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) p])
    (sep X hx Y hy ne)

end BGT.Gap.Power.Rotations
