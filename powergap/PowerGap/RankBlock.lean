/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankUpgrade
public import PowerGap.CornerCost
public import PowerGap.Cap

/-! At the selected depth the rank threshold is evaluated one dimension level below the block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

theorem width_quarter {n r : ℕ} (np : 0 < n) (rp : 4 ≤ r) (space : i*r < n) :
    (i:ℝ)/(n:ℝ) ≤ 1/4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ rp).trans space.le

theorem outer_width (big : 6000001 ≤ t) (space : i*t^2265158 < t^3000001) :
    15/40000 ≤ (outer big).ρ i := by
  have p : 1 ≤ t := by omega
  have z := width_quarter (pow_pos p _) ((by omega : 4 ≤ t).trans
    (le_self_pow₀ p (by decide))) space
  change 15/40000 ≤ widthAt (t^3000001) 4 i
  unfold widthAt
  linarith only [z]

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

def Pressure (big : 6000001 ≤ t) (i : ℕ) (s : Finset I) (A : I → Rot F) (c : ℝ) :=
  ∀ q : ℕ, 2*q ≤ 2^(t^1899975) →
    Cap s A q (2^(t^4900004))
      (2*(c*(q:ℝ)*(outer big).δ i+(((2^(t^1899975):ℕ):ℝ)^100)⁻¹))

structure SecondBlock (big : 6000001 ≤ t) (i r : ℕ) (ρ : ℝ) (s : Finset I)
    (A : I → Rot F) : Prop where
  dim : finrank ℝ F ≤ t^3000001
  index : i < stageCount t
  rank : t^1899997 ≤ finrank ℝ F
  range : r = blockRank (Nat.log t (finrank ℝ F))
  width : 7/20000 ≤ ρ
  bits : 2^(2*(finrank ℝ F*t^1899997)) ≤ price s A ρ
  stable : NoSplitAfter s A (t^r) (3*t^3797738) ρ ((outer big).τ i)
  control : Pressure big i s A 4

omit [DecidableEq (Rot F)] in
theorem second_stable {m n p k : ℕ} {plan : Schedule n m p (t^3797768)}
    (big : 6000001 ≤ t) (stop : ¬ RankSplit plan (t^1897949) t blockRank k s A) :
    NoSplitAfter s A (t^blockRank (Nat.log t (finrank ℝ F))) (3*t^3797738) (plan.ρ k) (plan.τ k) := by
  have price : 3*t^3797738 ≤ splitPrice n m (t^1897949) (t^3797768) (finrank ℝ F) := by
    refine le_trans ?_ split_base
    exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact fun u sub keep b base P l k a c => stop ⟨u,sub,
    keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) price)),b,base,P,l,k,a,c⟩

omit [Finite I] [FiniteDimensional ℝ F] in
theorem Pressure.weaken (ctrl : Pressure big i s A 2) : Pressure big i s A 4 := by
  have p : 0 ≤ (outer big).δ i := by
    change 0 ≤ gap (stageCount t) (2^(t^1165050)) _
    unfold gap
    positivity
  intro q hq v sub sep
  apply ctrl q hq v sub
  intro X hx Y hy ne
  exact lt_of_le_of_lt (by linarith only [mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) p])
    (sep X hx Y hy ne)

end BGT.Gap.Power.Rotations
