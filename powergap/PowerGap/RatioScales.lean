/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioRestart
public import PowerGap.RatioModel
public import PowerGap.DimensionTransfer

/-! Choosing the inner rotation scale directly from the adjusted logarithmic radius. The smaller absolute criterion is used only after a separated long-product model becomes available. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

open Fractional

set_option exponentiation.threshold 25000000

/-- The two fixed constants can be increased to suit the compression argument. -/
def price (M : ℕ) (α C : ℝ) := coefficient M α / C^α
def startAt (M : ℕ) (C : ℝ) := C*(10^6*M)
variable {C : ℝ}

theorem price_pos (hi : 100 ≤ M) (p : 1 ≤ C) : 0 < price M α C :=
  div_pos (coefficient_pos hi α) (Real.rpow_pos_of_pos (by linarith) _)

theorem select_scale (hi : 100 ≤ M) (p : 1 ≤ C) (vu : 0 ≤ v) (up : 0 ≤ u)
    (big : startAt M C ≤ u) (low : u ≤ log D) :
    ∃ i, 10^6*(level M i:ℝ)*C ≤ log D ∧
      price M (1+v) C*u^(1+v) < log ((baseAt M i ^ weight v i:ℕ):ℝ) := by
  have cp : 0 < C := by linarith
  have high : 10^6*(M:ℝ) ≤ u/C := (le_div_iff₀ cp).mpr (by rw [mul_comm]; exact big)
  obtain ⟨i,a,b⟩ := choose_level hi high
  refine ⟨i, ((le_div_iff₀ cp).mp a).trans low, ?_⟩
  have e := exchange hi vu (div_nonneg up cp.le) b
  rw [Real.div_rpow up cp.le] at e
  rwa [price,div_mul_eq_mul_div,mul_div_assoc]

theorem target_fit (hi : 100 ≤ M) (p : 1 ≤ C) (low : 10^6*(level M i:ℝ)*C ≤ log D)
    (pos : 0 < D) : target (baseAt M i) ≤ D/2 := by
  have ll := level_high i hi
  have l : 10^6*(level M i:ℝ) ≤ log D :=
    (le_mul_of_one_le_right (by positivity) p).trans low
  have jp : 0 < baseAt M i := by unfold baseAt; positivity
  have jl : 4 ≤ baseAt M i :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ level M i)
  have charge : baseAt M i ^ 5022 ≤ D := by
    have lg : log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp only [baseAt,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    nlinarith only [l,Nat.cast_nonneg (α := ℝ) (level M i),
      mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α := ℝ) (level M i))]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  apply le_trans _ charge
  rw [show 5022 = 5020+2 by decide,pow_add]
  unfold target
  have big := jl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) (baseAt M i))
  nlinarith only [Nat.mul_le_mul_left (baseAt M i^5020) big]

theorem stop (s : Alphabet S) (fit : target J ≤ D/2)
    (r : Realized (S^(2*J^5021)).card J n)
    (p : RotationPacking J n (J^k)) (criterion : Criterion J k) : Good S D :=
  (criterion S s (r.short p)).mono (pow_subset_pow_right s.unit fit)

end BGT.Gap.Power.Ratio
