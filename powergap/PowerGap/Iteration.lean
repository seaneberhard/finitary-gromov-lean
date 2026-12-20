/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StepSize

/-! The induction on the logarithmic scale. All matrix input is isolated
in MatrixBound. The elementary one-scale proof verifies it at K = 10000. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

set_option exponentiation.threshold 25000000

variable {M K L i : ℕ}

def level (M i : ℕ) := M*10000^i
def baseAt (M i : ℕ) := 2^(level M i)

theorem level_step (M i : ℕ) : level M (i+1) = 10000*level M i := by
  unfold level
  ring

theorem level_high (i : ℕ) (high : 100 ≤ M) : 100 ≤ level M i :=
  high.trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem scale_power (high : 100 ≤ M) (kp : 0 < K) (cap : K ≤ 10000^3) (i : ℕ) :
    Scale (baseAt M (i+1)) (level M (i+1)) (K^(i+1)) (4*baseAt M i^5022) := by
  apply build_room (level_high i high) rfl (level_step M i) rfl (by positivity)
  apply (Nat.pow_le_pow_left cap _).trans
  rw [← pow_mul,mul_comm 3,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega : 0 < M)) _

/-- The matrix problem along the sequence of induction scales. -/
def MatrixBound (M K : ℕ) : Prop :=
  ∀ i : ℕ, OperatorPacking (baseAt M (i+1)) (K^(i+1))
    (baseAt M i) (baseAt M i ^ (K^i))

theorem unit_criterion (p : 0 < L) : Criterion L 1 := by
  intro G _ _ S s cap
  rw [pow_one] at cap
  have a : target L ≤ 2*L^5021 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right p (by decide))
  have b : L ≤ target L := by
    have := Nat.le_self_pow (by decide : 5020 ≠ 0) L
    unfold target
    omega
  exact .start (Squared.small_ball s
    ((card_le_card (pow_subset_pow_right s.unit a)).trans (cap.le.trans b)))

theorem MatrixBound.iterate (h : MatrixBound M K) (high : 100 ≤ M)
    (kp : 0 < K) (cap : K ≤ 10000^3) (i : ℕ) :
    Criterion (baseAt M i) (K^i) := by
  induction i with
  | zero =>
    rw [pow_zero]
    exact unit_criterion (by unfold baseAt; positivity)
  | succ i ih =>
    have m : baseAt M i ≤ baseAt M (i+1) := by
      unfold baseAt
      rw [level_step]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    intro G _ _ S s v
    exact (scale_power high kp cap i).operator_step (p := baseAt M i)
      (by unfold baseAt; positivity) m (le_of_eq (by ring)) (h i) ih S s v

/-- The quadratic rank cost already gives a complete induction for K = 10000. -/
theorem quadratic_matrix_bound (high : 10^12 ≤ M) : MatrixBound M 10000 := by
  intro i
  apply quadratic_packing
  unfold baseAt level
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [pow_succ]
  let t := (10000:ℕ)^i
  have p : 0 < t := by unfold t; positivity
  have a : 2*(t*10000)+4 ≤ 20004*t := by omega
  calc
    16*(2*(t*10000)+4)^2 ≤ 16*(20004*t)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)
    _ = (16*20004^2)*t^2 := by ring
    _ < M*t^2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = M*t*t := by ring

end BGT.Gap.Power
