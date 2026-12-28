/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldCell
public import PowerGap.ProbeBudget

/-! Explicit scales for the adaptive and local arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Sketch
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {A C D P Q : Finset (Rot E)} {U V W : Rot E}
  {ξ η ε ρ σ τ : ℝ} {k m n d t : ℕ} {l s : List (Rot E × Rot E)}

variable {B H J K L j : ℕ}

def separationIndex (H : ℕ) := 48*12^H+1

theorem fine_level (n K H : ℕ) :
    fine (n^(12*K)) H = invPower n (K*(48*12^H)) := by
  simp only [fine, tolerance, level, invPower, power, Nat.cast_pow, ← inv_pow, ← pow_mul]
  congr 1
  ring

theorem record_resolution (big : 6000001 ≤ n) (low : 100 ≤ K) (H : ℕ) :
    2*invPower n K ^ separationIndex H ≤ fine (n^(12*K)) H := by
  rw [fine_level, invPower_pow]
  exact invPower_gain big (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega))
    (by norm_num)

theorem scale_large (big : 6000001 ≤ n) (low : 100 ≤ K) : n ≤ n^(12*K) :=
  le_self_pow₀ (by omega) (by omega)

theorem concrete_schedule (big : 6000001 ≤ n) (low : 100 ≤ K) (ks : 1 ≤ k)
    (slots : 1+B*k ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^k) (kn : k ≤ n)
    (words : m^H ≤ n^6) (length : L ≤ n^6) :
    Schedule n B H k m (level (n^(12*K))) (base (n^(12*K)))
      (L*fine (n^(12*K)) H) (fine (n^(12*K)) H) := by
  have nt := scale_large big low
  refine set_schedule (le_trans (by omega) nt) nt ks slots width gain (kn.trans nt) ?_
  calc
    _ ≤ (n^6)^2 * n^6 := by gcongr
    _ = n^(6*2+6) := by rw [pow_add, pow_mul n 6 2]
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem concrete_room (big : 6000001 ≤ n) (low : 100 ≤ K)
    (count : B^H ≤ n^6) (dyad : 4*n^(12*K) ≤ 2^j) :
    2*((B^H:ℕ):ℝ)*base (n^(12*K)) + 2*((2:ℝ)^j)⁻¹ ≤ invPower n (12*K) := by
  have nt := scale_large big low
  refine test_room (T := n^(12*K)) (le_trans (by omega) nt) ?_ dyad
  calc
    _ ≤ n*n^6 := Nat.mul_le_mul (by omega) count
    _ = n^7 := (pow_succ' n 6).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem scale_near (big : 6000001 ≤ n) (low : 100 ≤ K) (words : m^H ≤ n^6) :
    (2*(((m^H:ℕ):ℝ)*(2*invPower n K)))^2 ≤ invPower n K := by
  have small : 16*power n 12*invPower n K ≤ 1 :=
    (power_inv_gain big (by omega : 12+0 < K) (by norm_num : (16:ℝ) ≤ 6000001)).trans
      (invPower_one big 0)
  have d : (((m^H:ℕ):ℝ))^2 ≤ power n 12 := by
    unfold power
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    exact (Nat.pow_le_pow_left words 2).trans_eq (pow_mul n 6 2).symm
  have p := (invPower_pos big K).le
  have z : 16*(((m^H:ℕ):ℝ))^2*invPower n K ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num)) p).trans small
  exact le_trans (le_of_eq (by ring)) (mul_le_of_le_one_left p z)

theorem scale_thin (big : 6000001 ≤ n) (low : 100 ≤ K) (dim : d ≤ n) :
    √(d:ℝ)*(4*invPower n K) ≤ 1 := by
  have z : √(d:ℝ) ≤ power n 1 := by
    simp only [power,pow_one]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,(Nat.cast_le.mpr dim).trans ?_⟩
    exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  rw [← mul_assoc, mul_comm _ 4]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num))
    (invPower_pos big K).le).trans
    ((power_inv_gain big (by omega : 1+0 < K) (by norm_num)).trans (invPower_one big _))

theorem scale_time (big : 6000001 ≤ n) (low : 100 ≤ K)
    (step : 2*(separationIndex H+1) ≤ n) (length : J ≤ n) :
    4*invPower n K*((2*(separationIndex H+1)*J:ℕ):ℝ) ≤ 1/2 := by
  have z : ((2*(separationIndex H+1)*J:ℕ):ℝ) ≤ power n 2 := by
    unfold power
    rw [sq]
    exact Nat.cast_le.mpr (Nat.mul_le_mul step length)
  have u : 8*power n 2*invPower n K ≤ 1 :=
    (power_inv_gain big (by omega : 2+0 < K) (by norm_num : (8:ℝ) ≤ 6000001)).trans
      (invPower_one big _)
  have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 8))
    (invPower_pos big K).le).trans u
  linarith only [h]

end BGT.Gap.Power.Rotations.ShortProbes
