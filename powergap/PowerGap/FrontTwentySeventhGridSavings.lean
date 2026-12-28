/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhGridDepth
public import PowerGap.FrontTwentySeventhCellPower

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! An entry grid shared by the terminal volume bound and each smaller test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def gridCount (d : ℕ) := 10^52*d

theorem ProbeSpace.large (s : ProbeSpace t) : 10^160 ≤ t :=
  s.1.trans (Nat.log_le_self _ _)

theorem grid_count_le (s : ProbeSpace t) (d : ℕ) : gridCount d ≤ t*d :=
  Nat.mul_le_mul_right _ (le_trans (by decide) s.large)

theorem grid_bound (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^71300000) :
    8*(gridCount d+1)*gridCount d+1 ≤ 2^(t^2) := by
  have kp : 0 < gridCount d := by unfold gridCount; positivity
  have k := (grid_count_le s d).trans (Nat.mul_le_mul_left _ dim)
  rw [← pow_succ'] at k
  have a : 8*(gridCount d+1)*gridCount d+1 ≤ 17*gridCount d^2 := by
    nlinarith only [kp]
  refine a.trans ((Nat.mul_le_mul (by omega : 17 ≤ t) (Nat.pow_le_pow_left k 2)).trans ?_)
  rw [← pow_mul,← pow_succ']
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self : t < 2^t).le _).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ((by decide : (71300000+1)*2+1 ≤ 10^160).trans s.large))

theorem grid_last_base (d : ℕ) : 8*gridCount d+1 ≤ 8*(gridCount d+1)*gridCount d+1 := by
  nlinarith only [Nat.zero_le ((gridCount d)^2)]

end

/-! Covering the local cap and the entry grid without consuming the price margin. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_overhead (big : 120000000 ≤ t) (floor : 53000000 ≤ A)
    (inc : d*t^4 ≤ t^A) (k₀ : k ≤ t*d) :
    t^26224603*4+t^2*k+1 < t^A := by
  have tp : 0 < t := by omega
  have a := Nat.pow_le_pow_right tp (by omega : 26224603+1 ≤ A)
  rw [pow_succ] at a
  have b := (Nat.mul_le_mul_right (t^26224603) (by omega : 16 ≤ t)).trans
    ((mul_comm _ _).le.trans a)
  have c : 2*(t^2*k) ≤ t^A := by
    refine le_trans ?_ inc
    have l := Nat.mul_le_mul (by omega : 2 ≤ t) (Nat.mul_le_mul_left (t^2) k₀)
    exact l.trans_eq (by ring)
  have p : 0 < t^26224603 := by positivity
  omega

theorem grid_cost (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^71300000)
    (floor : 53000000 ≤ A) (inc : d*t^4 ≤ t^A) :
    2*(2^(t^26224603*4)*(8*(gridCount d+1)*gridCount d+1)^gridCount d) < 2^(t^A) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (grid_bound big s dp dim) _)))
  rw [← pow_mul,← pow_add,← pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (grid_overhead big floor inc (grid_count_le s d))

end

/-! The terminal bound for the sequence of product covers. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_last (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^71300000) (A : ℕ) :
    2^(t^26224603*4)*(8*gridCount d+1)^(d^2) < 2^(t^(A+4*t+2)) := by
  have tp : 0 < t := by omega
  have h := (grid_last_base d).trans (grid_bound big s dp dim)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have v : d^2*t^4 ≤ t^(A+4*t+2) := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dim 2)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  exact lt_trans (Nat.lt_succ_self _) (grid_overhead big (by omega) v
    (Nat.le_mul_of_pos_left _ tp))

end

/-! All backward steps fit in the adjusted product window. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_shrink (big : 120000000 ≤ t) :
    4^t ≤ heightN t 26221270 := by
  have a : 4 ≤ heightN t 4 := height_const big (by decide) (by decide)
  exact (Nat.pow_le_pow_left a t).trans (height_raise big (by decide) le_rfl)

theorem grid_span (big : 120000000 ≤ t) :
    (4^t*heightN t 26221270)^t ≤ heightN t 26231270 := by
  have a := Nat.mul_le_mul_right (heightN t 26221270) (grid_shrink big)
  rw [← sq] at a
  have b := a.trans (height_raise big (by decide : 26221270 < 26227937) (by omega))
  exact (Nat.pow_le_pow_left b t).trans (height_raise big (by decide) le_rfl)

def gridTheta (t : ℕ) : ℝ := (tower t 26222937)⁻¹

theorem grid_fine (big : 120000000 ≤ t) :
    gridTheta t ≤ ((heightN t 26221270:ℝ)^100)⁻¹ := by
  rw [height_cast]
  exact inv_anti₀ (pow_pos (tower_pos _ _) _) (tower_raise (by omega) (by decide) (by omega))

theorem grid_macro (big : 120000000 ≤ t) (s : ProbeSpace t) (lo : 3 ≤ j) :
    (tower t j)⁻¹ ≤ 1/10^160 := by
  have p : 0 < t := by omega
  have a : t ≤ heightN t j :=
    height_poly big (by rw [pow_one] : t ≤ t^1) (one_le_pow₀ p) lo
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  rw [← height_cast]
  exact_mod_cast s.large.trans a

end

/-! Resolution checks for block correction and the local four-dimensional count. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_precision (big : 120000000 ≤ t) (s : ProbeSpace t) :
    ((4:ℝ)^t*(2*gridTheta t))^2 ≤ 1/10^52/2 := by
  have h : (4:ℝ)^t ≤ tower t 26221270 := by
    rw [← height_cast]
    exact_mod_cast grid_shrink big
  have a := inv_fee big (by decide : 26221270 < 26222937) h
  have b := grid_macro big s (by decide : 3 ≤ 26221270)
  unfold gridTheta
  rw [mul_left_comm]
  refine (pow_le_pow_left₀ (by have := tower_pos t 26222937; positivity)
    (mul_le_mul_of_nonneg_left (a.trans b) (by norm_num : (0:ℝ) ≤ 2)) 2).trans ?_
  norm_num

theorem grid_fit (big : 120000000 ≤ t) (s : ProbeSpace t) :
    gridTheta t ≤ 1/10^12 ∧ 8*(tower t 26232603)⁻¹ ≤ gridTheta t ∧
      10+gridTheta t/2 ≤ 2^(t^26224603)*(gridTheta t/2) := by
  have z := grid_macro big s (by decide : 3 ≤ 26222937)
  refine ⟨z.trans (by norm_num),inv_const big (by decide) (by decide) (by norm_num),?_⟩
  have b := inv_const big (by decide : 26222937 < 26224603) (by decide)
    (by norm_num : (21:ℝ) ≤ 80000)
  have p : 21 ≤ tower t 26224603 * gridTheta t := by
    rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),mul_comm] at b
    exact b
  change 10+(tower t 26222937)⁻¹/2 ≤ tower t 26224603*((tower t 26222937)⁻¹/2)
  unfold gridTheta at p
  linarith only [p,z]

end

/-! Resolution relative to the inverse polynomial commutator test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_radius (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^71300000) :
    gridTheta t ≤ ((10:ℝ)^11*(d:ℝ)^5)⁻¹ := by
  have p : 0 < (d:ℝ) := by exact_mod_cast dp
  apply inv_anti₀ (by positivity)
  have c : (10:ℝ)^11 ≤ t := by exact_mod_cast (le_trans (by decide) s.large : 10^11 ≤ t)
  have y : (t:ℝ) ≤ tower t 4 := by
    rw [← height_cast]
    exact_mod_cast height_poly big (by rw [pow_one] : t ≤ t^1)
      (one_le_pow₀ (by omega : 1 ≤ t)) (by decide : 3 ≤ 4)
  have u : (d:ℝ)^5 ≤ tower t 4 := by
    simpa only [one_mul] using dim_fee big dim (by decide : 3 < 4)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 5+1 ≤ t)
  refine (mul_le_mul (c.trans y) u (by positivity) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise (by omega) (by decide) (by omega)

end

/-! Integer margins in the sampling cost and the final four-coordinate charge. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_numbers (dp : 0 < d) :
    0 < gridCount d ∧ (d:ℝ) ≤ gridCount d * (1/10^52:ℝ) ∧
      (gridCount d:ℝ) ≤ (gridCount d:ℝ)^2*(1/10^24:ℝ) ∧
      (d:ℝ) ≤ (gridCount d:ℝ)^2*(27*(1/10^24:ℝ)) := by
  have p : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have k : (d:ℝ) ≤ (d:ℝ)^2 := le_self_pow₀ p (by decide)
  unfold gridCount
  push_cast
  exact ⟨by positivity,by linarith only [],by linarith only [k,p],by linarith only [k,p]⟩

theorem grid_savings (big : 120000000 ≤ t) (e : ℕ)
    (h : (2*probeBits (2^e))^(2*10^49) ≤ t) (A i : ℕ) :
    (2*probeBits (2^e))^(2*10^49)*t^(A+4*i) ≤ t^(A+4*i+2) := by
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem grid_bits (big : 120000000 ≤ t) (floor : 53000000 ≤ A) :
    t^(A+4*0+2)+t^26224603*4 ≤ t^(A+3) := by
  have tp : 0 < t := by omega
  have a := Nat.pow_le_pow_right tp (by omega : 26224603 ≤ A+2)
  have h := Nat.mul_le_mul_left (t^(A+2)) (by omega : 5 ≤ t)
  rw [← pow_succ,show A+2+1=A+3 from rfl] at h
  rw [mul_zero,add_zero]
  omega

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
