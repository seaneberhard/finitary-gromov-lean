/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveBlockBracket

/-! Comparing averaged column motion and the metric on commutators. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace RealBlocks
open Phases Sample Matrix
open scoped Matrix

variable {G I B : Type} [Group G] [Fintype I] [DecidableEq I]
  {u v : I → ℝ} {s : Finset I} {x y z : G} {a b : ℝ}

namespace Motion
variable (F : Motion G I)

def square (x y : G) := pair (F.act x - F.act y) (F.act x - F.act y)

def colError (x y : G) (j : I) :=
  mag (F.act x *ᵥ Pi.single j 1 - F.act y *ᵥ Pi.single j 1)

theorem by_cols (x y : G) : F.square x y = ∑ j, (F.colError x y j)^2 := by
  simp only [square,pair,colError,mag_sq,dotProduct,mulVec_single_one]
  exact Finset.sum_comm

theorem col_on (x y : G) {j : I} (hj : j ∈ s) :
    F.colError x y j ≤ F.distance s x y := by
  have v := F.attains x y (on_axis hj)
  rw [mag_axis,mul_one] at v
  exact v

theorem col_max (x y : G) (j : I) : F.colError x y j ≤ 2 := by
  have v := (F.easy univ x y).2 _ (on_axis (mem_univ j))
  rw [mag_axis,mul_one] at v
  exact v

theorem square_op (x y : G) :
    F.square x y ≤ F.distance univ x y ^2 * Fintype.card I := by
  rw [by_cols]
  have le (j : I) : (F.colError x y j)^2 ≤ F.distance univ x y ^2 :=
    pow_le_pow_left₀ (mag_nn _) (F.col_on _ _ (mem_univ j)) _
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card I:ℝ)]
    using sum_le_sum (s := univ) (fun j _ => le j)

theorem energy_dist (x y : G) :
    energy (F.act x) (F.act y) = F.square (x⁻¹*y) (y*x⁻¹) := by
  unfold energy square pair
  rw [F.mul,F.mul,F.inv]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [pow_two]
  rfl

theorem test_cost (x y : G) (z : F.ambient.err x y ≤ a) (p : a^2 ≤ b) :
    energy (F.act x) (F.act y) ≤ b*Fintype.card I := by
  have h : F.ambient.err y x⁻¹ ≤ a := by
    rw [Gauge.inv_err,Gauge.err,Gauge.symm]
    exact z
  have u : F.distance univ (x⁻¹*y) (y*x⁻¹) ≤ a := by
    rw [F.flip]; exact h
  rw [F.energy_dist]
  exact (F.square_op _ _).trans
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (F.distance_nn _ _ _) u 2).trans p)
      (Nat.cast_nonneg _))

def missed (r : Finset B) (Q : B → Finset I) :=
  univ.filter (fun j => ∀ i ∈ r, j ∉ Q i)

theorem quiet_cost {r : Finset B} {Q : B → Finset I} (ok : ∀ i, F.stable (Q i))
    {U : Finset G} (q : Quiet (F.system Q ok) r U a) (x y : G) (hx : x ∈ U) (hy : y ∈ U) :
    F.square x y ≤ (2*a)^2 * Fintype.card I + 4*(missed r Q).card := by
  have est (j : I) :
      F.colError x y j ^2 ≤ (2*a)^2 + (if ∀ i ∈ r, j ∉ Q i then (4:ℝ) else 0) := by
    split
    · have z := pow_le_pow_left₀ (show 0 ≤ F.colError x y j from mag_nn _) (F.col_max x y j) 2
      linarith only [z,sq_nonneg (2*a)]
    next miss =>
      push Not at miss
      obtain ⟨i,hi,hj⟩ := miss
      rw [add_zero]
      refine pow_le_pow_left₀ (mag_nn _) ((F.col_on x y hj).trans ?_) _
      refine (F.triangle (Q i) x 1 y).trans ?_
      rw [F.flip _ 1 y,two_mul]
      exact add_le_add (q i hi x hx) (q i hi y hy)
  rw [by_cols]
  refine (sum_le_sum (s := univ) (fun j _ => est j)).trans ?_
  rw [sum_add_distrib,← sum_filter, sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  unfold missed
  exact le_of_eq (by ring)

end Motion
end RealBlocks
end Growth.Sieve
