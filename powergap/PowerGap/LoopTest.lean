/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceWeight

/-! The trace recurrence as a weight in its own differentiation identity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

variable {ε η : ℝ}

variable {S : E →L[ℝ] E} {R : Fin 4 → E →L[ℝ] E}

def loopTerm (S B X Y : E →L[ℝ] E) (i j : ℕ) : ℝ :=
  tau (adjoint S * (Y*X)^i) * tau (B*S*altWord X Y j) -
  tau (adjoint S * altWord X Y i) * tau (B*S*(X*Y)^j)

def loopSum (R : Fin 4 → E →L[ℝ] E) (B X Y : E →L[ℝ] E) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), ∑ r, loopTerm (R r) B X Y i (k-i)

theorem trace_small (b : ‖B‖ ≤ 1) (x : ‖X‖ ≤ 1) : |tau (B*X)| ≤ 1 :=
  (tau_bound _).trans (mul_small b x)

theorem loopTerm_bound (s : ‖S‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (i j : ℕ) : |loopTerm S B X Y i j| ≤ 2 := by
  have a := (adjoint.norm_map _).le.trans s
  have c := mul_small b s
  have aux {u v : ℝ} (p : |u| ≤ 1) (q : |v| ≤ 1) : |u*v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) q).trans p
  refine (abs_sub _ _).trans ((add_le_add
    (aux (trace_small a (pow_small (mul_small y x) i)) (trace_small c (alt_small x y j)))
    (aux (trace_small a (alt_small x y i)) (trace_small c (pow_small (mul_small x y) j)))).trans ?_)
  norm_num

theorem loopSum_bound (r : ∀ i, ‖R i‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (k : ℕ) :
    |loopSum R B X Y k| ≤ (k+1:ℝ) * 8 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      loopTerm_bound (r j) b x y i (k-i))).trans_eq ?_)
  norm_num

variable [Nontrivial E]

theorem Tangent.loop_term (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (s : ‖S‖ ≤ 1) (e : 0 ≤ ε) (l : Thin H ε) (i j : ℕ) :
    Weight (h.cayley (stride t)) t (5*(i+j)+10) ((i+j+2:ℝ)*(4*ε))
      (fun U => loopTerm S B X (Sketch.spun Z U) i j) := by
  have a := (adjoint.norm_map _).le.trans s
  have c := mul_small b s
  have p := (h.power_left big dim x z a e l i).mul (h.weight big dim x z c l j) big
    (fun U => trace_small a (pow_small (mul_small (spun_small z U) x) i))
    (fun U => trace_small c (alt_small x (spun_small z U) j))
  have q := (h.weight big dim x z a l i).mul (h.power_right big dim x z c e l j) big
    (fun U => trace_small a (alt_small x (spun_small z U) i))
    (fun U => trace_small c (pow_small (mul_small x (spun_small z U)) j))
  exact (p.sub q big).weaken (by omega) (le_of_eq (by ring))

theorem Tangent.loop_weight (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (r : ∀ i, ‖R i‖ ≤ 1) (e : 0 ≤ ε) (l : Thin H ε) (small : k+1 ≤ momentOrder t (finrank ℝ E)) :
    Weight (h.cayley (stride t)) t (5*k+12) ((k+1:ℝ)*(k+2)*16*ε)
      (fun U => loopSum R B X (Sketch.spun Z U) k) := by
  have d : (↑(range (k+1)).card:ℝ) ≤ tower t 4 := by
    rw [card_range]
    exact strong_dim big ((small.trans (moment_order_le big _)).trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
  have c : (↑(univ : Finset (Fin 4)).card:ℝ) ≤ tower t 4 := by
    simpa using four_cost big
  have p (i : ℕ) (hi : i ∈ range (k+1)) (j : Fin 4) (_ : j ∈ (univ : Finset (Fin 4))) :
      Weight (h.cayley (stride t)) t (5*k+10) ((k+2:ℝ)*(4*ε))
        (fun U => loopTerm (R j) B X (Sketch.spun Z U) i (k-i)) := by
    have u : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have a := h.loop_term big dim x z b (r j) e l i (k-i)
    rw [Nat.add_sub_of_le u,Nat.cast_sub u,add_sub_cancel] at a
    exact a
  have w := weight_sum (range (k+1)) (fun i hi => weight_sum univ (p i hi) c) d
  exact w.weaken le_rfl (le_of_eq (by simp only [card_range,card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring))

theorem Tangent.loop_average (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (a : MomentLaw law t Q J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (r : ∀ i, ‖R i‖ ≤ 1) (e : 0 ≤ ε) (l : Thin H ε)
    (s : ‖S‖ ≤ 1) (w : Thin (B*S) η) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => loopSum R B X (Sketch.spun Z U) k *
      tau (B*S*insertions X (Sketch.spun Z U) H k))| ≤
        (tower t 1164770)⁻¹ + (k+1:ℝ)*(k+2)*16*ε*η :=
  h.weighted big dim a x z (mul_small b s) w k
    (h.loop_weight big dim x z b r e l (by omega)) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
