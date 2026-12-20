/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OffLineCorrelation
public import PowerGap.MatrixTest
public import PowerGap.PolyMean

/-! Transport a degree-four test separately in its two independent rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

variable {Q : Submodule ℝ E} {μ : Law E} {t m : ℕ} {C : ℝ}

theorem back_chain (U V : Rot E) (M : E →L[ℝ] E) :
    back (U*V) M = back V (back U M) := by
  simp only [back,reverse_adj]
  simp only [mul_inv_rev,map_mul,mul_assoc]

theorem test_back (a : ‖A‖ ≤ 1) :
    MatrixTest 2 ((dR E)^2) (fun U => back U A) := by
  have t := ((test_op.adj.mul (MatrixTest.fixed a)).mul test_op)
  exact t.weaken (by decide) (by ring_nf; exact le_rfl)

theorem test_delta {F G : Rot E → E →L[ℝ] E} {C D : ℝ}
    {m n : ℕ} (f : MatrixTest m C F) (g : MatrixTest n D G)
    (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) :
    PolyTest ((m+n)+(m+n)) (4*(dR E * (C*D))^2)
      (fun R => ⟪lieDelta (F R) (G R) x,z⟫^2) := by
  have d := (f.mul g x z p q).sub ((g.mul f x z p q).weaken (le_of_eq (Nat.add_comm n m))
    (show dR E * (D*C) ≤ dR E * (C*D) by rw [mul_comm D C]))
  simp only [lieDelta,sub_apply,inner_sub_left,sq]
  exact (d.mul d).weaken le_rfl (by ring_nf; exact le_rfl)

theorem test_bracket_first (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) (S : Rot E) :
    PolyTest 4 (4*(dR E)^6) (fun R => (bracketEntry A B x z R S)^2) :=
  (test_delta (test_back a) (MatrixTest.fixed ((back_bound B S).trans b)) p q).weaken
    (by decide) (by ring_nf; exact le_rfl)

theorem test_bracket_second (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) (R : Rot E) :
    PolyTest 4 (4*(dR E)^6) (fun S => (bracketEntry A B x z R S)^2) :=
  (test_delta (MatrixTest.fixed ((back_bound A R).trans a)) (test_back b) p q).weaken
    (by decide) (by ring_nf; exact le_rfl)

omit [FiniteDimensional ℝ E] in
theorem draws_comm (μ : Law E) (f : Rot E → Rot E → ℝ) :
    twoDraw μ f = twoDraw μ (fun R S => f S R) := by
  simp only [twoDraw,Law.mean,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [FiniteDimensional ℝ E] in
theorem shift_second (l : MomentLaw μ t Q J K) (u : Admissible Q J K U)
    (o : m ≤ momentOrder t (finrank ℝ E)) (f : Rot E → Rot E → ℝ)
    (poly : ∀ R, PolyTest m C (f R)) :
    twoDraw μ (fun R S => f R (U*S)) ≤ twoDraw μ f + C*(tower t 1164810)⁻¹ := by
  have p (R : Rot E) : μ.mean (fun S => f R (U*S)) ≤ μ.mean (f R) + C*(tower t 1164810)⁻¹ :=
    sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (l.poly u o (poly R)))
  unfold twoDraw
  refine le_trans ?_ ((μ.mean_add _ (fun _ => C*(tower t 1164810)⁻¹)).trans
    (congrArg (_ + ·) (μ.mean_const _))).le
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (p _) (μ.pos i hi)

theorem shift_bracket (l : MomentLaw μ t Q J K) (u : Admissible Q J K U)
    (v : Admissible Q J K V) (o : 4 ≤ momentOrder t (finrank ℝ E))
    (a : ‖M‖ ≤ 1) (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) :
    twoDraw μ (fun R S => (bracketEntry (back U M) (back V M) x z R S)^2) ≤
      twoDraw μ (fun R S => (bracketEntry M M x z R S)^2) + 8*(dR E)^6*(tower t 1164810)⁻¹ := by
  let f (R S : Rot E) := (bracketEntry M M x z R S)^2
  have i := shift_second l v o (fun R S => f (U*R) S)
    (fun R => test_bracket_second a a p q (U*R))
  have j := shift_second l u o (fun S R => f R S) (test_bracket_first a a p q)
  have k : twoDraw μ (fun R S => f (U*R) (V*S)) ≤
      twoDraw μ f + 8*(dR E)^6*(tower t 1164810)⁻¹ := by
    refine i.trans ?_
    rw [draws_comm, draws_comm μ f]
    linarith only [j]
  simpa only [f,bracketEntry,back_chain] using k

end Sketch
end BGT.Gap.Power.Rotations
