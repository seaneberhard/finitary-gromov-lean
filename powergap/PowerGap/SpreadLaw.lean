/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SymLaw

/-! A geometric restart for short averages. The mass going back to the identity does not depend on the test function. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

def restartMark (p : Mark E × Mark E) : Mark E :=
  (p.1.1+p.2.1+1,p.1.2*p.2.2)

def restartAtoms (μ ν : Law E) := (μ.atoms ×ˢ ν.atoms).image restartMark

def restartMass (μ ν : Law E) (i : Mark E) :=
  ∑ p ∈ μ.atoms ×ˢ ν.atoms, if restartMark p = i then μ.mass p.1 * ν.mass p.2 else 0

theorem restart_eval (μ ν : Law E) (f : Rot E → ℝ) :
    ∑ i ∈ restartAtoms μ ν, restartMass μ ν i * f i.2 =
      μ.mean (fun U => ν.mean (fun V => f (U*V))) := by
  unfold restartMass
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ μ.atoms ×ˢ ν.atoms, μ.mass p.1 * ν.mass p.2 * f (restartMark p).2 := by
      refine sum_congr rfl fun p hp => ?_
      simp only [ite_mul,zero_mul,sum_ite_eq,ite_eq_left
        (show restartMark p ∈ restartAtoms μ ν from mem_image_of_mem _ hp)]
    _ = _ := by
      rw [sum_product]
      simp only [Law.mean,smul_eq_mul,mul_sum,restartMark,mul_assoc]

theorem restart_pos (μ ν : Law E) (i : Mark E) : 0 ≤ restartMass μ ν i :=
  sum_nonneg fun p hp => by
    split
    · exact mul_nonneg (μ.pos _ (mem_product.mp hp).1) (ν.pos _ (mem_product.mp hp).2)
    exact le_rfl

theorem restart_ne (μ ν : Law E) {i : Mark E} (hi : i ∈ restartAtoms μ ν) :
    i ≠ (0,1) := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hi
  simp [restartMark]

def restarted (μ ν : Law E) (tp : 0 ≤ θ) (ts : θ ≤ 1) : Law E where
  atoms := insert (0,1) (restartAtoms μ ν)
  mass := fun i => if i = (0,1) then θ else (1-θ)*restartMass μ ν i
  pos := fun i _ => by
    split
    · exact tp
    exact mul_nonneg (sub_nonneg.mpr ts) (restart_pos _ _ _)
  total := by
    rw [sum_insert (fun h => restart_ne μ ν h rfl),ite_eq_left rfl]
    have h : ∑ i ∈ restartAtoms μ ν, restartMass μ ν i = 1 := by
      simpa only [mul_one,Law.mean_const] using restart_eval μ ν (fun _ => 1)
    rw [sum_congr (s₂ := restartAtoms μ ν) (g := fun i => (1-θ)*restartMass μ ν i)
      rfl (fun i hi => ite_eq_right (restart_ne μ ν hi)),← mul_sum,h]
    ring

theorem restarted_mean (μ ν : Law E) (tp : 0 ≤ θ) (ts : θ ≤ 1) (f : Rot E → ℝ) :
    (restarted μ ν tp ts).mean f =
      θ*f 1 + (1-θ)*μ.mean (fun U => ν.mean (fun V => f (U*V))) := by
  rw [← restart_eval μ ν f]
  unfold Law.mean restarted
  simp only [smul_eq_mul,sum_insert (show (0,1) ∉ restartAtoms μ ν from
    fun h => restart_ne μ ν h rfl)]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [ite_eq_right (restart_ne μ ν hi),mul_assoc]

theorem restarted_short (one : 1 ∈ H) (tp : 0 ≤ θ) (ts : θ ≤ 1)
    (s : μ.Short H q) (r : ν.Short H n) : (restarted μ ν tp ts).Short H (q+n+1) := by
  intro i hi
  rw [mem_marks]
  rcases mem_insert.mp (show i ∈ insert (0,1) (restartAtoms μ ν) from hi) with w|w
  · subst i; simp
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp w
  obtain ⟨a,b⟩ := mem_marks.mp (s (mem_product.mp h).1)
  obtain ⟨c,d⟩ := mem_marks.mp (r (mem_product.mp h).2)
  change x.1+y.1+1 ≤ q+n+1 ∧ x.2*y.2 ∈ H^(x.1+y.1+1)
  rw [pow_succ,pow_add]
  exact ⟨Nat.add_le_add_right (Nat.add_le_add a c) _,by simpa using Finset.mul_mem_mul (Finset.mul_mem_mul b d) one⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
