/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramTrace

/-! Two insertions with only the first index in common have small cross term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

omit [Fintype I] [Fintype D] in
theorem Ignores.skip (a : Ignores i X) (h : i ≠ j) (x : I → D) (u v : D) :
    X (update (update x i u) j v) = X (update x j v) := by
  rw [update_comm h,a _ _]

theorem three_updates (i j k : I) (T : (I → D) → ℝ) :
    (Fintype.card D:ℝ)^3 * ∑ x, T x =
      ∑ x, ∑ a, ∑ b, ∑ c, T (update (update (update x i a) j b) k c) := by
  rw [update_twice i j (fun x => ∑ c, T (update x k c)),updating_sum,pow_succ,mul_assoc]

theorem two_rows (M : D → D → ℝ) (cost : ∀ x : D → ℝ,
    energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) (x y : D → ℝ) :
    2*(∑ i, (∑ j, M i j*x j)*(∑ j, M i j*y j)) ≤ r*(energy x+energy y) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (cost x) (cost y))
  rw [energy,energy,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by
    linarith only [sq_nonneg ((∑ j, M i j*x j)-(∑ j, M i j*y j))]

omit [Fintype I] in
theorem term_local (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : Ignores i X) (b : Ignores j X) (c : Ignores i Y) (d : Ignores k Y)
    (M : D → D → ℝ) (x : I → D) :
    (∑ u, ∑ v, ∑ w,
      term M i j X (update (update (update x i u) j v) k w) *
      term M i k Y (update (update (update x i u) j v) k w)) =
      ∑ u, (∑ v, M u v*Y (update x j v))*(∑ w, M u w*X (update x k w)) := by
  simp only [term,update_of_ne ij,update_of_ne ik,update_of_ne jk,update_self,
    b.skip jk,a.skip ik,d _ _,c.skip ij,sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  ring

theorem term_cross [Nonempty D] (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : Ignores i X) (b : Ignores j X) (c : Ignores i Y) (d : Ignores k Y)
    (M : D → D → ℝ) (cost : ∀ x : D → ℝ,
      energy (fun i => ∑ j, M i j*x j) ≤ r*energy x) :
    2*((Fintype.card D:ℝ)^2 * ∑ x, term M i j X x * term M i k Y x) ≤
      r*(energy X + energy Y) := by
  have s := sum_le_sum (s := univ) (fun x _ => two_rows M cost
    (fun v => Y (update x j v)) (fun w => X (update x k w)))
  simp only [← mul_sum,← term_local ij ik jk a b c d,← three_updates i j k (fun x => term M i j X x * term M i k Y x),sum_add_distrib,
    energy,updating_sum j (fun x => (Y x)^2),updating_sum k (fun x => (X x)^2)] at s
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card D by positivity)
  unfold energy
  linarith only [s]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
