/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FibreScore
public import PowerGap.AccumulatedError

/-! Centered isometries preserve the variance up to the squared drift. Rounding costs twice the squared radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {G : Type} [Monoid G] {f : G → V} {u : A → G} {x : V} {r : ℝ}

def subtractMean (p : Pool A) (T : A → V →L[ℝ] V) (a : A) := T a - p.avg T

def Preserves (p : Pool A) (T : A → V →L[ℝ] V) : Prop :=
  ∀ a ∈ p.supp, ∀ x, ‖T a x‖ = ‖x‖

theorem Pool.congr {W : Type} [AddCommMonoid W] [Module ℝ W] (p : Pool A) {f g : A → W}
    (h : ∀ a ∈ p.supp, f a = g a) : p.avg f = p.avg g :=
  sum_congr rfl (fun a ha => by rw [h a ha])

omit [FiniteDimensional ℝ V] in
theorem Preserves.avg (h : Preserves p T) (y : V) :
    p.avg (fun a => ‖T a y‖^2) = ‖y‖^2 :=
  (p.congr (g := fun _ => ‖y‖^2) (fun a ha => by rw [h a ha y])).trans (p.const _)

omit [FiniteDimensional ℝ V] in
theorem zero_mean (p : Pool A) (T : A → V →L[ℝ] V) : p.avg (subtractMean p T) = 0 := by
  unfold subtractMean
  rw [p.sub,p.const,sub_self]

omit [FiniteDimensional ℝ V] in
theorem Preserves.operate (h : Preserves p T) {a : A} (ha : a ∈ p.supp) (y : V) :
    ‖subtractMean p T a y‖ ≤ 2*‖y‖ := by
  have b := (p.size (fun a => T a y)).trans_eq (h.avg y)
  rw [p.apply] at b
  have d : ‖(p.avg T) y‖ ≤ ‖y‖ := le_of_sq_le_sq b (norm_nonneg _)
  rw [subtractMean,sub_apply]
  apply (norm_sub_le (T a y) ((p.avg T) y)).trans
  rw [h a ha y,two_mul]
  exact add_le_add le_rfl d

omit [FiniteDimensional ℝ V] in
theorem Preserves.center (h : Preserves p T) : Centered p (subtractMean p T) where
  vanish := zero_mean p T
  bound a ha := (subtractMean p T a).opNorm_le_bound (by norm_num) (h.operate ha)

omit [FiniteDimensional ℝ V] in
theorem Preserves.linear (h : Preserves p T) (y : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖acc (subtractMean p T) n b y‖^2) =
      n*(‖y‖^2-‖(p.avg T) y‖^2) := by
  have a := p.variance (fun a => T a y)
  rw [p.apply,h.avg] at a
  rw [h.center.second,← a]
  rfl

omit [FiniteDimensional ℝ V] in
theorem LocalError.fit (h : LocalError p D x f u r) (m : Centered p D) (hr : 0 ≤ r)
    {n : ℕ} {s : ℝ} (small : 1000000*(n:ℝ)*r ≤ 1) (accurate : 1000000*(n:ℝ)*r^2 ≤ s) {z : Batch A n → V} {ε : ℝ}
    (coarse : 1000000*ε^2 ≤ n*s)
    (close : ∀ b ∈ (p.batch n).supp, ‖f (product u n b)-z b‖^2 ≤ ε^2) :
    (p.batch n).avg (fun b => ‖acc D n b x-z b‖^2) ≤ n*s/32 := by
  have a := h.total m hr n (by linarith only [small])
  have b := (p.batch n).mono (f := fun b => ‖acc D n b x-z b‖^2)
    (g := fun b => 2*‖discrepancy f u D x n b‖^2 + 2*ε^2) (by
      intro b hb
      let v := f (product u n b)-z b
      let w := discrepancy f u D x n b
      have t : ‖v-w‖^2 ≤ 2*‖v‖^2 + 2*‖w‖^2 := by
        rw [norm_sub_sq_real]
        linarith only [norm_add_sq_real v w,sq_nonneg ‖v+w‖]
      rw [show v-w = acc D n b x-z b by unfold v w discrepancy; abel] at t
      have ht : ‖v‖^2 ≤ ε^2 := close _ hb
      apply t.trans
      unfold w
      linarith only [ht])
  rw [Pool.add,Pool.mul,Pool.const] at b
  have d := mul_le_mul_of_nonneg_right accurate (Nat.cast_nonneg n)
  linarith only [a,b,d,coarse,sq_nonneg ε]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
