/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscInterval
public import PowerGap.DiscLast

/-! Apply the strict recursion to both orders and both conjugate phases simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

def Clean (N : ℕ) (A B : MomentGrid) (b : Bool) (z : ℂ) :=
  ‖z‖ ≤ 1 → ‖z‖^N ≤ tol → Both N A b z → Both N B (!b) z →
  ∀ m < N, ‖residual N A B m z‖ ≤ 1/10000*2^m

theorem improve (p : 12 ≤ N) (f : Bounded A) (a : MixedStart A b) (d : MixedStart B (!b))
    (v : ‖z‖ ≤ 1) (ep : ‖z‖^N ≤ tol) (u : Both N A b z) (w : Both N B (!b) z)
    (r : Clean N A B b z) : StrictRound N A b z := by
  intro m l
  rcases l.eq_or_lt with rfl | l
  · exact last f b p v
  exact u.1.advance w.1 a d l f v ep (r v ep u w m l)

theorem Both.conjugate (v : Both N A b z) : Both N A b (conj z) :=
  ⟨v.2,by rw [starRingEnd_apply,starRingEnd_apply,star_star]; exact v.1⟩

theorem weak_origin (p : 12 ≤ N) (A : MomentGrid) (b : Bool) : Both N A b 0 := by
  rw [Both,map_zero]
  have u : Round N A b 0 := by
    intro m _
    rw [row_zero (by omega),norm_zero]
    exact mixedTail_nonneg _ _
  exact ⟨u,u⟩

theorem travel (p : 12 ≤ N) (f : Bounded A) (g : Bounded B)
    (a : MixedStart A true) (d : MixedStart B false)
    (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : ρ^N ≤ tol) (unit : ‖w‖ = 1)
    (reg : ∀ z, OnRadius w z → ‖z‖ ≤ ρ → Clean N A B true z ∧ Clean N B A false z) :
    Both N A true (ρ*w) := by
  have x := round_fence N A true
  have y := round_fence N B false
  have both := (x.and x.conjugate).and (y.and y.conjugate)
  refine (both.travel e w ⟨weak_origin p A true,weak_origin p B false⟩ ?_).1
  rintro s sp sr ⟨u,v⟩
  have on : OnRadius w (s*w) := ⟨s,sp,sr.trans j,Or.inl rfl⟩
  have eq : ‖(s:ℂ)*w‖ = s := by rw [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_of_nonneg sp]
  have r := eq.le.trans sr
  have rc : ‖conj ((s:ℂ)*w)‖ ≤ ρ := by rw [Complex.norm_conj]; exact r
  have ep := (pow_le_pow_left₀ (norm_nonneg _) r N).trans k
  have ec := (pow_le_pow_left₀ (norm_nonneg _) rc N).trans k
  obtain ⟨h₁,h₂⟩ := reg _ on r
  obtain ⟨k₁,k₂⟩ := reg _ on.conjugate rc
  exact ⟨⟨improve p f a d (r.trans j) ep u v h₁,
           improve p f a d (rc.trans j) ec (Both.conjugate u) (Both.conjugate v) k₁⟩,
         ⟨improve p g d a (r.trans j) ep v u h₂,
           improve p g d a (rc.trans j) ec (Both.conjugate v) (Both.conjugate u) k₂⟩⟩

end Disc

end Sketch
end BGT.Gap.Power.Rotations
