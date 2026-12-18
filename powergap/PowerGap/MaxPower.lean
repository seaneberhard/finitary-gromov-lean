/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RealTrace

/-! A local maximum along a chain of powers and the integral trace exponent it determines. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M B : ℕ} {f : ℕ → ℝ}

theorem local_maximum (big : 2 ≤ t) (mp : 0 < M)
    (start : 1 < f 1) (cap : ∀ i, f i ≤ (t:ℝ)^B) :
    ∃ k, 0 < k ∧ k ≤ M^B ∧ f 1 ≤ f k ∧
      ∀ j < M, f (k*(j+1)) ≤ (t:ℝ)*f k := by
  have tp : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  by_contra! bad
  have step (i : ℕ) (hi : i ≤ B) :
      ∃ k, 0 < k ∧ k ≤ M^i ∧ f 1 ≤ f k ∧ (t:ℝ)^i < f k := by
    induction i with
    | zero => exact ⟨1,by decide,by simp,le_rfl,by simpa using start⟩
    | succ i ih =>
      obtain ⟨k,p,l,v,u⟩ := ih (by omega)
      obtain ⟨j,hj,z⟩ := bad k p (l.trans (Nat.pow_le_pow_right mp (by omega))) v
      refine ⟨k*(j+1),by positivity,?_,?_,?_⟩
      · rw [pow_succ]
        exact Nat.mul_le_mul l hj
      · exact v.trans ((le_mul_of_one_le_left (by linarith) tp).trans z.le)
      · rw [pow_succ']
        exact (mul_lt_mul_of_pos_left u (by linarith)).trans z
  obtain ⟨k,_,_,_,lt⟩ := step B le_rfl
  exact lt.not_ge (cap k)

theorem choose_exponent {x : ℝ} (tp : 1 ≤ (t:ℝ)) {a b : ℕ}
    (bounds : a ≤ b) (lo : ((t:ℝ)^b)⁻¹ ≤ x) (hi : x ≤ ((t:ℝ)^a)⁻¹) :
    ∃ v, a ≤ v ∧ v ≤ b ∧ ((t:ℝ)^v)⁻¹ ≤ x ∧ x ≤ ((t:ℝ)^(v-1))⁻¹ := by
  let S := (Icc a b).filter (fun i => ((t:ℝ)^i)⁻¹ ≤ x)
  have n : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨bounds,le_rfl⟩,lo⟩⟩
  let v := S.min' n
  have h := mem_filter.mp (show v ∈ S from min'_mem _ _)
  obtain ⟨av,vb⟩ := mem_Icc.mp h.1
  refine ⟨v,av,vb,h.2,?_⟩
  rcases av.eq_or_lt with e|l
  · exact hi.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ tp (show v-1 ≤ a by omega)))
  by_contra! over
  have x : v-1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,over.le⟩
  have : v ≤ v-1 := min'_le _ _ x
  omega

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
