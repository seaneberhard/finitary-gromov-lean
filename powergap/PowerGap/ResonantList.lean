/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RealPhases

/-! At the first exceptional power the earlier traces are small and every multiple remains close to a phase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {D : Finset (Rot E)} {Q H r q : ℕ} {ε θ : ℝ} {w : Labels E → ℂ}

theorem Phases.norm (p : Phases J V w) (k : ℕ) :
    ‖∑ i, (w i)^k‖ = Fintype.card (Labels E) * bias J (V^k) := by
  rw [p.power,norm_mul,Complex.norm_natCast]
  rfl

theorem Phases.moments (p : Phases J V w)
    (low : ∀ j, 0 < j → j < r → bias J (V^j) ≤ 1/100)
    (flat : FlatPowers J (V^r) H ε) : Moments w H r ε := by
  refine ⟨p.unit,?_,?_⟩
  · intro j jp hj
    rw [p.norm]
    exact (mul_le_mul_of_nonneg_left (low j jp hj) (by positivity)).trans_eq (by ring)
  intro j hj
  simp_rw [← pow_mul]
  rw [p.norm,pow_mul]
  have g := mul_le_mul_of_nonneg_left (flat j hj.le)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Labels E)))
  rwa [mul_sub,mul_one] at g

theorem identity_phases [Nontrivial E] (s : ScalarList J K) :
    Phases J 1 (1 : Labels E → ℂ) := by
  refine ⟨by simp,?_⟩
  intro k
  simp [rotTrace,ctau_one (scalar_skew (scalar_cases s).1)]

theorem choose_phases [Nontrivial E] (s : ScalarList J K) (a : Commute J (op V)) :
    ∃ w, Phases J V w ∧ (V = 1 → w = 1) := by
  by_cases e : V = 1
  · subst V; exact ⟨1,identity_phases s,fun _ => rfl⟩
  obtain ⟨v,p⟩ := phase_list s a
  exact ⟨v,p,fun h => (e h).elim⟩

theorem first_order [Nontrivial E] (s : ScalarList J K) (b : Early D J ε θ)
    (a : EarlyOrbit D J H Q V) (hp : 0 < H) (en : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (p : Phases J V w) (start : bias J V ≤ 1/100)
    (high : ∃ j ∈ Icc 1 Q, 1/100 < bias J (V^j)) :
    ∃ r, 2 ≤ r ∧ r ≤ Q ∧ Moments w H r ε := by
  let u := (Icc 1 Q).filter (fun j => 1/100 < bias J (V^j))
  have ne : u.Nonempty := by
    obtain ⟨j,hj,g⟩ := high
    exact ⟨j,mem_filter.mpr ⟨hj,g⟩⟩
  let r := u.min' ne
  obtain ⟨hr,h⟩ := mem_filter.mp (show r ∈ u from min'_mem u ne)
  obtain ⟨rp,rq⟩ := mem_Icc.mp hr
  have n : r ≠ 1 := by
    intro e
    rw [e,pow_one] at h
    exact h.not_ge start
  refine ⟨r,by omega,rq,p.moments ?_ (b.flat s en tiny hp
    (fun j hj => a.lift rq j (by omega)) h)⟩
  intro j jp hj
  exact le_of_not_gt fun g => hj.not_ge (min'_le u j (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨jp,by omega⟩,g⟩))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
