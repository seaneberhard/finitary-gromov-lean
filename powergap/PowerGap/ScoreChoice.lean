/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FibreScore

/-! Discard fibres containing less than one part in one hundred million of the average size. -/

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

variable {J : Type} [DecidableEq J] {s : Finset A} {c : Finset J}

theorem choose_fibre {g : A → J} {f : A → ℝ} {u : ℝ} (h : s.Nonempty)
    (into : ∀ i ∈ s, g i ∈ c) (pos : 0 ≤ u)
    (bound : ∀ j ∈ c, (s.filter (fun i => g i = j)).Nonempty →
      (𝔼 i ∈ s with g i = j, f i) ≤ 10)
    (hi : u+1/10000000 < 𝔼 i ∈ s, f i) :
    ∃ j ∈ c, (s.filter (fun i => g i = j)).Nonempty ∧
      s.card ≤ (100000000*c.card)*(s.filter (fun i => g i = j)).card ∧
      u < 𝔼 i ∈ s with g i = j, f i := by
  have hc : 0 < c.card := card_pos.mpr ⟨_,into _ h.choose_spec⟩
  have k : 0 < 100000000*c.card := by positivity
  by_contra! z
  have w := sum_le_sum (s := c) fun j hj => small_fibre_bound pos k (bound j hj) (z j hj)
  rw [sum_fiberwise_of_maps_to into,sum_add_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul,
    ← Nat.cast_sum,card_eq_sum_card_fiberwise into |>.symm,← card_mul_expect] at w
  have r : (c.card:ℝ)*(10*s.card/↑(100000000*c.card)) = s.card*(1/10000000) := by
    push_cast
    have cp : 0 < (c.card:ℝ) := by exact_mod_cast hc
    field_simp
    ring
  rw [r,← mul_add] at w
  exact hi.not_ge (le_of_mul_le_mul_left w (by exact_mod_cast h.card_pos : 0 < (s.card:ℝ)))

theorem gain_fibre {g : A → J} {x : A → V} {z : J → V} {v : V} {L : V →L[ℝ] V}
    {P r : ℝ} (h : s.Nonempty) (into : ∀ i ∈ s, g i ∈ c) (hr : 0 < r) (hp : 0 < P)
    (size : ∀ i ∈ s, ‖x i‖^2 ≤ 4*r)
    (hi : P^2*(‖v‖^2 + r/4000000) + P^2*r/10000000 <
      (Pool.uniform h).avg (fun i => score P v L (x i) (z (g i)))) :
    ∃ a : Finset A, ∃ ha : a.Nonempty, a ⊆ s ∧ s.card ≤ (100000000*c.card)*a.card ∧
      ‖v‖^2+r/4000000 < ‖(Pool.uniform ha).avg x‖^2 := by
  let f := fun i => (P^2*r)⁻¹ * score P v L (x i) (z (g i))
  let u := r⁻¹*(‖v‖^2+r/4000000)
  have hP : 0 < P^2 := by positivity
  have b : ∀ j ∈ c, ∀ h' : (s.filter (fun i => g i = j)).Nonempty,
      (𝔼 i ∈ s with g i = j, f i) ≤ r⁻¹*‖(Pool.uniform h').avg x‖^2 := by
    intro j _ h'
    rw [Finset.expect_congr rfl (g := fun i => (P^2*r)⁻¹ * score P v L (x i) (z j))
      (fun i hi' => by unfold f; rw [(mem_filter.mp hi').2]),← Pool.scalar h',Pool.mul]
    refine (mul_le_mul_of_nonneg_left (fibre_score _ x v (z j) L hp.le)
      (by positivity : 0 ≤ (P^2*r)⁻¹)).trans_eq ?_
    field_simp
  have be : ∀ j ∈ c, (s.filter (fun i => g i = j)).Nonempty →
      (𝔼 i ∈ s with g i = j, f i) ≤ 10 := by
    intro j hj h'
    apply (b _ hj h').trans
    have t := ((Pool.uniform h').size x).trans ((Pool.uniform h').bound
      (fun i hi' => size i (mem_filter.mp hi').1))
    rw [inv_mul_le_iff₀ hr]
    linarith only [t,hr]
  have up : u+1/10000000 < 𝔼 i ∈ s, f i := by
    rw [← Pool.scalar h]
    unfold f u
    rw [Pool.mul,lt_inv_mul_iff₀ (by positivity),mul_add,← mul_assoc,
      mul_assoc (P^2) r r⁻¹,mul_inv_cancel₀ hr.ne',mul_one]
    linarith only [hi]
  obtain ⟨j,hj,h',card,inc⟩ := choose_fibre h into (by unfold u; positivity) be up
  exact ⟨_,h',filter_subset _ _,card,lt_of_mul_lt_mul_left (inc.trans_le (b _ hj h'))
    (by positivity : 0 ≤ r⁻¹)⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
