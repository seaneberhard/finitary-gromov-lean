/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcRestart

/-! The sampled orbit retains enough separated points for the Ramsey argument after the mean iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

variable {t k d j z : ℕ}

theorem ramsey_cost (big : 6000001 ≤ t) (dp : 0 < d) (modest : z ≤ 605000)
    (budget : k ≤ d*t^1577799) :
    2^k*(t^(z+1)*(t^(z+1)*(2^(d*t^848488)+1)^(t^(z+1)))) ≤ 2^(d*t^1577809) := by
  let M := d*t^848488
  let N := t^(z+1)
  have p : 0 < t := by omega
  have mp : 0 < M := Nat.mul_pos dp (pow_pos p _)
  have u : 2^M+1 ≤ 2^(M+1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have h : N ≤ 2^N := (Nat.lt_two_pow_self (n := N)).le
  have half : M*N ≤ d*t^1577799 := by
    unfold M N
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by omega))
  have m : N ≤ M*N := Nat.le_mul_of_pos_left _ mp
  have wide : 5*(d*t^1577799) ≤ d*t^1577809 := by
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right p (by decide)
  refine (Nat.mul_le_mul_left (2^k) (Nat.mul_le_mul h (Nat.mul_le_mul h
    (Nat.pow_le_pow_left u N)))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,add_mul,one_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq (Rot E)] {J K : E →L[ℝ] E} {S₀ : Type} [Finite S₀] {S : Finset S₀}
  {R : S₀ → Rot E} {i h q : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q P : Submodule ℝ E}
  {a b c : Finset (Rot E)}

theorem bridge_size (p : Ready big i h S R J K) (r : Design law Q q t i h S R J K)
    (o : ArcOrbit (relatives S R) t q j P b c) (price : c.card ≤ 2^k*a.card)
    (budget : k ≤ finrank ℝ E*t^1577799) (modest : z ≤ 605000) :
    t^(z+1)*(t^(z+1)*(2^(finrank ℝ E*t^848488)+1)^(t^(z+1))) ≤ a.card := by
  let := Ready.nontrivial p
  obtain ⟨s,sub,ap,many⟩ := Sampling.stair_letters p r j
  have cover (V : Rot E) (w : V ∈ s) : ∃ U ∈ c, separation V U ≤ invPower t 200 := by
    obtain ⟨U,hv,g,_⟩ := o.net V (pow_subset_pow_right (Ready.has_one p)
      (by omega : orbitLength t q j ≤ 32*orbitLength t q j) (sub w))
    exact ⟨U,hv,g⟩
  choose! f mem close using cover
  have a₀ : s.card ≤ c.card := by
    refine card_le_card_of_injOn f mem ?_
    intro U u V v eq
    by_contra ne
    have f₁ := close U u
    rw [eq] at f₁
    have f₂ := close V v
    rw [separation_symm] at f₂
    apply (ap _ u _ v ne).not_ge
    refine ((separation_tri _ _ _).trans (add_le_add f₁ f₂)).trans ?_
    rw [← two_mul]
    exact invPower_gain big (by decide) (by norm_num)
  exact Nat.le_of_mul_le_mul_left ((ramsey_cost big finrank_pos modest budget).trans
    (many.le.trans (a₀.trans price))) (pow_pos (by decide) _)

end Sketch
end BGT.Gap.Power.Rotations
