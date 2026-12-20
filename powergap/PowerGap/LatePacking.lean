/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LateSlack

/-! The separation of two block words bounds their length. This permits a shorter horizon for the lifting step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n h r w i j p q : ℕ} {D z δ : ℝ} {a : Schedule n h r w}

set_option exponentiation.threshold 25000000

theorem late_packing {c m b : ℕ} (pp : 0 < p) (fit : m + b*r ≤ n) (mp : 0 < m)
    (fine : a.ρ b ≤ 1/2000) (room : Roomy a)
    (floor : ∀ i, b ≤ i → i*r < n → 2 ≤ (p:ℝ)*a.δ i)
    (expand : LimitedExpansion a q c) :
    LimitedPacking p m (2^h) c := by
  classical
  intro F _ _ _ _ A B dim size sep _ cover
  by_contra! many
  let W := fun x : A => (x:F ≃ₗᵢ[ℝ] F)
  have many' : 2^h ≤ price univ W (a.ρ b) := by
    apply many.trans
    rw [← Fintype.card_coe A,← card_univ]
    apply card_le_cost
    intro i _ j _ ne
    exact fine.trans_lt (sep i i.prop j j.prop (fun e => ne (Subtype.ext e)))
  obtain ⟨i,E,e₁,e₂,e₃,s,U,L,R,bi,_,pos,space,tracks,high,rank,mass,stop⟩ :=
    late_selection (tighter a room) (show b*r < n by omega) (by omega : finrank ℝ F + b*r ≤ n) many'
  obtain ⟨k,_,t,sub,big,apart⟩ := expand i s U pos space rank high mass stop
  have large : 1 < t.card := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans_lt big
  obtain ⟨X,hx,Y,hy,ne,_⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun _ => (0:ℕ)) (s := t) (t := {0}) (by simpa using large) (fun _ _ => mem_singleton_self _)
  have dp := floor i bi (by omega)
  have nn := a.nonneg i (by omega)
  have kp : 0 < k := by
    by_contra! z
    have g := card_le_card sub
    rw [show k = 0 by omega,pow_zero] at g
    exact large.not_ge (g.trans_eq (by simp))
  have len : 2*k ≤ p := by
    have f : 0 < a.δ i := pos_of_mul_pos_right (by linarith only [dp] : 0 < (p:ℝ)*a.δ i) (by positivity)
    have e := (apart X hx Y hy ne).trans_le ((norm_sub_le _ _).trans (add_le_add (norm_op X) (norm_op Y)))
    have y : 0 ≤ ((q:ℝ)^100)⁻¹ := by positivity
    have le : 2*(k:ℝ) ≤ p := le_of_mul_le_mul_right (by linarith only [dp,e,y]) f
    exact_mod_cast le
  have u := slack_width (show 1 ≤ (p:ℝ) by exact_mod_cast pp)
    (show 1 ≤ (k:ℝ) by exact_mod_cast kp) dp
  change Tracks s W U L R (3/4*a.δ i) at tracks
  refine big.not_ge ((packing_lift tracks (fun x _ => x.prop) len cover
    (by positivity) t sub ?_).trans size)
  intro x h y k' ne'
  have y' : 0 ≤ ((q:ℝ)^100)⁻¹ := by positivity
  linarith only [u,y',apart x h y k' ne']

end Sketch
end BGT.Gap.Power.Rotations
