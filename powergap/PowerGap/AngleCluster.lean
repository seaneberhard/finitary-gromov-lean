/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LinearCode

/-! A large part of the diameter price can be retained with a fixed positive inner product against one center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

variable [FiniteDimensional ℝ E]

set_option exponentiation.threshold 25000000
variable {t m n : ℕ}

theorem angle_net {d : ℕ} (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (dp : 0 < d) (size : finrank ℝ E ≤ d*t^3000001)
    (h : ∀ i ∈ s, ‖f i‖ = 1) :
    ∃ r ⊆ s, r.card ≤ 2^(d*t^1512395) ∧
      ∀ i ∈ s, ∃ j ∈ r, invPower t 743805 ≤ ⟪f j,f i⟫ := by
  let x := 2-2*invPower t 743805
  have p : 0 ≤ x := by
    unfold x
    linarith only [invPower_tiny big (by decide : 1 ≤ 743805)]
  obtain ⟨r,hr,apart,close⟩ := net_exists s f (Real.sqrt_nonneg x)
  have code : SmallAngles r f (invPower t 743805) := by
    refine ⟨fun i hi => h i (hr hi),?_⟩
    intro i hi j hj ne
    have a := pow_le_pow_left₀ (Real.sqrt_nonneg x) (apart i hi j hj ne).le 2
    rw [Real.sq_sqrt p,norm_sub_sq_real,h i (hr hi),h j (hr hj)] at a
    unfold x at a
    linarith
  refine ⟨r,hr,code.rectangle_price (j := 1512392) big dim dp size (by decide) (by decide) (by decide),?_⟩
  intro i hi
  obtain ⟨j,hj,d⟩ := close i hi
  refine ⟨j,hj,?_⟩
  rw [norm_sub_rev] at d
  have a := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [Real.sq_sqrt p,norm_sub_sq_real,h i hi,h j (hr hj)] at a
  unfold x at a
  linarith

variable [Finite I] {F : Type} [NormedAddCommGroup F]

theorem angle_cluster {d : ℕ} (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (dp : 0 < d) (size : finrank ℝ E ≤ d*t^3000001)
    (h : ∀ i ∈ s, ‖f i‖ = 1) (ne : s.Nonempty) (A : I → F) (ρ : ℝ) :
    ∃ r ⊆ s, ∃ j ∈ s, cost s A ρ ≤ 2^(d*t^1512395)*cost r A ρ ∧
      ∀ i ∈ r, invPower t 743805 ≤ ⟪f j,f i⟫ := by
  classical
  obtain ⟨b,hb,c,v⟩ := angle_net big dim dp size h
  have ex (i : I) : ∃ j, i ∈ s → j ∈ b ∧ invPower t 743805 ≤ ⟪f j,f i⟫ := by
    by_cases u : i ∈ s
    · obtain ⟨j,hj,w⟩ := v i u
      exact ⟨j,fun _ => ⟨hj,w⟩⟩
    exact ⟨i,fun z => (u z).elim⟩
  choose g hg using ex
  obtain ⟨l,injl⟩ := number_labels I
  obtain ⟨r,sub,⟨i,hi⟩,p,m⟩ := select_color (fun k => l (g k)) s A ρ ne
  have k : (s.image (fun k => l (g k))).card ≤ 2^(d*t^1512395) := by
    refine (card_le_card (t := b.image l) ?_).trans (card_image_le.trans c)
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (hg z hz).1
  refine ⟨r,sub,g i,hb (hg i (sub hi)).1,p.trans (Nat.mul_le_mul_right _ k),?_⟩
  intro j hj
  rw [injl (m i hi j hj)]
  exact (hg j (sub hj)).2

end Sketch
end BGT.Gap.Power.Rotations
