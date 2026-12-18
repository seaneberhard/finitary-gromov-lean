/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioRank

/-! The bounded-radius argument. If the square has size below three halves of the marking, it is already the entire generated subgroup. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

theorem small_shift (s : Alphabet S) (size : 2*(S^2).card < 3*S.card)
    (x : G) (hx : x ∈ S^2) :
    S.card < 2*(S ∩ S.image (fun z => x*z)).card := by
  rw [sq] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
  let U := S.image (fun y => a⁻¹*y)
  let V := S.image (fun y => b*y)
  let W := S ∩ S.image (fun z => a*b*z)
  have eq (x : G) : (S.image (fun y => x*y)).card = S.card :=
    card_image_of_injective _ (fun _ _ e => mul_left_cancel e)
  have both : U ∪ V ⊆ S^2 := by
    intro z hz
    rw [sq]
    rcases mem_union.mp hz with hu|hv
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      exact mem_mul.mpr ⟨_,s.inv _ ha,_,hy,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact mem_mul.mpr ⟨_,hb,_,hy,rfl⟩
  have inc : (U ∩ V).image (fun y => a*y) ⊆ W := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_inter.mp hy
    refine mem_inter.mpr ⟨?_,?_⟩
    · obtain ⟨v,ht,rfl⟩ := mem_image.mp hu
      rwa [mul_inv_cancel_left]
    obtain ⟨v,ht,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,ht,mul_assoc _ _ _⟩
  have b := card_le_card inc
  rw [card_image_of_injective _ (show Function.Injective (fun y => a*y) from
    fun _ _ h => mul_left_cancel h)] at b
  have q := card_union_add_card_inter U V
  have u : U.card = S.card := eq _
  have v : V.card = S.card := eq _
  have := card_le_card both
  change S.card < 2*W.card
  omega

theorem small_square (s : Alphabet S) (size : 2*(S^2).card < 3*S.card) :
    ∀ x ∈ gen S, x ∈ S^2 := by
  apply Squared.stable_ball s
  intro x hx
  rw [pow_succ] at hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
  let U := S ∩ S.image (fun a => y⁻¹*a)
  let V := S ∩ S.image (fun a => z*a)
  have a : S.card < 2*U.card := small_shift s size _ (inv_power s.inv hy)
  have b : S.card < 2*V.card := small_shift s size _ (in_power s.unit hz (by decide))
  have c : (U ∪ V).card ≤ S.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  have d := card_union_add_card_inter U V
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (by omega : 0 < (U ∩ V).card)
  obtain ⟨u,v⟩ := mem_inter.mp hg
  obtain ⟨r,hr,eq⟩ := mem_image.mp (mem_inter.mp u).2
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_inter.mp v).2
  rw [sq]
  exact mem_mul.mpr ⟨r,hr,_,s.inv _ ht,by rw [show r = y*(z*t) from
    (inv_mul_eq_iff_eq_mul.mp eq),← mul_assoc,mul_inv_cancel_right]⟩

theorem small_cover (s : Alphabet S) (hr : 2 ≤ R) (small : rel S R < 1/4) :
    ∀ x ∈ gen S, x ∈ S^2 := by
  have p : 2 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; exact hr)
  have bound : (1:ℝ)/4 ≤ log (3/2:ℝ) := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)]
  have low := (log_lt_log_iff (div_pos (pos_ball s _) (pos_size s))
    (by norm_num : (0:ℝ) < 3/2)).mp (small.trans_le bound)
  have a := (div_lt_iff₀ (pos_size s)).mp low
  have t : (2:ℝ)*((S^2).card:ℝ) < 3*S.card := by
    linarith only [a,(Nat.cast_le (α := ℝ)).mpr
      (card_le_card (pow_subset_pow_right s.unit p))]
  exact small_square s (by exact_mod_cast t)

end BGT.Gap.Power.Ratio
