/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.VolumeCost
public import PowerGap.RatioMinimal

/-! Extracting one large cell of a normed-space net, and forming a symmetric marking of pairwise differences. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open Rotations Module
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n d : ℕ} {t R : ℝ}

theorem cell (s : Finset I) (ne : s.Nonempty) (u : I → E) (p : 0 < t)
    (fits : 4*R+t ≤ 2^n*t) (dim : finrank ℝ E ≤ d) (bd : ∀ i ∈ s, ‖u i‖ ≤ R) :
    ∃ c ⊆ s, c.Nonempty ∧ s.card ≤ 2^(n*d)*c.card ∧
      ∀ i ∈ c, ∀ j ∈ c, ‖u i-u j‖ ≤ t := by
  classical
  obtain ⟨b,sub,sep,cover⟩ := net_exists s u (by positivity : 0 ≤ t/2)
  have sz : b.card ≤ 2^(n*d) := by
    refine (ball_count b u (by positivity : 0 < t/4) (by linarith only [fits] : R+t/4 ≤ 2^n*(t/4))
      (fun i hi => bd i (sub hi)) ?_).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left n dim))
    intro i hi j hj neq
    linarith only [sep i hi j hj neq]
  let f (j : I) := s.filter (fun i => ‖u i-u j‖ ≤ t/2)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨j,hj,_⟩ := cover _ hx
  obtain ⟨y,hy,mx⟩ := b.exists_max_image (fun i => (f i).card) ⟨j,hj⟩
  refine ⟨f y,filter_subset _ _,⟨y,mem_filter.mpr ⟨sub hy,?_⟩⟩,?_,?_⟩
  · rw [sub_self,norm_zero]
    positivity
  · have inc : s ⊆ b.biUnion f := by
      intro i hi
      obtain ⟨j,hj,a⟩ := cover i hi
      exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,a⟩⟩
    refine (card_le_card inc).trans (card_biUnion_le.trans ((sum_le_sum mx).trans ?_))
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ sz
  intro i hi j hj
  have a := (mem_filter.mp hi).2
  have b' := (mem_filter.mp hj).2
  refine (norm_sub_le_norm_sub_add_norm_sub (u i) (u y) (u j)).trans ?_
  rw [norm_sub_rev (u y)]
  linarith only [a,b']

open BGT.Walks
variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}

theorem differences (s : Alphabet S) (sub : T ⊆ S) (ne : T.Nonempty) :
    Alphabet (T⁻¹*T) ∧ T⁻¹*T ⊆ S^2 ∧ T.card ≤ (T⁻¹*T).card := by
  obtain ⟨x,hx⟩ := ne
  have inc (x : G) (hx : x ∈ T) (y : G) (hy : y ∈ T) : x⁻¹*y ∈ T⁻¹*T :=
    mem_mul.mpr ⟨x⁻¹,Finset.mem_inv.mpr (by simpa),y,hy,rfl⟩
  refine ⟨⟨by simpa using inc x hx x hx,?_⟩,?_,?_⟩
  · intro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hg
    obtain ⟨u,hu,rfl⟩ := Finset.mem_inv.mp ha
    rw [mul_inv_rev,inv_inv]
    exact inc b hb _ hu
  · intro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hg
    obtain ⟨u,hu,rfl⟩ := Finset.mem_inv.mp ha
    rw [sq]
    exact mem_mul.mpr ⟨_,s.inv _ (sub hu),b,sub hb,rfl⟩
  have j : T.image (fun y => x⁻¹*y) ⊆ T⁻¹*T := by
    intro g hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    exact inc x hx y hy
  exact (card_image_of_injective T (fun _ _ e => mul_left_cancel e) (f := fun y => x⁻¹*y)).symm.le.trans
    (card_le_card j)

end BGT.Gap.Power.Ratio
