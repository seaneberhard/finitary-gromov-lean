/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioMinimal
public import GrowthGap.ShortTower

/-! Normal generation with a retained set of short words. The size bound is relative to this set at every use, even for commutators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

open scoped commutatorElement
variable {T P U V : Finset G} {a j z : ℕ} {H : Subgroup G}

theorem thick_normal (s : Alphabet S) (sub : T ⊆ S^a) (wide : P ⊆ T)
    (bound : (S^((2*k+a)*k+a)).card < 2^k*P.card) :
    gen S ≤ Subgroup.normalizer (gen (spin S T k)) := by
  obtain ⟨i,hi,n⟩ := normalizes_stage s sub
    (bound.trans_le (Nat.mul_le_mul_left _ (card_le_card wide)))
  have eq : gen (spin S T k) = gen (spin S T i) :=
    le_antisymm (spin_le_of_norm n (gen_mono (spin_base s)) _) (gen_mono (spin_mono s hi.le))
  rwa [eq]

theorem spin_join (S X Y : Finset G) (k : ℕ) :
    spin S (X ∪ Y) k = spin S X k ∪ spin S Y k := by
  ext x
  simp only [mem_union,mem_spin]
  constructor
  · rintro ⟨a,u,t,h|h,rfl⟩
    · exact Or.inl ⟨a,u,t,h,rfl⟩
    exact Or.inr ⟨a,u,t,h,rfl⟩
  rintro (⟨a,u,t,h,rfl⟩|⟨a,u,t,h,rfl⟩)
  · exact ⟨a,u,t,Or.inl h,rfl⟩
  exact ⟨a,u,t,Or.inr h,rfl⟩

theorem join_alpha (u : Alphabet U) (v : Alphabet V) : Alphabet (U ∪ V) := by
  refine ⟨mem_union_left _ u.unit,?_⟩
  intro x hx
  exact (mem_union.mp hx).elim (fun a => mem_union_left _ (u.inv x a))
    (fun a => mem_union_right _ (v.inv x a))

theorem bracket_in (s : Alphabet S) (v : Alphabet V) (le : gen V ≤ gen S)
    (norm : gen S ≤ Subgroup.normalizer H) (inside : gen (spin S (cross V V) k) ≤ H) :
    ⁅gen V,gen V⁆ ≤ H := by
  have base (x) (hx : x ∈ V) (y) (hy : y ∈ V) : ⁅x,y⁆ ∈ H := by
    apply inside
    apply letter
    apply spin_base s
    exact mem_cross.mpr ⟨_,v.inv _ hx,_,v.inv _ hy,Or.inl (by
      unfold twist; rw [commutatorElement_def]; group)⟩
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  refine lift_comm v (H := H) (fun _ hu _ hv => conjugate_mem (norm (le (letter hu))) hv) ?_ hx
  intro t ht
  rw [← commutatorElement_inv]
  exact H.inv_mem (lift_comm v (fun _ hu _ hv => conjugate_mem (norm (le (letter hu))) hv)
    (fun z hz => by rw [← commutatorElement_inv]; exact H.inv_mem (base t ht z hz)) hy)

theorem bracket_back (norm : gen S ≤ Subgroup.normalizer H) (le : gen V ≤ H) :
    gen (spin S (cross V V) k) ≤ H := by
  refine spin_le_of_norm norm (gen_le.mpr ?_) k
  have p {x y : G} (hx : x ∈ V) (hy : y ∈ V) : twist x y 1 ∈ H := by
    have u := le (letter hx)
    have v := le (letter hy)
    simp only [twist,inv_one,one_mul,mul_one]
    exact H.mul_mem (H.inv_mem (H.mul_mem v u)) (H.mul_mem u v)
  intro x hx
  obtain ⟨u,hu,v,hv,e⟩ := mem_cross.mp hx
  rcases e with rfl|rfl
  · exact p hu hv
  exact p hv hu

end BGT.Gap.Power.Ratio
