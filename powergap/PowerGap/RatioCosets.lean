/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioUniform

/-! Relative diameter counting with a subgroup U. The product H U need not be a subgroup. A new left translate is disjoint whenever its multiplier normalizes H and is outside H U. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

def Meets (H U : Subgroup G) (x : G) : Prop := ∃ y ∈ H, y⁻¹*x ∈ U

namespace Meets

omit [DecidableEq G] in
theorem lift (hx : Meets H U x) (le : H ≤ K) : Meets K U x := by
  obtain ⟨a,ha,u⟩ := hx
  exact ⟨a,le ha,u⟩

omit [DecidableEq G] in
theorem shift (hx : Meets H U x) (ty : t ∈ H) : Meets H U (t*x) := by
  obtain ⟨a,ha,u⟩ := hx
  exact ⟨t*a,H.mul_mem ty ha,by simpa using u⟩

omit [DecidableEq G] in
theorem overlap (hx : Meets H U x) (n : t ∈ Subgroup.normalizer H)
    (ht : Meets H U (t*x)) : Meets H U t := by
  obtain ⟨a,ha,u⟩ := hx
  obtain ⟨b,hb,v⟩ := ht
  refine ⟨(t*a*t⁻¹)⁻¹*b,H.mul_mem (H.inv_mem (conjugate_mem n ha)) hb,?_⟩
  have eq : ((t*a*t⁻¹)⁻¹*b)⁻¹*t = (b⁻¹*(t*x))*(a⁻¹*x)⁻¹ := by group
  rw [eq]
  exact U.mul_mem v (U.inv_mem u)

theorem double (n : t ∈ Subgroup.normalizer H) (outside : ¬ Meets H U t)
    (inside : ∀ x ∈ X, Meets H U x) :
    (X ∪ X.image (fun x => t*x)).card = 2*X.card := by
  have dis : Disjoint X (X.image (fun x => t*x)) := by
    rw [disjoint_left]
    intro g hg h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact outside ((inside x hx).overlap n (inside _ hg))
  rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ h => mul_left_cancel h),two_mul]

end Meets

omit [DecidableEq G] in
theorem missing_letter (c : ShortCover X H K) (le : H ≤ K) (norm : K ≤ Subgroup.normalizer H)
    (miss : ¬∀ x ∈ K, Meets H U x) : ∃ t ∈ X, t ∈ K ∧ ¬ Meets H U t := by
  push Not at miss
  obtain ⟨x,hx,out⟩ := miss
  obtain ⟨t,ht,u⟩ := c x hx
  have tk : t ∈ K := by simpa using K.mul_mem hx (K.inv_mem (le u))
  refine ⟨t,ht,tk,fun meet => out ?_⟩
  simpa only [mul_assoc,inv_mul_cancel,mul_one,mul_inv_cancel_left] using
    meet.shift (conjugate_mem (norm tk) u)

end BGT.Gap.Power.Ratio
