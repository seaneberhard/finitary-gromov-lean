/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioTests
public import PowerGap.RatioOverlap

/-! A rectangle of translates costs the square of the number of letters. The losses from averaging divide by exactly that square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

omit [Group G] [DecidableEq G] in
theorem avg_abs (P : Law G) (q : G → ℝ) :
    |P.avg q| ≤ P.avg (fun x => |q x|) := by
  rw [abs_le,neg_le]
  refine ⟨?_,P.mono fun y _ => le_abs_self _⟩
  have v := P.mono (f := fun x => (-1:ℝ)*q x) (g := fun x => |q x|)
    (fun x _ => by rw [neg_one_mul]; exact neg_le_abs _)
  rwa [P.mul,neg_one_mul] at v

omit [DecidableEq ι] in
theorem penalty_dot (_p : 0 ≤ t) (bound : len v ≤ C) (x : ι → ℝ) :
    |x ⬝ᵥ v| ≤ (t + (exp t)⁻¹ * Penalty v x)*C := by
  let z := |direction v ⬝ᵥ x|
  have b : z ≤ t+(exp t)⁻¹*Penalty v x := by
    change z ≤ t + (exp t)⁻¹ * exp z
    rw [← Real.exp_neg,← Real.exp_add]
    linarith only [Real.add_one_le_exp (-t+z)]
  refine le_trans ?_ (mul_le_mul b bound (len_nn _) ((abs_nonneg _).trans b))
  rcases (len_nn v).eq_or_lt with h|h
  · simpa only [← h,mul_zero] using dot_le x v
  unfold z
  rw [dotProduct_comm (direction v),dot_dir,abs_div,abs_of_pos h,div_mul_cancel₀ _ h.ne']

namespace Overlap
variable (h : Overlap S r P)
include h

theorem rectangle (f : G × G → ℝ) (p : ∀ a, 0 ≤ f a)
    (left : ∀ s ∈ P.dom, x*s ∈ T) (right : ∀ s ∈ P.dom, y*s ∈ T) :
    (P.dom.card:ℝ)^2 * P.avg (fun s => P.avg (fun u => f (x*s,y*u))) ≤
      ∑ i ∈ T ×ˢ T, f i := by
  let e := fun i : G × G => (x*i.1,y*i.2)
  have inj : Function.Injective e := by
    intro a b eq
    exact Prod.ext (mul_left_cancel (congrArg Prod.fst eq)) (mul_left_cancel (congrArg Prod.snd eq))
  have sub : (P.dom ×ˢ P.dom).image e ⊆ T ×ˢ T := by
    intro i hi
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨left _ (mem_product.mp ab).1,right _ (mem_product.mp ab).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => p i))
  rw [sum_image inj.injOn,sum_product,sq,mul_assoc,h.avg,mul_sum]
  simp only [h.avg,e]
  exact le_rfl

omit [DecidableEq ι] in
theorem read_pair (f : G × G → ι → ℝ) (p : 0 ≤ t)
    (left : ∀ s ∈ P.dom, x*s ∈ T) (right : ∀ s ∈ P.dom, y*s ∈ T)
    (v : ι → ℝ)
    (small : ∀ s ∈ P.dom, ∀ u ∈ P.dom, len (f (x*s,y*u)) ≤ C)
    (cap : ∑ i ∈ T ×ˢ T, Penalty (f i) v ≤ (P.dom.card:ℝ)^2 * exp t) :
    |v ⬝ᵥ P.meanVec (fun s => P.meanVec (fun u => f (x*s,y*u)))| ≤ (t+1)*C := by
  let F := fun i => Penalty (f i) v
  have raw := h.rectangle F (fun i => penalty_nonneg _ _) left right
  have pp : 0 < (P.dom.card:ℝ) := by exact_mod_cast h.card_pos
  have b : P.avg (fun s => P.avg (fun u => F (x*s,y*u))) ≤ exp t :=
    le_of_mul_le_mul_left (raw.trans cap) (by positivity : 0 < (P.dom.card:ℝ)^2)
  have cp : 0 ≤ C := (len_nn _).trans (small _ h.alpha.unit _ h.alpha.unit)
  simp_rw [P.dot_mean]
  apply (avg_abs P _).trans
  have a (s) (hs : s ∈ P.dom) :
      |P.avg (fun u => v ⬝ᵥ f (x*s,y*u))| ≤
      P.avg (fun u => C*(t+(exp t)⁻¹*F (x*s,y*u))) := by
    refine (avg_abs P _).trans (P.mono ?_)
    intro u hu
    rw [mul_comm C]
    exact penalty_dot p (small _ hs _ hu) _
  refine (P.mono a).trans ?_
  simp only [P.mul,P.add,P.const]
  have q := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (exp t)⁻¹)
  rw [inv_mul_cancel₀ (exp_pos t).ne'] at q
  rw [mul_comm (t+1)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right q _) cp

end Overlap

end BGT.Gap.Power.Ratio
