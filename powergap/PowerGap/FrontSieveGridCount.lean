/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveNetCost

/-! Terminate the ascent by quantizing the matrix entries at polynomial scale. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace RealBlocks
open Phases Sample Matrix
open scoped Matrix

variable {G I B : Type} [Group G] [Fintype I] [DecidableEq I]
  {u v : I → ℝ} {s : Finset I} {x y z : G} {a b : ℝ}

namespace Motion
variable (F : Motion G I)

variable {j m : ℕ} {c η : ℝ} {S A : Finset G}

theorem entry_size (x : G) (i k : I) : (F.act x i k)^2 ≤ 4*((0:ℝ)+1) := by
  have h := (F.coords x).rows i i
  simp at h
  have t : F.act x i k * F.act x i k ≤ ∑ b, F.act x i b * F.act x i b :=
    single_le_sum (f := fun b => F.act x i b * F.act x i b)
      (fun b _ => mul_self_nonneg _) (mem_univ _)
  rw [sq]
  exact t.trans (h.le.trans (by norm_num))

def register (j : ℕ) (x : G) : I → I → Fin (radix 0 j) :=
  fun i k => digit 0 j (F.act x i k)

theorem register_cost (pos : 0 < j) (budget : (Fintype.card I:ℝ) ≤ (j:ℝ)^2 * (27*c))
    (same : F.register j x = F.register j y) :
    F.square x y ≤ (27*c)*Fintype.card I := by
  have h (i k : I) : (j:ℝ)^2 * (F.act x i k - F.act y i k)^2 ≤ 1 :=
    compare_digit (k := 0) (by simpa using F.entry_size x i k)
      (by simpa using F.entry_size y i k) (congrFun (congrFun same i) k)
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 by positivity)
  have u : (j:ℝ)^2 * F.square x y ≤ ∑ _ : I, ∑ _ : I, (1:ℝ) := by
    unfold square pair
    simp only [Finset.mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun k _ => by
      change (j:ℝ)^2 * ((F.act x i k - F.act y i k)*(F.act x i k - F.act y i k)) ≤ 1
      rw [← sq]; exact h i k
  rw [← mul_assoc]
  refine u.trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
    mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α := ℝ) (Fintype.card I))

/-- The terminal bound uses the local constraint at its original scale, even
when the separation η is much smaller than any inverse power of the dimension. -/
theorem grid_count (pos : 0 < j) (budget : (Fintype.card I:ℝ) ≤ (j:ℝ)^2 * (27*c))
    (cap : ∀ U ⊆ S, Apart F.ambient η U →
      (∀ x ∈ U, ∀ y ∈ U, F.square x y ≤ (27*c)*Fintype.card I) → U.card ≤ m)
    (sub : A ⊆ S) (sep : Apart F.ambient η A) :
    A.card ≤ m * (8*j+1)^(Fintype.card I^2) := by
  classical
  have e : (univ : Finset (I → I → Fin (radix 0 j))).card =
      (8*j+1)^(Fintype.card I^2) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← pow_mul,sq]
    rfl
  rw [← e]
  apply card_le_mul_card_image_of_maps_to (f := F.register j) (fun _ _ => mem_univ _)
  intro z _
  exact cap _ ((filter_subset _ _).trans sub) (sep.sub (filter_subset _ _))
    (fun _ hx _ hy => F.register_cost pos budget
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))

end Motion
end RealBlocks
end Growth.Sieve
