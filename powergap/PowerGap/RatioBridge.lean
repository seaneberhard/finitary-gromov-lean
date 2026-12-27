/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioSplit

/-! The transfer preserves the exact rational endpoint. A local splitting lemma suffices for the whole induction, including a restart at a strictly larger radius and a quotient at a smaller one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

open Fractional

variable {A B H T N : ℕ} {C : ℝ}

def Works (α c b : ℝ) : Prop :=
  ∀ {K : Type} [Group K] [DecidableEq K] {X : Finset K} {r : ℕ} {v : ℝ},
    Admissible X r v α c b → Good X r

theorem range (bp : 0 < B) (le : B ≤ A) (lim : A ≤ 3*B) :
    1 ≤ (A:ℝ)/B ∧ (A:ℝ)/B ≤ 3 := by
  have p : 0 < (B:ℝ) := by exact_mod_cast bp
  constructor
  · rw [le_div_iff₀ p,one_mul]
    exact_mod_cast le
  rw [div_le_iff₀ p]
  exact_mod_cast lim

theorem bridge (bp : 0 < B) (le : B ≤ A) (lim : A ≤ 3*B) (len : H ≤ B)
    (start : 2*A+1 ≤ T) (early : T^A ≤ N) (big : 20000000000000 ≤ N)
    (packing : ∀ t, T ≤ t → RotationPacking (2^(t^H)) (t^A) (2^(t^(A+B))))
    (p : 1 ≤ C) (power : 51/25 ≤ 1+(A:ℝ)/B) (alt : Split C) :
    Works (1+(A:ℝ)/B) (price (4*N^2) (1+(A:ℝ)/B) C) (lowerScale (4*N^2) C (1+(A:ℝ)/B)) := by
  intro K g d X r u hx
  by_contra bad
  have failure : Failure (1+(A:ℝ)/B) (price (4*N^2) (1+(A:ℝ)/B) C) (lowerScale (4*N^2) C (1+(A:ℝ)/B))
      (X^r).card := ⟨K,g,d,X,r,u,hx,rfl,bad⟩
  obtain ⟨F,f,e,S,D,v,h,top⟩ := choose_first failure
  obtain ⟨_,vl⟩ := range bp le lim
  have hi : 100 ≤ 4*N^2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) N; omega
  obtain ⟨i,fit,model⟩ := h.realized hi (le_trans (by decide) big) p vl power top alt
  have wp := Fractional.positive (by linarith : 0 ≤ (A:ℝ)/B) i
  apply h.bad
  refine stop (k := weight ((A:ℝ)/B) i) h.letters fit model ?_ ?_
  · exact Fractional.tight bp le len start early (by omega) packing wp
      (Fractional.power bp A i)
  exact Fractional.levels_wide bp le lim len start early big packing i

theorem exists_working (bp : 0 < B) (le : B ≤ A) (lim : A ≤ 3*B) (len : H ≤ B)
    (start : 2*A+1 ≤ T)
    (packing : ∀ t, T ≤ t → RotationPacking (2^(t^H)) (t^A) (2^(t^(A+B))))
    (p : 1 ≤ C) (power : 51/25 ≤ 1+(A:ℝ)/B) (alt : Split C) :
    ∃ c > 0, ∃ b, Works (1+(A:ℝ)/B) c b := by
  let N := 20000000000000+T^A
  have big : 20000000000000 ≤ N := Nat.le_add_right _ _
  have hi : 100 ≤ 4*N^2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) N; omega
  exact ⟨_,price_pos hi p,_,bridge bp le lim len start (Nat.le_add_left _ _) big packing p power alt⟩

end BGT.Gap.Power.Ratio
