/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadReal

@[expose] public noncomputable section
namespace Growth.FourierPad

open Finset
open scoped ComplexConjugate

variable {s N i j r : ℕ} {ζ : ℂ} {D : Finset ℕ} {δ : ℝ} {f : Fin N → ℂ}

/-! Floor the masses and put the deficit at the identity. -/

theorem integerMass (sp : 0 < s) (w : ℕ → ℝ) (p : ∀ x, 0 ≤ w x)
    (h : ∑ x ∈ range s, w x = N) :
    ∃ m : ℕ → ℕ, (∑ x ∈ range s, m x) = N ∧
      (∑ x ∈ range s, |(m x:ℝ)-w x|) ≤ 2*s := by
  let b (x : ℕ) := ⌊w x⌋₊
  let C := ∑ x ∈ range s, b x
  have a : (C:ℝ) = ∑ x ∈ range s, (b x:ℝ) := by simp only [C,Nat.cast_sum]
  have b₀ (x : ℕ) : (b x:ℝ) ≤ w x := Nat.floor_le (p x)
  have hc : C ≤ N := by
    have ht := (sum_le_sum (s:=range s) (fun i _ => b₀ i)).trans_eq h
    rw [← a] at ht
    exact_mod_cast ht
  have d : (N:ℝ)-C ≤ s := by
    rw [← h,a,← sum_sub_distrib]
    have hx (x : ℕ) : w x - (b x:ℝ) ≤ 1 := by
      linarith [(show w x < (b x:ℝ)+1 from Nat.lt_floor_add_one _)]
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=range s) (fun i _ => hx i)
  let r (x : ℕ) := if x=0 then N-C else 0
  have r₀ : ∑ x ∈ range s, r x = N-C := by simp [r,sp]
  refine ⟨fun x => b x + r x, ?_, ?_⟩
  · rw [sum_add_distrib,r₀]
    exact Nat.add_sub_of_le hc
  calc
    _ ≤ ∑ x ∈ range s, (w x - (b x:ℝ) + (r x:ℝ)) := by
      apply sum_le_sum
      intro i _
      rw [Nat.cast_add,abs_le]
      constructor <;> linarith [b₀ i,Nat.cast_nonneg (α:=ℝ) (r i)]
    _ ≤ 2*s := by
      rw [sum_add_distrib,sum_sub_distrib,h,← a,← Nat.cast_sum,r₀,Nat.cast_sub hc]
      linarith

theorem realize (m : ℕ → ℕ) (e : ∑ x ∈ range s, m x = N) (ζ : ℂ) :
    ∃ g : Fin N → ℂ, (∀ i, ∃ x : ℕ, x < s ∧ g i = ζ^x) ∧
      ∀ j, moment g j = ∑ x ∈ range s, (m x:ℂ) * (ζ^x)^j := by
  let A := Σ x : Fin s, Fin (m x.val)
  have c : Fintype.card (Fin N) = Fintype.card A := by
    simp only [A,Fintype.card_fin,Fintype.card_sigma]
    rw [Fin.sum_univ_eq_sum_range m,e]
  let a := Fintype.equivOfCardEq c
  refine ⟨fun i => ζ^(a i).1.val, fun i => ⟨_,(a i).1.isLt,rfl⟩, ?_⟩
  intro j
  unfold moment
  rw [a.sum_comp (fun x => (ζ^x.1.val)^j)]
  simp only [A,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  exact Fin.sum_univ_eq_sum_range (fun x => (m x:ℂ)*(ζ^x)^j) s

end Growth.FourierPad
end
