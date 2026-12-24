/- Telescoping at the observed mesh size, 22 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Data.Nat.Basic

/-! If every interval is too expensive at the price allowed by its
initial packing, the lower bound grows by a full power of the base
in every interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch

set_option exponentiation.threshold 25000000

variable {t d B k w z : ℕ}

theorem mesh_price_index (big : 6000001 ≤ t) (wp : 1 ≤ w)
    (room : B + 3 ≤ k+w)
    (sizes : ℕ → ℕ → Prop)
    (bounded : ∀ j ≤ z+t^w, ∀ c, sizes j c → c ≤ 2^(d*t^5000000)) :
    ∃ s ≤ 5000000, ∃ r, z ≤ r ∧ r+t^(w-1) ≤ z+t^w ∧
      (s = 0 ∨ ∃ c, sizes r c ∧ 2^(d*t^(B+s)) < c) ∧
      ∀ c, sizes (r+t^(w-1)) c → c ≤ 2^(d*t^(k+s-1)*t^(w-1)) := by
  let pos (s : ℕ) := z+s*t^(w-1)
  have span (s : ℕ) (hs : s ≤ 5000000) : pos s ≤ z+t^w := by
    refine Nat.add_le_add_left ?_ _
    calc
      s*t^(w-1) ≤ t*t^(w-1) := Nat.mul_le_mul_right _ (by omega)
      _ = t^w := by rw [Nat.mul_comm, ← Nat.pow_succ, show (w-1).succ = w by omega]
  by_contra no
  have large (s : ℕ) (hs : s ≤ 5000000) :
      s = 0 ∨ ∃ c, sizes (pos s) c ∧ 2^(d*t^(B+s)) < c := by
    induction s with
    | zero => exact Or.inl rfl
    | succ s ih =>
      have step : pos (s+1) = pos s + t^(w-1) := by
        unfold pos
        rw [Nat.succ_mul, Nat.add_assoc]
      have up := span _ hs
      rw [step] at up
      have err : ¬ ∀ c, sizes (pos s+t^(w-1)) c → c ≤ 2^(d*t^(k+s-1)*t^(w-1)) :=
        fun u => no ⟨s,by omega,pos s,Nat.le_add_right _ _,up,ih (by omega),u⟩
      obtain ⟨c,hc⟩ := not_forall.mp err
      have v := Classical.not_imp.mp hc
      refine Or.inr ⟨c,step.symm ▸ v.1, lt_of_le_of_lt ?_ (lt_of_not_ge v.2)⟩
      rw [Nat.mul_assoc d,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨c,hc,h⟩ := (large 5000000 le_rfl).resolve_left (by decide)
  exact h.not_ge (Nat.le_trans (bounded _ (span _ le_rfl) c hc)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))))

end BGT.Gap.Power.Rotations.Sketch
