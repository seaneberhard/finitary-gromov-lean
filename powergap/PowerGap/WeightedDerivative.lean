/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AlternatingWord

/-! Integration by parts for alternating words with a controlled weight in the moment law. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

variable {ε η : ℝ}

theorem Tangent.alt (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (k : ℕ) :
    MatrixWord (h.cayley (stride t)) t (5*k+4) (fun U => altWord X (Sketch.spun Z U) k)
      (fun U => insertions X (Sketch.spun Z U) H k) := by
  induction k with
  | zero =>
    simp only [mul_zero,zero_add,alt_zero,insert_zero]
    exact h.spun big dim z
  | succ k ih =>
    have a := (h.spun big dim z).mul (.fixed_mul x ih) big dim
    rw [show 5*(k+1)+4 = 4+(5*k+4)+1 by omega]
    simp only [alt_succ,insert_succ,mul_assoc] at a ⊢
    exact a

def Weight (V : Rot E) (t m : ℕ) (D : ℝ) (f : Rot E → ℝ) :=
  ∃ v, RealWord V t m f v ∧ ∀ U, |v U| ≤ D

omit [FiniteDimensional ℝ E] in
theorem Weight.weaken (p : Weight V t m C u) (l : m ≤ n) (c : C ≤ D) : Weight V t n D u := by
  obtain ⟨v,h,b⟩ := p
  exact ⟨v,h.weaken l,fun U => (b _).trans c⟩

omit [FiniteDimensional ℝ E] in
theorem weight_const {a : ℝ} (ha : |a| ≤ 1) :
    Weight (V : Rot E) t 0 0 (fun _ => a) := by
  have h := ha.trans (wordBudget_one t 0)
  exact ⟨fun _ => 0,⟨PolyTest.const _ h,Jet.const (by rwa [Real.norm_eq_abs])⟩,
    fun _ => by simp⟩

variable [Nontrivial E]

theorem Tangent.trace (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (k : ℕ) :
    RealWord (h.cayley (stride t)) t (5*k+4)
      (fun U => tau (B*altWord X (Sketch.spun Z U) k))
      (fun U => tau (B*insertions X (Sketch.spun Z U) H k)) :=
  (MatrixWord.fixed_mul b (h.alt big dim x z k)).tr

theorem Tangent.weight (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (l : Thin H ε) (k : ℕ) :
    Weight (h.cayley (stride t)) t (5*k+4) ((k+1:ℝ)*(2*ε))
      (fun U => tau (B*altWord X (Sketch.spun Z U) k)) :=
  ⟨_,h.trace big dim x z b k,fun U => l.insert x (spun_small z U) b k⟩

theorem Tangent.weighted (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (a : MomentLaw law t Q J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (l : Thin B ε) (k : ℕ)
    (w : Weight (h.cayley (stride t)) t m D u) (ord : m + (5*k+4) + 1 ≤ momentOrder t (finrank ℝ E)) :
    |law.mean (fun U => u U * tau (B*insertions X (Sketch.spun Z U) H k))| ≤
      (tower t 1164770)⁻¹ + D*ε := by
  obtain ⟨v,p,c⟩ := w
  have r := (p.mul (h.trace big dim x z b k) big).mean big a
    (h.admissible _) ord
  rw [Law.mean_add] at r
  have y : |law.mean (fun U => v U * tau (B*altWord X (Sketch.spun Z U) k))| ≤ D*ε := by
    rw [← expect_eq]
    apply expect_bound
    intro U
    rw [abs_mul]
    rw [tau_comm]
    exact mul_le_mul (c U) (l _ (alt_small x (spun_small z U) k))
      (abs_nonneg _) ((abs_nonneg _).trans (c U))
  have aux {a b r s : ℝ} (e : |a+b| ≤ r) (f : |a| ≤ s) : |b| ≤ r+s := by
    simpa only [add_sub_cancel_left] using (abs_sub (a+b) a).trans (add_le_add e f)
  exact aux r y

end Sketch
end BGT.Gap.Power.Rotations
