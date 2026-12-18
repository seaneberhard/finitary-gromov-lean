/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IndependentBatch
public import PowerGap.MeanVariance

/-! Uniform labels, their variance and the lower variance forced by separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Pool

variable {s : Finset A}

def uniform (h : s.Nonempty) : Pool A where
  supp := s
  weight _ := (s.card : ℝ)⁻¹
  pos _ _ := by positivity
  total := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast h.card_pos.ne')

theorem scalar (h : s.Nonempty) (f : A → ℝ) :
    (uniform h).avg f = 𝔼 i ∈ s, f i := by
  rw [expect_eq_sum_div_card,div_eq_inv_mul,mul_sum]
  rfl

theorem size (p : Pool A) (f : A → V) :
    ‖p.avg f‖^2 ≤ p.avg (fun i => ‖f i‖^2) := by
  rw [← sub_nonneg,← p.variance]
  exact (p.const (0:ℝ)).ge.trans (p.mono fun _ _ => sq_nonneg _)

theorem sub_size (p : Pool A) (f : A → V) {r : ℝ}
    (le : ∀ a ∈ p.supp, ‖f a‖^2 ≤ r) {a : A} (ha : a ∈ p.supp) :
    ‖f a - p.avg f‖^2 ≤ 4*r := by
  have b := (p.size f).trans (p.bound le)
  have h := norm_sub_sq_real (f a) (p.avg f)
  have g := norm_add_sq_real (f a) (p.avg f)
  linarith only [b,h,g,le _ ha,sq_nonneg ‖f a + p.avg f‖]

theorem spread {f : A → V} (h : s.Nonempty) (many : 3 ≤ s.card) {r : ℝ} (pos : 0 < r)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ‖f i-f j‖^2) :
    r/8 ≤ (uniform h).avg (fun i => ‖f i-(uniform h).avg f‖^2) := by
  classical
  by_contra! low
  rw [scalar] at low
  have hh : r/8 = (r/4)/2 := by ring
  rw [hh] at low
  obtain ⟨b,sub,k,z⟩ := half_small (fun _ _ => sq_nonneg _) (by positivity) low.le
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < b.card by omega)
  let v := (uniform h).avg f
  have d : ‖f i-f j‖^2 ≤ 2*‖f i-v‖^2 + 2*‖f j-v‖^2 := by
    rw [← sub_sub_sub_cancel_right (f i) (f j) v,norm_sub_sq_real]
    linarith only [norm_add_sq_real (f i-v) (f j-v),sq_nonneg ‖(f i-v)+(f j-v)‖]
  exact (sep i (sub hi) j (sub hj) ne).not_ge
    (d.trans (by linarith only [z _ hi,z _ hj]))

end Pool

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
