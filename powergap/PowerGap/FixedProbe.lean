/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ApproximateProbe

/-! A Hilbert–Schmidt unit test which nearly commutes with a rigid subfamily cannot have large Gaussian correlation with the retained field. Only the symmetric part requires rigidity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

open Submodule
variable {A : Type} [Finite A] {u s₀ : Finset A} {B : A → Rot F} {Q T : Submodule ℝ F}

variable {θ ε : ℝ}

variable [Nontrivial F]

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F}

theorem late_gap (big : 6000001 ≤ t) (k : ℕ) {d : ℕ} (dim : d ≤ t^300000) :
    (d:ℝ)^2 * (((tower t 5)⁻¹)⁻¹ * slack big k 150) ≤ (weak big).τ k := by
  rw [inv_inv,← mul_assoc]
  refine (slack_grows big k (by decide : 150 < 151) ?_).trans (slack_bound big k (by decide))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (weak_dim big dim 5 (by decide)) 2) (tower_pos t 5).le).trans ?_
  rw [← pow_succ]
  exact tower_raise big (by decide) (by omega)

variable {J : Type} {v : Finset J} {A₀ : J → Rot F}

omit [DecidableEq (Rot F)] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
theorem WeakFamily.probe_cut (a : WeakFamily big k u B)
    (rig : Rigid v (fun i => op (A₀ i)) (t^280668) ((weak big).τ k))
    (symm : X.toLinearMap.IsSymmetric) (fix : Fixed v A₀ X (slack big k 150)) :
    ∃ s : ℝ, RankError (X-s • 1) (2*t^280668) (invPower t 300000) := by
  have d := probe_room big a.rank
  have p : 0 < t^280668 := pow_pos (by omega) _
  obtain ⟨s,P,_,b,_,e⟩ := rig.median p (by omega) symm fix
    (inv_pos.mpr (tower_pos _ _)) (late_gap big k a.dim)
  refine ⟨s,rankError_proj b.le (e.trans ((median_width big a.dim).trans ?_))⟩
  exact (inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
    (polynomial_le_tower big (by decide) _ (by decide))

theorem Selected.probe_fixed (h : Selected big k u B ν x M T)
    (rig : Rigid v (fun i => op (A₀ i)) (t^280668) ((weak big).τ k))
    (fix : Fixed v A₀ D (slack big k 150)) (b : ‖vec D‖ ≤ 1) :
    probeSq (kept ν t x M T) D ≤ invPower t 12920 := by
  obtain ⟨X,Y,rfl,s,f,m,a,n⟩ := probe_parts fix b
  obtain ⟨_,e⟩ := h.family.probe_cut rig s f
  refine (probe_add h.smooth.cont h.smooth.bound X Y).trans ?_
  linarith only [h.symm m e,h.skew n a,invPower_gain big (by decide : 12920 < 12921)
    (by norm_num : (4:ℝ) ≤ 6000001)]

theorem Selected.probe_cell (h : Selected big k u B ν x M T)
    (sub : s₀ ⊆ u)
    (keep : price u B ((weak big).ρ k) ≤ 2^(t^567857) * price s₀ B ((weak big).ρ k))
    {j : A} (base : j ∈ s₀)
    (fix : Fixed s₀ (fun i => (B j)⁻¹*B i) D (slack big k 150)) (b : ‖vec D‖ ≤ 1) :
    probeSq (kept ν t x M T) D ≤ invPower t 12920 :=
by
  refine h.probe_fixed (A₀ := fun i => (B j)⁻¹*B i) ?_ fix b
  simp only [map_mul]
  exact h.family.rigid.rigid sub keep base

end Sketch
end BGT.Gap.Power.Rotations
