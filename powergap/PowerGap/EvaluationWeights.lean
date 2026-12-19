/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Means
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A test may depend on the sampled point. Its squared value costs at most the dimension of the test space times the uniform second moment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V]

theorem evaluation_bound (P : I → ℝ) (p : ∀ i, 0 ≤ P i) (A : V →ₗ[ℝ] (I → ℝ))
    (f : I → V) {c : ℝ} (pos : 0 ≤ c) (small : ∀ i, ∑ j, P j * (A (f i) j)^2 ≤ c) :
    ∑ i, P i * (A (f i) i)^2 ≤ (finrank ℝ V : ℝ) * c := by
  let B : V →ₗ[ℝ] EuclideanSpace ℝ I := {
    toFun := fun v => (EuclideanSpace.equiv I ℝ).symm fun j => √(P j) * A v j
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp [mul_left_comm] }
  let W := LinearMap.range B
  let b := stdOrthonormalBasis ℝ W
  let g (i : I) : W := ⟨B (f i),f i,rfl⟩
  have coord (i j : I) : ((g i).val j)^2 = P j * (A (f i) j)^2 := by
    change (√(P j) * A (f i) j)^2 = _
    rw [mul_pow, Real.sq_sqrt (p j)]
  have n (i : I) : ‖g i‖^2 ≤ c := by
    rw [← Submodule.norm_coe,EuclideanSpace.real_norm_sq_eq]
    simp_rw [coord]
    exact small i
  have point (i : I) : P i * (A (f i) i)^2 ≤ (∑ j, ((b j).val i)^2) * c := by
    have h := congrArg ((EuclideanSpace.proj i).comp W.subtypeL) (b.sum_repr' (g i))
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    have ev (w : W) : ((EuclideanSpace.proj i).comp W.subtypeL) w = w.val i := rfl
    simp only [ev] at h
    have a := sum_mul_sq_le_sq_mul_sq univ (fun j => ⟪b j,g i⟫) (fun j => (b j).val i)
    rw [h,coord,OrthonormalBasis.sum_sq_inner_right,mul_comm (‖g i‖^2)] at a
    exact a.trans (mul_le_mul_of_nonneg_left (n i) (by positivity))
  refine (sum_le_sum fun i _ => point i).trans ?_
  rw [← sum_mul, sum_comm]
  simp only [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe, OrthonormalBasis.norm_eq_one,
    one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast LinearMap.finrank_range_le B) pos

section TwoDraws
variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

def twoDraw (μ : Law E) (f : Rot E → Rot E → ℝ) : ℝ :=
  μ.mean fun R => μ.mean fun S => f R S

theorem draws_sum (μ : Law E) (f : Rot E → Rot E → ℝ) :
    twoDraw μ f = ∑ p : μ.atoms × μ.atoms,
      (μ.mass p.1.val * μ.mass p.2.val) * f p.1.val.2 p.2.val.2 := by
  simp only [twoDraw,Law.mean,smul_eq_mul,Finset.mul_sum,mul_assoc,Fintype.sum_prod_type]
  exact (sum_attach μ.atoms fun i =>
    ∑ j ∈ μ.atoms, μ.mass i * (μ.mass j * f i.2 j.2)).symm.trans
      (sum_congr rfl fun i _ => (sum_attach μ.atoms fun j =>
        μ.mass i.val * (μ.mass j * f i.val.2 j.2)).symm)

theorem two_draw_eval (μ : Law E) (A : Rot E → Rot E → D →ₗ[ℝ] ℝ)
    (g : Rot E → Rot E → ℝ) {c : ℝ} (pos : 0 ≤ c)
    (h : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ∃ v,
      g r.2 s.2 ≤ (A r.2 s.2 v)^2 ∧ twoDraw μ (fun R S => (A R S v)^2) ≤ c) :
    twoDraw μ g ≤ (finrank ℝ D : ℝ)*c := by
  let I := μ.atoms × μ.atoms
  let P (i : I) := μ.mass i.1.val * μ.mass i.2.val
  let B : D →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => A i.1.val.2 i.2.val.2
  have p (i : I) : 0 ≤ P i := mul_nonneg (μ.pos _ i.1.property) (μ.pos _ i.2.property)
  choose v l u using fun i : I => h _ i.1.property _ i.2.property
  rw [draws_sum]
  refine le_trans ?_ (evaluation_bound P p B v pos ?_)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (l i) (p i)
  · intro i
    have z := u i
    rw [draws_sum] at z
    exact z

end TwoDraws

end Sketch
end BGT.Gap.Power.Rotations
