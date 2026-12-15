import Vtlean.NonVN.Gap
import Vtlean.NonVN.LevelSelection

/-!
# Projection onto the selected spectral block and leakage of a generator
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Classical

namespace Block
variable {q : E → ℝ} (d : Block q) (a : Rotation G E)

def W : Submodule ℝ E := Submodule.span ℝ (d.I.image d.e : Set E)

instance dim : FiniteDimensional ℝ d.W :=
  FiniteDimensional.span_of_finite ℝ (d.I.image d.e).finite_toSet

def projection : Compression G (E →L[ℝ] E) where
  act := a.act
  P := d.W.starProjection
  act_le := a.contr
  idem := d.W.isIdempotentElem_starProjection
  proj := d.W.starProjection_norm_le
  compl := by
    change ‖ContinuousLinearMap.id ℝ E-d.W.starProjection‖ ≤ 1
    rw [←Submodule.starProjection_orthogonal]
    exact Submodule.starProjection_norm_le _

theorem space : (d.projection a).space = d.W := Submodule.range_starProjection _

theorem rank : (d.projection a).rank = d.I.card := by
  rw [Compression.rank,d.space]
  exact (Module.finrank_eq_card_basis (OrthonormalBasis.span d.ortho d.I).toBasis).trans
    (Fintype.card_coe _)

omit [Group G] in
theorem coordinates (v : E) : ‖d.W.starProjection v‖^2 = ∑ i ∈ d.I, ⟪d.e i,v⟫^2 := by
  let b : OrthonormalBasis d.I ℝ d.W := OrthonormalBasis.span d.ortho d.I
  change ‖d.W.orthogonalProjectionOnto v‖^2 = _
  rw [←b.sum_sq_inner_right,←Finset.sum_attach d.I (fun i => ⟪d.e i,v⟫^2)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    show (↑(b i):E) = d.e i from OrthonormalBasis.span_apply d.ortho d.I i]

def leakage (s : G) := ∑ i ∈ d.I, ‖d.Wᗮ.starProjection (a.act s⁻¹ (d.e i))‖^2

theorem leakage_nonneg (s : G) : 0 ≤ d.leakage a s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem loss_sq (s : G) : ((d.projection a).loss s)^2 ≤ d.leakage a s := by
  have hp : (d.projection a).loss s ≤ √(d.leakage a s) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
    intro z
    change ‖d.W.starProjection (a.act s ((ContinuousLinearMap.id ℝ E - d.W.starProjection) z))‖ ≤ _
    rw [←Submodule.starProjection_orthogonal]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [d.coordinates,mul_pow,Real.sq_sqrt (d.leakage_nonneg a s),leakage,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [a.pair,←Submodule.inner_starProjection_left_eq_right]
    exact coordinate_bound _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans (Real.sq_sqrt (d.leakage_nonneg a s)).le

theorem energy (S : Finset G) (v : E) :
    ∑ i ∈ d.I, a.energy S v (d.e i) =
      avg S (fun s => ‖(d.projection a).P (a.delta v s)‖^2) := by
  change _ = avg S (fun s => ‖d.W.starProjection (a.delta v s)‖^2)
  simp only [d.coordinates,avg_sum,Rotation.energy]

end Block

end Vtlean.NonVN
