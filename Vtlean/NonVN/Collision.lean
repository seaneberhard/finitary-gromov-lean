import Vtlean.NonVN.Net
import Vtlean.NonVN.Evaluation
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Small quotient balls by collision in the compressed operator space

Even if the ambient space is infinite dimensional, all effective
operators here act on the range of the projection.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open Module
namespace Compression
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (p : Compression G (E →L[ℝ] E))
variable {S : Finset G} {δ w C : ℝ}

def space : Submodule ℝ E := p.P.toLinearMap.range

def rank := finrank ℝ p.space

def compressed (g : G) : p.space →L[ℝ] p.space :=
  p.P.rangeRestrict.comp ((p.act g).comp p.space.subtypeL)

theorem compressed_norm (g : G) : ‖p.compressed g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖(p.P * p.act g) x‖ ≤ ‖(x:E)‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (p.proj_act g))

theorem compressed_dist (x y : G) :
    ‖p.compression x-p.compression y‖ ≤ ‖p.compressed x-p.compressed y‖ := by
  refine (p.compression x-p.compression y).opNorm_le_bound (norm_nonneg (p.compressed x-p.compressed y)) ?_
  intro v
  have hv : ‖p.P.rangeRestrict v‖ ≤ ‖v‖ :=
    (p.P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) p.proj)
  exact ((p.compressed x-p.compressed y).le_opNorm (p.P.rangeRestrict v)).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

theorem range_dim (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : finrank ℝ (E →L[ℝ] E) = (finrank ℝ E)^2 := by
  let e : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,finrank_linearMap,pow_two]

def periods (S : Finset G) (w δ : ℝ) := by
  classical
  exact (ball S (2*w)).filter fun z => p.move z ≤ 1/1000+2*w*δ

@[simp] theorem mem_periods {z : G} :
    z ∈ p.periods S w δ ↔ z ∈ ball S (2*w) ∧ p.move z ≤ 1/1000+2*w*δ := by
  classical
  exact Finset.mem_filter

theorem periods_symm : ∀ z ∈ p.periods S w δ, z⁻¹ ∈ p.periods S w δ := by
  intro z hz
  obtain ⟨hz,hd⟩ := (p.mem_periods).mp hz
  exact p.mem_periods.mpr ⟨mem_ball_inv hz,by rwa [p.move_inv]⟩

/-- There are at most 2001^(D²) cells, at radius 1/1000. -/
theorem small_cover [FiniteDimensional ℝ p.space] (hs : ∀ t ∈ S, t⁻¹ ∈ S)
    (hδ : 0 ≤ δ) (hd : ∀ t ∈ S, p.loss t ≤ δ) (hw : 0 ≤ w) :
    ∃ F : Finset G, F ⊆ ball S w ∧ (F.card : ℝ) ≤ 2001^(p.rank^2) ∧
      ∀ y ∈ ball S w, ∃ z ∈ F, z⁻¹*y ∈ p.periods S w δ := by
  obtain ⟨F,hF,hcard,hnet⟩ := image_net (ball S w) (fun x => p.compressed x⁻¹)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1/2000) (fun _ _ => p.compressed_norm _)
  refine ⟨F,hF,?_,?_⟩
  · rw [range_dim] at hcard
    norm_num only [show ((1:ℝ)/2000+1)/(1/2000)=2001 by norm_num] at hcard
    exact hcard
  · intro y hy
    obtain ⟨z,hz,he⟩ := hnet y hy
    refine ⟨z,hz,p.mem_periods.mpr ⟨?_,?_⟩⟩
    · rw [two_mul]
      exact mem_ball_mul hw hw (mem_ball_inv (hF hz)) hy
    · have hxy := (p.compressed_dist z⁻¹ y⁻¹).trans he
      apply (p.collision z y).trans
      linarith [p.word_loss hs hδ hd hw (mem_ball_inv (hF hz)),
        p.word_loss hs hδ hd hw (mem_ball_inv hy)]

omit [Group G] in
theorem cover_count {D : ℕ} {F : Finset G} (hC : log 2001 ≤ C)
    (hF : (F.card : ℝ) ≤ 2001^(D^2)) :
    (F.card : ℝ) ≤ exp (C*(D:ℝ)^2) := by
  apply hF.trans
  have h : log 2001*(D:ℝ)^2 ≤ C*(D:ℝ)^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  apply le_trans _ (exp_le_exp.mpr h)
  rw [mul_comm,← Nat.cast_pow, Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem conjugate_periods {m : ℕ}
    (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ) (hd : ∀ t ∈ S, p.loss t ≤ δ) :
    ∀ z ∈ conjugates S (p.periods S w δ) (m-1),
      p.move z ≤ 1/1000+2*(w+m)*δ := by
  intro z hz
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hz
  have htg : g⁻¹ ∈ ball S (m:ℝ) :=
    ball_mono (Nat.cast_le.mpr (Nat.sub_le m 1)) (mem_ball_inv hg)
  have hu := (p.mem_periods.mp ht).2
  apply (p.move_conj g t).trans
  linarith [p.word_loss hs hδ hd (Nat.cast_nonneg m) htg]

end Compression

end Vtlean.NonVN
