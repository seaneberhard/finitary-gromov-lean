/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProjectedProbe

/-! Low rank, a small scalar multiple of the identity, a small skew map and small uniform errors each give a negligible test against the retained field. -/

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

theorem Selected.small_subspace (h : Selected big k u B ν x M T)
    (r : finrank ℝ Q ≤ 4*t^280668) :
    meanSq (projected Q (kept ν t x M T)) ≤ invPower t 12929 := by
  let e := stdOrthonormalBasis ℝ Q
  have c := h.smooth.cont
  have b := h.smooth.bound
  have a (i) : ⟪moment (projected Q (kept ν t x M T)),dyad (e i : F)⟫ ≤ 4/dR F := by
    rw [moment_project Q c b,starProjection_eq_self_iff.mpr (e i).prop]
    exact (h.axis _).1.trans_eq (by rw [norm_coe,e.orthonormal.norm_eq_one,one_pow,mul_one])
  rw [← projected_trace Q c b]
  refine (sum_le_sum (s := univ) (fun i _ => a i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
  have l : (finrank ℝ Q : ℝ) ≤ 4*power t 280668 := by unfold power; exact_mod_cast r
  have d : power t 293598 ≤ dR F := Nat.cast_le.mpr h.family.rank
  have p := (power_pos big _).trans_le d
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right l (by norm_num : (0:ℝ) ≤ 4)) p.le).trans ?_
  refine (div_le_div_of_nonneg_left (by unfold power; positivity) (power_pos big _) d).trans ?_
  rw [div_eq_mul_inv,mul_right_comm 4]
  exact power_inv_gain big
    (by decide : 280668+12929 < 293598) (by norm_num : (4:ℝ)*4 ≤ 6000001)

theorem Selected.probe_low (h : Selected big k u B ν x M T)
    (r : finrank ℝ Q ≤ 4*t^280668) (range : ∀ z, Y z ∈ Q) (n : ‖vec Y‖ ≤ 8) :
    probeSq (kept ν t x M T) Y ≤ invPower t 12923 := by
  have b := probe_error big (projected_cont Q h.smooth.cont) (projected_le Q h.smooth.bound)
    (h.small_subspace r) n
  simp only [probeSq,projected,inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (range _)] at b
  exact b

theorem Selected.probe_fitted (h : Selected big k u B ν x M T)
    (sk : adjoint X = -X) (b : ‖X‖ ≤ invPower t 137000)
    (a : |s| ≤ invPower t 146797) (w : ‖vec X‖ ≤ 8) :
    probeSq (kept ν t x M T) (s • 1 + X) ≤ invPower t 12922 := by
  let f := transverse ν (temp t) x M
  let v := boosted t f
  have c : Continuous f := transverse_cont ν (temp_pos big) h.unit.le M
  have e : ∀ g, ‖f g‖ ≤ 1 := transverse_le ν (temp t) h.unit.le M
  have cc : Continuous v := boost_cont big c
  have ve : ∀ g, ‖v g‖ ≤ 1 := boost_le big f
  have cheap (Y : F →L[ℝ] F) (m : probeSq f Y ≤ invPower t 119998) :
      probeSq v Y ≤ invPower t 12923 :=
    (boost_probe big c e Y).trans ((mul_le_mul_of_nonneg_left m (power_pos big _).le).trans
      (power_inv_bound big (by decide)))
  have rank := h.cut.rank
  have a₀ := cheap (s • 1) (transverse_scalar_small big ν h.unit.le M
    (a.trans (invPower_mono big (by decide))))
  have a₁ : probeSq (projected T v) (s • 1) ≤ invPower t 12923 := by
    have z : (finrank ℝ T:ℝ) ≤ 2*power t 280668 := by unfold power; exact_mod_cast rank
    refine (projected_scalar ve T s).trans ?_
    rw [← sq_abs,mul_comm]
    refine (mul_le_mul z (pow_le_pow_left₀ (abs_nonneg _) a 2) (sq_nonneg _) (by unfold power; positivity)).trans ?_
    rw [invPower_pow]
    exact power_inv_gain big (by decide) (by norm_num)
  obtain ⟨sk',b'⟩ := compress_skew_op Tᗮ sk
  have a₂ := cheap _ (transverse_skew_small big h.family.dim ν h.unit.le M sk' (b'.trans b))
  have a₃ : probeSq (kept ν t x M T) (X*T.starProjection) ≤ invPower t 12923 := by
    refine h.probe_low (Q := T.map X.toLinearMap) ((Submodule.finrank_map_le _ _).trans
      (by omega)) ?_ ((vec_right_contraction X T.starProjection_norm_le).trans w)
    exact fun z => Submodule.mem_map.mpr ⟨_,T.starProjection_apply_mem z,rfl⟩
  have sh := probe_complement T cc ve (s • 1)
  have xh := projected_skew_bound T cc ve X
  change probeSq (projected Tᗮ v) (X*T.starProjection) ≤ _ at a₃
  refine (probe_add h.smooth.cont h.smooth.bound _ _).trans ?_
  change 2*(probeSq (projected Tᗮ v) (s • 1)+probeSq (projected Tᗮ v) X) ≤ _
  linarith only [a₀,a₁,a₂,a₃,sh,xh,invPower_gain big (by decide : 12922 < 12923)
    (by norm_num : (16:ℝ) ≤ 6000001)]

omit [Nontrivial F] in
theorem Selected.probe_tiny (h : Selected big k u B ν x M T) (w : ‖X‖ ≤ invPower t 300000) :
    probeSq (kept ν t x M T) X ≤ invPower t 12923 := by
  have d : dR F ≤ power t 300000 := Nat.cast_le.mpr h.family.dim
  refine (probe_le h.smooth.bound X).trans ((mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) w _) d (dR_nonneg _) (sq_nonneg _)).trans ?_)
  rw [mul_comm,invPower_pow]
  exact power_inv_bound big (by decide)

end Sketch
end BGT.Gap.Power.Rotations
