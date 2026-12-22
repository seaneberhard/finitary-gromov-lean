/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalGramTrace
public import PowerGap.IntervalProjectionCapture
public import PowerGap.IntervalRankUpgrade
public import PowerGap.IntervalRemovalBudget
public import PowerGap.IntervalSlotTest
public import PowerGap.IntervalWalshFreeze
public import PowerGap.PilotPrelude

/-! Freeze all exceptional coordinates once by recording a square compression. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
open TensorProduct

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : Finset D} {f : D → L → Bool} {V : Rot E} {δ : ℝ}
  {A : Type} [Finite A] {s r : Finset A} [DecidableEq (Rot E)]
  {U : A → Rot E} {W : Rot E} {t i h n : ℕ} {P : Submodule ℝ E}

set_option exponentiation.threshold 25000000

omit [DecidableEq I] [DecidableEq L] in
theorem freeze_tagged_stable [Nonempty D] (big : 6000001 ≤ t)
    (ne : r.Nonempty) (inc : r ⊆ s) (hw : W ∈ (relatives s U)^n)
    (b : OrthonormalBasis D ℝ E) (u : I → Table M D) (tag : GoodTag q f)
    (bad : ∀ x ∉ q, b x ∈ P) (stable : Fixed (relatives s U) id P.starProjection δ)
    (bd : (2*(n:ℝ)+1)*δ ≤ (tower t 318750)⁻¹)
    (ρ : ℝ) :
    ∃ z ⊆ r, z.Nonempty ∧
      price r U ρ ≤ 2^((t^10+3)*(finrank ℝ P)^2+(t^9+3)*(Fintype.card (I × M)*finrank ℝ E))*price z U ρ ∧
      ∀ a ∈ z, ∀ c ∈ z, ∀ i j,
        ‖((U a*W)⁻¹*(U c*W)) (probe b (tagged f (u i)) j)-probe b (tagged f (u i)) j‖ ≤
          2*((2:ℝ)^(t^9))⁻¹ := by
  obtain ⟨y,sub,good,keep,k⟩ := freeze_relative ne inc stable hw
    (inv_pos.mpr (tower_pos _ _)).le bd (freeze_precision big) ρ
  let T := I × M
  let e := Fintype.equivFin T
  let v : T → E := fun p => goodProbe b q (u p.1) p.2
  have vn (p : T) : ‖v p‖ ≤ 1 := good_probe_norm _ _ _ _
  obtain ⟨z,s',n',g,k'⟩ := fix_tuple good U (fun x => W (v (e.symm x)))
    (fun x => (W.norm_map _).le.trans (vn _)) (t^9) ρ
  refine ⟨z,s'.trans sub,n',?_,fun a ha c hc i j => ?_⟩
  · rw [pow_add,mul_assoc]
    exact keep.trans (Nat.mul_le_mul_left _ g)
  have m (p : T) : ‖((U a*W)⁻¹*(U c*W)) (v p)-v p‖ ≤ ((2:ℝ)^(t^9))⁻¹ := by
    have d := k' c hc a ha (e p)
    rw [e.symm_apply_apply] at d
    rw [← (U a*W).norm_map,map_sub]
    change ‖(U a*W) ((U a*W).symm ((U c*W) (v p)))-(U a*W) (v p)‖ ≤ _
    rwa [LinearIsometryEquiv.apply_symm_apply]
  refine tagged_probe_change b _ tag (by positivity) j.1 j.2 (m (i,j.1)) (fun x hx => ?_)
  have l := k a (s' ha) c (s' hc) _ (bad _ (mem_compl.mp hx))
  rwa [b.orthonormal.norm_eq_one,mul_one] at l

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A second, scalar invariant cut fits before the next rigidity threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {t i h d : ℕ}

theorem stable_dim (big : 6000001 ≤ t) (large : t^2579996 ≤ d) :
    5*t^(splitSize t d) ≤ d := by
  exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (split_power big large (by omega)))

theorem stable_fee {m n : ℕ} {b : ℝ} (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (l : 318890 ≤ m) (u : m < n) (b₀ : 0 ≤ b) (price : b ≤ tower t m) :
    (d:ℝ)^2 * (((tower t 318890)⁻¹)⁻¹*(b*(blockTrack t i h*tower t m))) ≤
      blockTrack t i h*tower t n := by
  let B := tower t m
  have bp : 0 < B := tower_pos _ _
  have p := (block_δ big i).le.trans (block_base big i h)
  rw [inv_inv]
  calc
    _ ≤ B^2 * (B*(B*(blockTrack t i h*B))) := by
      have w := tower_pos t 318890
      have z := tower_pos t m
      have f := strong_dim big dim m (by omega)
      have c := tower_mono big l
      gcongr
    _ = blockTrack t i h*B^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tower_raise big u (by omega)) p

theorem stable_limit (big : 6000001 ≤ t) (st : h ≤ 2) :
    blockTrack t i h*tower t 318975 ≤ (outer big).τ i-4*blockTrack t i h := by
  let B := tower t 319035
  let a := blockTrack t i h
  have bp : 1 ≤ B := tower_one _ _
  have p : 0 ≤ a := (block_δ big i).le.trans (block_base big i h)
  have c : 20*B^6*a ≤ (outer big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 319035 (by decide)))
      (block_δ big i).le (block_limit big i) st).2
  rw [le_sub_iff_add_le,mul_comm,← add_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ p) c
  have r : tower t 318975 ≤ B := tower_mono big (by decide)
  linarith only [r,bp,show B ≤ B^6 from le_self_pow₀ bp (by decide)]

theorem stable_relax (big : 6000001 ≤ t) :
    (tower t 318870)⁻¹+(tower t 318870)⁻¹ ≤ (tower t 318840)⁻¹ := by
  rw [← two_mul,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have u : 2 ≤ tower t 318840 := le_trans (by norm_num) (tower_big big _ (by decide))
  exact (mul_le_mul_of_nonneg_right u (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem stable_small (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    tower t 318880*((d:ℝ)*(tower t 318890)⁻¹) ≤ ((tower t 318870)⁻¹)^2/4 := by
  let B := tower t 318880
  have bp : 0 < B := tower_pos _ _
  have c : 4 ≤ B := le_trans (by norm_num) (tower_big big 318880 (by decide))
  have d' : (d:ℝ) ≤ B := strong_dim big dim 318880 (by decide)
  have a : tower t 318870 ≤ B := tower_mono big (by decide)
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,div_div,
    div_le_div_iff₀ (tower_pos _ _) (mul_pos (pow_pos (tower_pos _ _) _) (by norm_num)),one_mul]
  have p := tower_pos t 318870
  calc
    _ ≤ B*B*(B^2*B) := by gcongr
    _ = B^5 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem stable_large (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) < tower t 318880*(((tower t 318870)⁻¹)^2/4) := by
  let B := tower t 318870
  have bp : 0 < B := tower_pos _ _
  have c : 4 < B := lt_of_lt_of_le (by norm_num) (tower_big big 318870 (by decide))
  have d' : (d:ℝ) ≤ B := strong_dim big dim 318870 (by decide)
  rw [inv_pow,← one_div,div_div,← mul_div_assoc,mul_one,
    lt_div_iff₀ (mul_pos (pow_pos bp _) (by norm_num))]
  calc
    _ ≤ B*(B^2*4) := by gcongr
    _ < B*(B^2*B) := by gcongr
    _ = B^4 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An unnormalized average over the real, complex or quaternionic scalar directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

def enlarge (J A : E →L[ℝ] E) := A + J*A*adjoint J

theorem enlarge_comm (k : Imaginary K) (A : E →L[ℝ] E) :
    K*enlarge K A = enlarge K A*K := by
  unfold enlarge
  rw [mul_add,add_mul,← mul_assoc K (K*A),← mul_assoc K K,k.square,
    mul_assoc (K*A),k.gram,neg_mul,one_mul,neg_mul,k.skew,mul_neg,
    neg_neg,mul_one,add_comm]

theorem enlarge_keep (j : Imaginary J) (anti : K*J = -(J*K)) (comm : K*A = A*K) :
    K*enlarge J A = enlarge J A*K := by
  unfold enlarge
  rw [mul_add,add_mul,comm,j.skew,mul_neg,mul_neg,neg_mul]
  congr 2
  rw [← mul_assoc K (J*A),← mul_assoc K J,anti,neg_mul,mul_assoc J K A,
    comm,neg_mul,← mul_assoc J A,mul_assoc (J*A),anti,mul_neg,neg_neg]
  simp only [mul_assoc]

theorem enlarge_both (jk : ScalarList J K) (A : E →L[ℝ] E) :
    J*enlarge J (enlarge K A) = enlarge J (enlarge K A)*J ∧
    K*enlarge J (enlarge K A) = enlarge J (enlarge K A)*K := by
  rcases jk with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,a⟩
  · simp
  · exact ⟨enlarge_comm j _,by simp⟩
  exact ⟨enlarge_comm j _,enlarge_keep j a (enlarge_comm k _)⟩

theorem enlarge_move (h : J = 0 ∨ Imaginary J) (m : J*op V = op V*J)
    (f : commError A V ≤ ε) :
    commError (enlarge J A) V ≤ ε+ε := by
  refine commError_add f ?_
  have p := (norm_nonneg _).trans f
  rcases h with rfl|j
  · simpa [commError] using p
  have u : commError J V ≤ 0 := by rw [commError,m,sub_self,norm_zero]
  have v : commError (adjoint J) V ≤ 0 := by rw [commError,j.skew,neg_mul,mul_neg,m,sub_self,norm_zero]
  have w := commError_mul (commError_mul u f j.norm (le_refl _)) v (le_refl _) (show ‖adjoint J‖ ≤ 1 by rw [adjoint.norm_map]; exact j.norm)
  simpa using w

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Keep the commutator estimate supplied by the cut, also for tests outside the original family. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I D : Type} [Fintype D] {b : OrthonormalBasis D ℝ E} {a : D → ℝ}
  {g θ ε τ : ℝ} {s : Finset I} {U : I → (E →L[ℝ] E)} {r : ℕ}

theorem Below.precise (q : Below S Q θ) (rank : finrank ℝ Q + r ≤ finrank ℝ E)
    (hard : Rigid s U r τ)
    (symm : S.toLinearMap.IsSymmetric)
    (moves : ∀ x ∈ s, ‖S * U x - U x * S‖ ≤ ε)
    (gp : 0 < g) (fit : (finrank ℝ E : ℝ)^2 * (g⁻¹*ε) ≤ τ) :
    ∃ R : Submodule ℝ E, finrank ℝ R ≤ r ∧ Below S R (θ+(finrank ℝ E:ℝ)*g) ∧
      ∀ X : E →L[ℝ] E, ‖R.starProjection*X-X*R.starProjection‖ ≤
        (finrank ℝ E:ℝ)^2*(g⁻¹*‖S*X-X*S‖) := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset (Fin (finrank ℝ E)) := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  have sep : Separated u a g := fun i hi j hj =>
    le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)
  have small := rayleigh_rank (P := axis b u)
    (fun _ hy => high_quad d (fun i hi => by linarith [high i hi]) hy) q gp
  have gap' := hard.cut d moves sep gp (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at gap' bound
  refine ⟨axis b u,?_,(fun _ hy => low_quad d (fun i hi => by linarith [low i hi]) hy),?_⟩
  rw [axis_rank] at small ⊢
  · omega
  intro X
  have a := d.cut (X := X) sep gp le_rfl
  rwa [Fintype.card_fin] at a

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The capturing subspace may be chosen almost invariant at a controlled precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I : Type} {s : Finset I} {U : I → Rot E} {r m j : ℕ} {τ ε g : ℝ}

theorem Charge.retain (a : Charge s U r j ε g δ S Q) (b : CaptureBudget s U r m τ ε g δ)
    (lt : j < m) (bad : ¬ Captures s U r ε δ Q) :
    ∃ T R, Charge s U r (j+1) ε g δ T R ∧ Fixed s U R.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*((m:ℝ)*ε))) := by
  unfold Captures at bad
  push Not at bad
  obtain ⟨V,rank,comm,x,hx,u,miss⟩ := bad
  have le : (j:ℝ) ≤ m := by exact_mod_cast lt.le
  have sm := a.quad x hx
  rw [u,one_pow,mul_one] at sm
  have small := sm.trans ((mul_le_mul_of_nonneg_right le
    (mul_nonneg (by positivity) b.sep.le)).trans b.small)
  have symm : (S+V.starProjection).toLinearMap.IsSymmetric := a.symm.add V.starProjection_isSymmetric
  have fm : Fixed s U (S+V.starProjection) ((↑(j+1:ℕ):ℝ)*ε) := by
    intro i hi
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact commError_add (a.comm i hi) (comm i hi)
  have q := a.quad.add_proj V
  have size : finrank ℝ (Q ⊔ V : Submodule ℝ E) ≤ 2*r := by
    have := finrank_sup_add_finrank_inf_eq Q V
    have := a.rank
    omega
  have k : (↑(j+1:ℕ):ℝ)*ε ≤ m*ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ m from lt)) b.nonneg
  obtain ⟨R,rk,lim,comm⟩ := q.precise (by have := b.room; omega) b.hard symm
    (fun i hi => (fm i hi).trans k) b.sep b.cost
  refine ⟨S+V.starProjection,R,⟨rk,?_,symm,?_,fm,?_⟩,fun i hi => (comm _).trans ?_⟩
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact lim
  · intro y
    rw [add_apply,inner_add_left,proj_inner]
    exact add_nonneg (a.psd _) (sq_nonneg _)
  · intro A
    obtain ⟨B,e⟩ := energy_gain a.psd u b.positive miss.le small A
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact le_trans (add_le_add le_rfl (a.bound B)) e

  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((fm i hi).trans k)
    (inv_nonneg.mpr b.sep.le)) (by positivity)

theorem CaptureBudget.stable (b : CaptureBudget s U r m τ ε g δ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ Captures s U r ε δ Q ∧
      Fixed s U Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*((m:ℝ)*ε))) := by
  by_contra bad
  have build (j : ℕ) (lt : j ≤ m) : ∃ T R, Charge s U r j ε g δ T R ∧
      Fixed s U R.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*((m:ℝ)*ε))) := by
    induction j with
    | zero =>
      refine ⟨_,_,zero_charge,fun i _ => ?_⟩
      have gp := b.sep
      have ep := b.nonneg
      simp only [commError,starProjection_bot,zero_mul,mul_zero,sub_self,norm_zero]
      positivity
    | succ j ih =>
      obtain ⟨T,R,a,c⟩ := ih (by omega)
      exact a.retain b lt (fun h => bad ⟨R,a.rank,h,c⟩)
  obtain ⟨S,_,a,_⟩ := build m le_rfl
  exact b.large.not_ge ((a.bound 0).trans_eq (energy_zero S))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The scalar average is positive, has small range and controls the original projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

theorem enlarge_inner (J A : E →L[ℝ] E) (x y : E) :
    ⟪enlarge J A x,y⟫ = ⟪A x,y⟫ + ⟪A (adjoint J x),adjoint J y⟫ := by
  change ⟪A x + J (A (adjoint J x)),y⟫ = _
  rw [inner_add_left,adjoint_inner_right]

theorem enlarge_symm (J : E →L[ℝ] E) (h : A.toLinearMap.IsSymmetric) :
    (enlarge J A).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪enlarge J A x,y⟫ = ⟪x,enlarge J A y⟫
  rw [real_inner_comm _ x,enlarge_inner,enlarge_inner]
  refine congrArg₂ (· + ·) ?_ ?_ <;> exact (h _ _).trans (real_inner_comm _ _)

theorem enlarge_pos (J K : E →L[ℝ] E) (P : Submodule ℝ E) (x : E) :
    ‖P.starProjection x‖^2 ≤ ⟪enlarge J (enlarge K P.starProjection) x,x⟫ := by
  rw [enlarge_inner,enlarge_inner,enlarge_inner]
  simp only [proj_inner]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem enlarge_below (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    Below (enlarge J (enlarge K P.starProjection)) (forbidden J K P) 0 := by
  intro x hx
  rw [zero_mul]
  apply le_of_eq
  apply (mem_orthogonal _ _).mp hx
  change P.starProjection x + K (P.starProjection (adjoint K x)) +
    J (P.starProjection (adjoint J x) + K (P.starProjection (adjoint K (adjoint J x)))) ∈ _
  rw [map_add,add_add_add_comm]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (P.orthogonalProjectionOnto x).prop
      ⟨_,(P.orthogonalProjectionOnto (adjoint J x)).prop,rfl⟩)
    (Submodule.add_mem_sup ⟨_,(P.orthogonalProjectionOnto (adjoint K x)).prop,rfl⟩
      ⟨_,(P.orthogonalProjectionOnto (adjoint K (adjoint J x))).prop,rfl⟩)

theorem forbidden_eq (j : P.starProjection*J = J*P.starProjection)
    (k : P.starProjection*K = K*P.starProjection) : forbidden J K P = P := by
  have h (V : E →L[ℝ] E) (q : P.starProjection*V = V*P.starProjection) :
      P.map V.toLinearMap ≤ P := by
    rintro _ ⟨x,hx,rfl⟩
    apply starProjection_eq_self_iff.mp
    change (P.starProjection*V) x = V x
    rw [q,mul_apply_eq_comp,starProjection_eq_self_iff.mpr hx]
  have jk : P.starProjection*(J*K) = J*K*P.starProjection := by
    rw [← mul_assoc,j,mul_assoc,k,mul_assoc]
  exact le_antisymm (sup_le (sup_le le_rfl (h J j)) (sup_le (h K k) (h _ jk)))
    ((le_sup_left : P ≤ P ⊔ P.map J.toLinearMap).trans le_sup_left)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A spectral cut of the scalar average preserves capture and commutes with the scalar field. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {I : Type} {s : Finset I} {D : Finset (Rot E)} {F : I → Rot E} {r : ℕ} {g η θ : ℝ}

theorem Captures.pull (a : Captures s F r ε δ Q) (p : 0 ≤ δ)
    (low : Below (enlarge J (enlarge K Q.starProjection)) P θ) (fit : θ ≤ δ^2) :
    Captures s F r ε (δ+δ) P := by
  intro R rank fix x hx u
  have e := (enlarge_pos J K Q x).trans (low x hx)
  rw [u,one_pow,mul_one] at e
  have l := le_of_sq_le_sq (e.trans fit) p
  have m := a.unit rank fix (show Qᗮ.starProjection x ∈ Qᗮ from
    (Qᗮ.orthogonalProjectionOnto x).prop)
  have n := mul_le_of_le_one_right p ((Qᗮ.norm_starProjection_apply_le x).trans_eq u)
  rw [← starProjection_add_starProjection_orthogonal (K := Q) x,map_add]
  exact (norm_add_le _ _).trans (add_le_add ((R.norm_starProjection_apply_le _).trans l) (m.trans n))

theorem StableRefine (jk : ScalarList J K) (cj : ∀ U ∈ D, J*op U = op U*J)
    (ck : ∀ U ∈ D, K*op U = op U*K)
    (hard : Rigid D (fun U => op U) r τ) (rank : 5*r ≤ finrank ℝ E)
    (small : finrank ℝ Q ≤ r) (fixed : Fixed D id Q.starProjection η)
    (gp : 0 < g) (fee : (finrank ℝ E:ℝ)^2*(g⁻¹*(4*η)) ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ r ∧ forbidden J K P = P ∧
      Fixed D id P.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*(4*η))) ∧
      Below (enlarge J (enlarge K Q.starProjection)) P (0+(finrank ℝ E:ℝ)*g) := by
  let S := enlarge J (enlarge K Q.starProjection)
  have a : (J = 0 ∨ Imaginary J) ∧ (K = 0 ∨ Imaginary K) := by
    rcases jk with ⟨j,k⟩|⟨j,k⟩|⟨j,k,_⟩ <;> tauto
  have b : Fixed D id S (4*η) := by
    intro U hu
    refine (enlarge_move a.1 (cj U hu) (enlarge_move a.2 (ck U hu) (fixed U hu))).trans_eq ?_
    ring
  obtain ⟨P,rk,low,comm⟩ := (enlarge_below J K Q).precise
    (by have := forbidden_rank J K Q;omega) hard
    (enlarge_symm J (enlarge_symm K Q.starProjection_isSymmetric)) b gp fee
  have c (X : E →L[ℝ] E) (u : X*S=S*X) : P.starProjection*X=X*P.starProjection := by
    have v := comm X
    change ‖_‖ ≤ _*(g⁻¹*‖S*X-X*S‖) at v
    rw [u,sub_self,norm_zero,mul_zero,mul_zero] at v
    exact sub_eq_zero.mp (norm_le_zero_iff.mp v)
  obtain ⟨j,k⟩ := enlarge_both jk Q.starProjection
  exact ⟨P,rk,forbidden_eq (c J j) (c K k),fun U hu =>
    (comm _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (b U hu) (inv_pos.mpr gp).le) (by positivity)),low⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Produce an invariant exceptional space that captures all almost fixed rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {I : Type} {s : Finset I} {D : Finset (Rot E)} {F : I → Rot E} {r : ℕ} {g η θ : ℝ}

variable {t i h : ℕ} {big : 6000001 ≤ t} [Finite I] [DecidableEq (Rot E)]

theorem stable_common (a : Ready big i h s F J K) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures (relatives s F) id (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 318960)
        (tower t 318870)⁻¹ Q ∧
      Fixed (relatives s F) id Q.starProjection (blockTrack t i h*tower t 318965) := by
  have p := (block_δ big i).le.trans (block_base big i h)
  have w : (finrank ℝ E:ℝ)^2 * (((tower t 318890)⁻¹)⁻¹*
      (((2^(t^318880):ℕ):ℝ)*(blockTrack t i h*tower t 318960))) ≤
      blockTrack t i h*tower t 318965 := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact stable_fee big a.dim (by decide) (by decide) (tower_pos t 318880).le
      (tower_mono big (by decide))
  have b : CaptureBudget (relatives s F) id (t^(splitSize t (finrank ℝ E))) (2^(t^318880))
      ((outer big).τ i-4*blockTrack t i h) (blockTrack t i h*tower t 318960)
      (tower t 318890)⁻¹ (tower t 318870)⁻¹ := by
    refine ⟨rigid_rel a,capture_dim big a.rank,mul_nonneg p (tower_pos _ _).le,
      inv_pos.mpr (tower_pos _ _),w.trans ((mul_le_mul_of_nonneg_left
        (tower_mono big (by decide)) p).trans (stable_limit big a.stage)),
        inv_nonneg.mpr (tower_pos _ _).le,?_,?_⟩
    all_goals rw [Nat.cast_pow,Nat.cast_ofNat]
    · exact stable_small big a.dim
    · exact stable_large big a.dim
  obtain ⟨Q,rk,capt,fix⟩ := b.stable
  exact ⟨Q,rk,capt,fun U hu => (fix U hu).trans w⟩

theorem stable_cover (a : Ready big i h s F J K) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures (relatives s F) id (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 318960)
        (tower t 318840)⁻¹ Q ∧
      Fixed (relatives s F) id (forbidden J K Q).starProjection (blockTrack t i h*tower t 318975) := by
  obtain ⟨Q,rk,capt,fix⟩ := stable_common a
  have fee := stable_fee (i := i) (h := h) (m := 318965) (n := 318975) big a.dim
    (by decide) (by decide) (by norm_num : (0:ℝ) ≤ 4)
    (le_trans (by norm_num) (tower_big big _ (by decide)))
  obtain ⟨P,rP,eq,fixed,low⟩ := StableRefine a.units (fun _ hu => central_rel a.left hu)
    (fun _ hu => central_rel a.right hu) (rigid_rel a) (stable_dim big a.rank)
    rk fix (inv_pos.mpr (tower_pos _ _)) (fee.trans (stable_limit big a.stage))
  have u : 0+(finrank ℝ E:ℝ)*(tower t 318890)⁻¹ ≤ ((tower t 318870)⁻¹)^2 := by
    rw [zero_add]
    exact (le_mul_of_one_le_left (mul_nonneg (by positivity) (inv_pos.mpr (tower_pos _ _)).le)
      (tower_one t 318880)).trans ((stable_small big a.dim).trans
        (div_le_self (sq_nonneg _) (by norm_num)))
  refine ⟨P,rP,fun R r v x hx n =>
    (capt.pull (inv_pos.mpr (tower_pos _ _)).le low u R r v x hx n).trans
      (stable_relax big),?_⟩
  rw [eq]
  exact fun U hu => (fixed U hu).trans fee

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Charge a square for the action on the almost invariant exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {t i h d r m : ℕ}

theorem stable_square (big : 6000001 ≤ t) (dim : t^2579996 ≤ d) (rank : r ≤ 4*t^(splitSize t d)) :
    r^2 ≤ d*t^2579939 := by
  have tp : 0 < t := by omega
  have pos := (pow_pos tp _).trans_le dim
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  have p := (Nat.mul_le_mul_right (t^(splitSize t d)) (by omega : 4 ≤ t)).trans_eq
    (pow_succ' t (splitSize t d)).symm
  refine (Nat.pow_le_pow_left (rank.trans p) 2).trans ?_
  rw [← pow_mul]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self t pos.ne'))
  rw [← pow_add]
  refine Nat.pow_le_pow_right tp ?_
  have split_bound := (rank_lines h).2
  omega

theorem stable_charge (big : 6000001 ≤ t) (samples : m ≤ t^2579939)
    (size : r^2 ≤ d*t^2579939) :
    (t^10+3)*r^2+(t^9+3)*(m*d) ≤ d*t^2579968 := by
  have tp : 0 < t := by omega
  have p : t^10+3 ≤ t^11 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  have q : t^9+3 ≤ t^11 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  rw [mul_comm m d]
  refine (Nat.add_le_add (Nat.mul_le_mul p size)
    (Nat.mul_le_mul q (Nat.mul_le_mul_left _ samples))).trans ?_
  rw [mul_left_comm,← mul_add,← pow_add]
  exact Nat.mul_le_mul_left _ (power_add (by omega) (by decide) (by decide))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Fix the action on a repeated table by recording one common exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000

variable {I L E D M : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
  [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {J K : E →L[ℝ] E}

theorem walsh_cell [Nonempty D] [DecidableEq D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^318730)
    {samples : ℕ} (ys : samples ≤ 3000001) (fee : Fintype.card I*t^samples ≤ t^2579939)
    {z : Finset D} {f : D → WalshBits D → Bool} (tag : GoodTag z f) {R : Submodule ℝ E}
    (bad : ∀ x ∉ z, b x ∈ R) (rankR : (finrank ℝ R)^2 ≤ finrank ℝ E*t^2579939)
    (stable : Fixed (relatives s U) id R.starProjection (blockTrack t i h*tower t 318975))
    {v : (I → D) → E}
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 318960))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy (taggedRows f u) v ≤ 4*Fintype.card (I → Fin (t^samples) × (WalshBits D → Bool))) :
    ∀ {q : ℕ}, (2*(q:ℝ)+1)*(blockTrack t i h*tower t 318975) ≤ (tower t 318750)⁻¹ →
    ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
    ∃ z ⊆ r, z.Nonempty ∧
      price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^2579968)*price z U ((weak big).ρ 0) ∧
      ∀ x ∈ z, ∀ y ∈ z,
        ‖(op (U x*W) - op (U y*W))*mat (sampled (taggedRows f u) v)‖ ≤ (tower t 4)⁻¹ := by
  have tp : 0 < t := by omega
  have : NeZero (t^samples) := ⟨by positivity⟩
  intro q bound W hw r inc ne
  obtain ⟨z,sub,n,keep,fix⟩ := freeze_tagged_stable big ne inc hw b u tag bad stable bound ((weak big).ρ 0)
  refine ⟨z,sub,n,keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),
    fun x hx y hy => ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact stable_charge big fee rankR
  have m : (U y)⁻¹*U x ∈ relatives s U :=
    mem_image.mpr ⟨(y,x),mem_product.mpr ⟨inc (sub hy),inc (sub hx)⟩,rfl⟩
  have d : Fintype.card D ≤ t^3000001 := (Module.finrank_eq_card_basis b.toBasis).ge.trans a.dim
  rw [← op_left (U y*W)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one,sub_mul,
    one_mul]
  have jo : Fintype.card I ≤ t^3000001 := ord.trans (Nat.pow_le_pow_right tp (by decide))
  have sz : Fintype.card (Fin (t^samples)) ≤ t^3000001 := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right tp ys
  have all := walsh_card _ _ d sz
  have ds : Fintype.card D ≤ t^3000001 * (2*t^3000001) :=
    d.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have act := test_shift test m hw
  rw [show W⁻¹*((U y)⁻¹*U x)*W = (U y*W)⁻¹*(U x*W) by
    rw [mul_inv_rev]; simp only [mul_assoc]] at act
  have ep := mul_pos (turn_positive big i h) (tower_pos t 318960)
  have p := padded_motion b (by positivity) act (fix y hy x hx) (walsh_cost big ds d) (walsh_cost big all d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit big jo) energy
  have bd := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tower_mono big (by decide : 318960 ≤ 318975)) (turn_positive big i h).le)
    (by positivity : (0:ℝ) ≤ 2*(q:ℝ)+1)).trans bound
  exact p.trans (pad_total big jo (pad_test big (by decide : 6 ≤ 318740) (by decide)
    bd (by positivity) (array_size big d ord)))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The entropy cost of the masked sampling criterion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {t i h d k : ℕ} {big : 6000001 ≤ t} {L E : Type} [Finite L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r s : Finset L} {U : L → Rot E} {J K : E →L[ℝ] E}
  {Y : E ⊗[ℝ] E}

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [DecidableEq (Rot E)] {b : OrthonormalBasis D ℝ E} {v : (I → D) → E}

theorem tagged_price [Nonempty D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^318730)
    {samples : ℕ} (ys : samples ≤ 3000001) (fee : Fintype.card I*t^samples ≤ t^2579939)
    {z : Finset D} {f : D → WalshBits D → Bool} (tag : GoodTag z f) {R : Submodule ℝ E}
    (bad : ∀ x ∉ z, b x ∈ R) (rankR : (finrank ℝ R)^2 ≤ finrank ℝ E*t^2579939)
    (stable : Fixed (relatives s U) id R.starProjection (blockTrack t i h*tower t 318975))
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 318960))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy (taggedRows f u) v ≤ 4*Fintype.card (I → Fin (t^samples) × (WalshBits D → Bool)))
    (small : ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled (taggedRows f u) v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹) :
    ∃ k : ℕ, k*t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧
      price s U ((weak big).ρ 0) ≤ 2^((turns t (finrank ℝ E))*(finrank ℝ E*t^2579968)+(18+3)*(k*k)) := by
  have tp : 0 < t := by omega
  have ne := Finset.card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^5159994)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨P,rank,cut⟩ := small
  have one : 1 ∈ relatives s U := by
    obtain ⟨x,hx⟩ := ne
    exact mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,inv_mul_cancel (U x)⟩
  obtain ⟨q,bd,drop⟩ := auxiliary_drops a one rank
  have record : ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
      ∃ z ⊆ r, z.Nonempty ∧
        price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^2579968)*price z U ((weak big).ρ 0) ∧
          ∀ x ∈ z, ∀ y ∈ z, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*tilted P W‖ ≤
            3/100000000 := by
    intro W hw r inc n
    obtain ⟨z,sub,nz,keep,m⟩ := walsh_cell a b ord ys fee tag bad rankR stable test u energy bd W hw r inc n
    exact ⟨z,sub,nz,keep,fun x hx y hy => cell_difference big a.dim cut (m x hx y hy)⟩
  obtain ⟨r,_,nr,keep,X,xp,xm,cells⟩ := repeat_cells ne drop record le_rfl
  obtain ⟨k,rk,card⟩ := turn_cover r nr U big xp xm cells
  exact ⟨k,rk,keep.trans (by rw [pow_add]; exact Nat.mul_le_mul_left _ card)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The schedule guarantees the variance criterion and leaves room for the common exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

omit [DecidableEq (Rot E)] in
theorem discard_rank (big : 6000001 ≤ t) {d p w : ℕ}
    (rank : t^2579996 ≤ d) (cost : p*t^511 ≤ d) (r : w ≤ 4*t^(splitSize t d)) :
    (p+2*w)*t^508 ≤ d := by
  have a : p*t^509 ≤ d :=
    (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 509 ≤ 511))).trans cost
  have b : w*t^509 ≤ d := by
    have s := r.trans ((Nat.mul_le_mul_right _ (by omega : 4 ≤ t)).trans
      (pow_succ' t (splitSize t d)).symm.le)
    refine (Nat.mul_le_mul_right _ s).trans ?_
    rw [← pow_add]
    exact split_power big rank (by omega)
  rw [pow_succ,← mul_assoc] at a b
  have u := (Nat.mul_le_mul_left (p*t^508) (show 3 ≤ t by omega)).trans a
  have v := (Nat.mul_le_mul_left (w*t^508) (show 3 ≤ t by omega)).trans b
  rw [add_mul,mul_assoc]
  omega

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
