/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctGramMean
public import PowerGap.SuccinctPairMass
public import PowerGap.SuccinctRemovalBudget
public import PowerGap.SuccinctSlotTest
public import PowerGap.SuccinctThreeSlots
public import PowerGap.SuccinctTwiceInserts

/-! Early removal gives additional control of the next insertion component. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem early_drop (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^65)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 920) (t^(splitSize t (finrank ℝ E))))
    (wide : StableSpread L l (t^(splitSize t (finrank ℝ E)))) (lp : 1 ≤ l)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 480960) (tower t 480840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ blockTrack t i h*tower t 480960) :
    ∃ W, l * ‖L.starProjection W‖ ≤ 1/20 ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b c s U W (tower t 5*ε/4) ∧
      ‖firstOp Qᗮ.starProjection (T-L.starProjection T-W)‖ ≤ (tower t 480840)⁻¹ := by
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans norm
  have zf : InPlace b c s U Z ε := (stable.orth b c).project b c fix
  have sm := mul_le_mul_of_nonneg_right (removal_factor big a.dim) p
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 480960 := by
    have w := tower_pos t 5
    nlinarith only [sm,cost,p,mul_nonneg w.le p]
  have room := capture_dim big a.rank
  have dim := a.rank
  have tp : 1 ≤ t := by omega
  have pos : 0 < finrank ℝ E := (by positivity : 0 < t^2122996).trans_le dim
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    zn (rigid_rel a) pos (by omega) zf (ok.trans (removal_limit big a.stage i))
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b c s U W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have wn : ‖W‖ ≤ 2/3 := return_small b c a ord stable kill spread rank.le
    (Lᗮ.orthogonalProjectionOnto T).prop zn rfl flat w (by linarith only [cost])
  refine ⟨W,wide.return_bound rank.le lp (Lᗮ.orthogonalProjectionOnto T).prop zn rfl rfl,
    wn,w,?_⟩
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  have dp := inv_nonneg.mpr (tower_pos t 480840).le
  exact (first_capture captures rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A flat exclusion up to a previous order suffices for the next projected test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

def Reject (b : OrthonormalBasis D ℝ E) (s : Finset A) (U : A → Rot E)
    (J K : E →L[ℝ] E) (M : ℕ) (τ : ℝ) : Prop :=
  ∀ {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F), Fintype.card I ≤ M →
    ∀ {T : E ⊗[ℝ] F}, ‖T‖ = 1 → (finrank ℝ E:ℝ)*‖marginal T‖ ≤ 10 →
      FirstHarmonic b c J K T →
        ∃ V ∈ relatives s U, τ < 2*‖T-rotateFirst b c V T‖

omit [Finite A] in
theorem tier_return {B M : ℕ} {τ : ℝ} (big : 6000001 ≤ t)
    (prev : Reject b s U J K M τ) (ord : Fintype.card I ≤ M)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (rank : finrank ℝ P ≤ t^(splitSize t (finrank ℝ E))) (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2)
    (fixed : InPlace b c s U W ε) (cost : 4*ε ≤ τ) :
    ‖W‖ ≤ 2/3 := by
  obtain ⟨small,low⟩ := spread.return_flat rank (power_one big _)
    hz norm hw flat
  let X := Lᗮ.starProjection W
  have fn : InPlace b c s U X ε := (stable.orth b c).project b c fixed
  have goal : ‖X‖ ≤ 3/5 := by
    by_contra! high
    have p : 0 < ‖X‖ := by linarith
    have harm := kill _ (Lᗮ.smul_mem (‖X‖⁻¹) (show X ∈ Lᗮ from (Lᗮ.orthogonalProjectionOnto W).prop))
    obtain ⟨V,hV,bad⟩ := prev c ord
      (by rw [norm_smul,norm_inv,Real.norm_of_nonneg p.le,inv_mul_cancel₀ p.ne'])
      (renorm_flat high low) harm
    rw [map_smul,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg p.le,
      mul_left_comm,lt_inv_mul_iff₀ p] at bad
    have k := fn V hV
    have n := ((norm_nonneg _).trans k)
    nlinarith only [k,n,bad,high,cost]
  have eq : X = W-L.starProjection W := by unfold X; rw [L.starProjection_orthogonal]; rfl
  rw [eq] at goal
  linarith only [goal,small,norm_le_norm_sub_add W (L.starProjection W)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Remove a low rank contribution using a smaller order of flat exclusion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem tier_drop {B M : ℕ} {τ : ℝ} (a : Ready big i h s U J K)
    (prev : Reject b s U J K M τ) (ord : Fintype.card I ≤ M)
    (cap : τ ≤ blockTrack t i h*tower t 480960)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (wide : StableSpread L l (t^(splitSize t (finrank ℝ E)))) (lp : 1 ≤ l)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 480960) (tower t 480840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ τ) :
    ∃ W, l * ‖L.starProjection W‖ ≤ 1/20 ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b c s U W (tower t 5*ε/4) ∧
      ‖firstOp Qᗮ.starProjection (T-L.starProjection T-W)‖ ≤ (tower t 480840)⁻¹ := by
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans norm
  have zf : InPlace b c s U Z ε := (stable.orth b c).project b c fix
  have sm := mul_le_mul_of_nonneg_right (removal_factor big a.dim) p
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 480960 := by
    have w := tower_pos t 5
    nlinarith only [sm,cost,cap,p,mul_nonneg w.le p]
  have room := capture_dim big a.rank
  have dim := a.rank
  have tp : 1 ≤ t := by omega
  have pos : 0 < finrank ℝ E := (by positivity : 0 < t^2122996).trans_le dim
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    zn (rigid_rel a) pos (by omega) zf (ok.trans (removal_limit big a.stage i))
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b c s U W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have wn : ‖W‖ ≤ 2/3 := tier_return b c big prev ord stable kill spread rank.le
    (Lᗮ.orthogonalProjectionOnto T).prop zn rfl flat w (by linarith only [cost])
  refine ⟨W,wide.return_bound rank.le lp (Lᗮ.orthogonalProjectionOnto T).prop zn rfl rfl,
    wn,w,?_⟩
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  have dp := inv_nonneg.mpr (tower_pos t 480840).le
  exact (first_capture captures rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Iterate the low-order contraction, retaining the saving from all subsequent insertions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [DecidableEq (Rot E)] in
theorem early_linear (M : E →L[ℝ] E) (a : ℝ) (T : E ⊗[ℝ] F) :
    firstOp M (a • T) = a • firstOp M T := by
  apply mat_injective
  ext x
  simp only [first_apply,map_smul,smul_apply]

theorem early_repeat (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^65)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 920) (t^(splitSize t (finrank ℝ E))))
    (wide : StableSpread L l (t^(splitSize t (finrank ℝ E)))) (lp : 1 ≤ l)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 480960) (tower t 480840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (small : l*(tower t 480840)⁻¹ ≤ 1/20)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ blockTrack t i h*tower t 480960) :
    l * ‖firstOp Qᗮ.starProjection T‖ ≤ l * ‖L.starProjection T‖ + 1 + l*(2/3)^q := by
  have p₀ := zero_le_one.trans lp
  induction q generalizing T ε with
  | zero =>
    have s := (first_contract Qᗮ T).trans norm
    rw [pow_zero,mul_one]
    linarith only [mul_le_mul_of_nonneg_left s p₀,mul_nonneg p₀ (norm_nonneg (L.starProjection T))]
  | succ q ih =>
    let B := tower t 5
    have bp : 1 ≤ B := tower_one _ _
    have pos : 0 < B := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨W,h,k,w,y⟩ := early_drop b c a ord stable kill spread wide lp captures
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    have f := ih wn wf ep cost
    rw [early_linear,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 3/2)] at f
    have i := norm_le_norm_sub_add (firstOp Qᗮ.starProjection T)
      (firstOp Qᗮ.starProjection (L.starProjection T))
    rw [← first_sub] at i
    have j := norm_le_norm_sub_add (firstOp Qᗮ.starProjection (T-L.starProjection T))
      (firstOp Qᗮ.starProjection W)
    rw [← first_sub] at j
    have d := i.trans (add_le_add (j.trans (add_le_add y le_rfl)) (first_contract _ _))
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left d p₀,f,h,small]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Iterated removal with a prescribed previous order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem tier_repeat {B M : ℕ} {τ : ℝ} (a : Ready big i h s U J K)
    (prev : Reject b s U J K M τ) (ord : Fintype.card I ≤ M)
    (cap : τ ≤ blockTrack t i h*tower t 480960)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 480960) (tower t 480840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (q : ℕ) (cost : (tower t 5)^q*ε ≤ τ) :
    ∃ H ∈ L, ‖firstOp Qᗮ.starProjection (T-H)‖ ≤
      3*(tower t 480840)⁻¹ + (2/3:ℝ)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0, L.zero_mem, ?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract Qᗮ T).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos t _).le)))
  | succ q ih =>
    let B := tower t 5
    have bp : 1 ≤ B := tower_one _ _
    have pos : 0 < B := tower_pos _ _
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨W,_,k,w,y⟩ := tier_drop b c a prev ord cap stable kill spread spread (power_one big _) captures
      norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨H,h,d⟩ := ih wn wf ep cost
    refine ⟨L.starProjection T + (2/3:ℝ) • H,
      L.add_mem (starProjection_apply_mem _ _) (L.smul_mem _ h), ?_⟩
    have eq : T - (L.starProjection T + (2/3:ℝ) • H) =
        (T - L.starProjection T - W) - (- (2/3:ℝ)) • ((3/2:ℝ) • W-H) := by module
    rw [eq,first_sub,early_linear]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonpos (by norm_num : -(2/3:ℝ) ≤ 0), pow_succ]
    linarith only [y,d]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Use a uniform loss per induction step, independent of the number of coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem tier_fit {B M : ℕ} (a : Ready big i h s U J K)
    (prev : Reject b s U J K M (tower t 380000*ε)) (ord : Fintype.card I ≤ M)
    (cap : tower t 380000*ε ≤ blockTrack t i h*tower t 480960) (p : 0 ≤ ε)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 480960) (tower t 480840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1)
    (fix : InPlace b c s U T ε) :
    ∃ H ∈ L, ‖firstOp Qᗮ.starProjection (T-H)‖^2 ≤ (tower t 240100)⁻¹ := by
  have u : (tower t 5)^(2*t^240400)*ε ≤ tower t 380000*ε := by
    apply mul_le_mul_of_nonneg_right _ p
    refine le_trans ?_ (tower_mono big (by decide : 240406 ≤ 380000))
    unfold tower
    rw [← pow_mul,mul_left_comm,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      (pow_succ' t (5+240400)).symm.le)
  obtain ⟨H,r,w⟩ := tier_repeat b c a prev ord cap stable kill spread captures norm fix p _ u
  refine ⟨H,r,?_⟩
  have j : (2/3:ℝ)^(2*t^240400) ≤ (tower t 240400)⁻¹ := by
    unfold tower
    rw [pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have d := one_div_le_one_div_of_le (tower_pos t 240400)
    (tower_mono big (by decide : 240400 ≤ 480840))
  rw [one_div,one_div] at d
  have m : 4*tower t 240100 ≤ tower t 240400 := by
    have o : 4 ≤ tower t 240100 := (by norm_num : (4:ℝ) ≤ 80000).trans
      (tower_big big _ (by decide))
    exact (mul_le_mul_of_nonneg_right o (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have x : 4*(tower t 240400)⁻¹ ≤ (tower t 240100)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact m
  have y : ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ (tower t 240100)⁻¹ := by
    linarith only [j,w,d,x]
  exact (pow_le_pow_left₀ (norm_nonneg _) y 2).trans (sq_le
    (inv_nonneg.mpr (tower_pos _ _).le) (inv_le_one_of_one_le₀ (tower_one _ _)))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An insertion-space estimate at a variable order below the block dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

set_option exponentiation.threshold 25000000

theorem tier_protected {t u : ℕ} (bound : u ≤ 240050) (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (big : 6000001 ≤ t) (dim : t^((splitSize t (finrank ℝ E))+u+50) ≤ finrank ℝ E)
    (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ (power t (u/2+20))^2) :
    StableSpread (inserts b c J K) (power t (u/2+20)) (t^(splitSize t (finrank ℝ E))) := by
  refine ⟨assembly_energy_spread b c jk pos small (power_pos big _) size,?_⟩
  intro P rank H h
  have sqr : (power t (u/2+20))^2 = power t ((u/2+20)+(u/2+20)) := by rw [sq,power_mul]
  have words : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t (splitSize t (finrank ℝ E)) := by
    rw [sqr] at size
    linarith only [size,power_mono big (by have := splitSize_lo t (finrank ℝ E); omega : ((u/2+20)+(u/2+20)) ≤ (splitSize t (finrank ℝ E))),
      Nat.cast_nonneg (α := ℝ) (Fintype.card (I × UnitIndex J K))]
  have rp : (finrank ℝ P:ℝ) ≤ power t (splitSize t (finrank ℝ E)) := Nat.cast_le.mpr rank
  have room : 4000*power t ((u/2+20)+(u/2+20))*power t (splitSize t (finrank ℝ E)) ≤ (finrank ℝ E:ℝ) := by
    rw [mul_assoc,power_mul]
    exact (power_gain big (by omega : ((u/2+20)+(u/2+20))+(splitSize t (finrank ℝ E)) < (splitSize t (finrank ℝ E))+u+50) (by norm_num)).trans
      (Nat.cast_le.mpr dim)
  have cap : (finrank ℝ E:ℝ)*‖firstOp P.starProjection H‖^2 ≤
      (5*power t (splitSize t (finrank ℝ E)))*(2*‖H‖^2) :=
    (insertion_rank b c jk pos small P H h).trans
      (mul_le_mul_of_nonneg_right (by linarith only [rp,words]) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sqr]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (finrank ℝ E:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_right room (sq_nonneg ‖H‖),
    mul_le_mul_of_nonneg_left cap (power_pos big ((u/2+20)+(u/2+20))).le]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A purity is the squared norm of a second, shorter tensor. Projecting its two outside slots gives a bound with two copies of the error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {X A B D E : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def mixedRows (e : X ≃ A × B) (v w : X → E) (a : A × A) :=
  ∑ z : B, v (e.symm (a.1,z)) ⊗ₜ[ℝ] w (e.symm (a.2,z))

def mixedMass (e : X ≃ A × B) (v w : X → E) :=
  ∑ a, ‖mixedRows e v w a‖^2

omit [Fintype X] [FiniteDimensional ℝ E] in
theorem mixedMass_self (e : X ≃ A × B) (v : X → E) :
    mixedMass e v v = purity e v := rfl

omit [Fintype X] [FiniteDimensional ℝ E] in
theorem mixedMass_comm (e : X ≃ A × B) (v w : X → E) :
    mixedMass e v w = mixedMass e w v := by
  refine Fintype.sum_equiv (Equiv.prodComm A A) _ _ fun a => ?_
  simp only [← real_inner_self_eq_norm_sq,mixedRows,sum_inner,inner_sum,inner_tmul,
    Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,mul_comm]

omit [Fintype X] [Fintype A] in
theorem first_mixed (e : X ≃ A × B) (v w : X → E) (M : E →L[ℝ] E) (a : A × A) :
    mixedRows e (M ∘ v) w a = firstOp M (mixedRows e v w a) := by
  apply mat_injective
  ext x
  rw [first_apply]
  simp [mixedRows,mat_pure,InnerProductSpace.rankOne_apply]

omit [Fintype X] [Fintype A] in
theorem mixedRows_basis (e : X ≃ A × B) (b : OrthonormalBasis D ℝ E)
    (v w : X → E) (a : A × A) (i : D) :
    mat (mixedRows e v w a) (b i) =
      ∑ z, ⟪w (e.symm (a.2,z)),b i⟫ • v (e.symm (a.1,z)) := by
  simp [mixedRows,mat_pure,InnerProductSpace.rankOne_apply]

omit [Fintype X] in
theorem mixedMass_split (e : X ≃ A × B) (v w : X → E) (P : Submodule ℝ E) :
    mixedMass e v w = mixedMass e (P.starProjection ∘ v) w +
      mixedMass e (Pᗮ.starProjection ∘ v) w := by
  let b := stdOrthonormalBasis ℝ E
  rw [mixedMass,mixedMass,mixedMass,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [pair_norm b,pair_norm b,pair_norm b,← sum_add_distrib,first_mixed,first_mixed]
  refine sum_congr rfl fun i _ => ?_
  rw [first_apply,first_apply]
  exact norm_sq_eq_add_norm_sq_starProjection _ P

theorem purity_split (e : X ≃ A × B) (v : X → E) (P : Submodule ℝ E) :
    purity e v ≤ 2*mixedMass e (Pᗮ.starProjection ∘ v) v +
      (∑ x, ‖P.starProjection (v x)‖^2)^2 := by
  have s := mixedMass_split e v v P
  have u := mixedMass_split e v (P.starProjection ∘ v) P
  have w := mixedMass_split e v (Pᗮ.starProjection ∘ v) P
  rw [mixedMass_self, mixedMass_comm e _ v] at s
  rw [mixedMass_self, mixedMass_comm e (Pᗮ.starProjection ∘ v) (P.starProjection ∘ v)] at u
  rw [mixedMass_comm e v _] at w
  have p : 0 ≤ mixedMass e (Pᗮ.starProjection ∘ v) (Pᗮ.starProjection ∘ v) :=
    sum_nonneg fun _ _ => sq_nonneg _
  have k := purity_le e (P.starProjection ∘ v)
  simp only [Function.comp_apply] at k
  linarith

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Coordinates of the reduced density and the two-sided projection estimate for a flat marginal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

abbrev Twin (A : Type) := (A ⊕ A) ⊕ Unit

def twinEquiv (A D : Type) :
    (Twin A → D) ≃ ((A → D) × (A → D)) × D :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.funUnique Unit _))

theorem twin_card (A : Type) [Fintype A] : Fintype.card (Twin A) = 2*Fintype.card A+1 := by
  simp [Twin,two_mul]

def twinRows (x : Twin s → D) : E :=
  mat (mixedRows (splitSet s D) v v ((twinEquiv s D x).1)) (b (twinEquiv s D x).2)

variable (c : OrthonormalBasis (Twin s → D) ℝ F)

omit [DecidableEq D] in
theorem twin_norm : ‖pack c (twinRows b s v)‖^2 = purity (splitSet s D) v := by
  rw [pack_norm,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type,← mixedMass_self]
  simp only [mixedMass,twinRows,Equiv.apply_symm_apply,pair_norm b]

omit [DecidableEq D] in
theorem twin_project (M : E →L[ℝ] E) :
    ‖firstOp M (pack c (twinRows b s v))‖^2 = mixedMass (splitSet s D) (M ∘ v) v := by
  rw [pair_norm c,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [mixedMass,first_mixed,pair_norm b,first_apply,pack_at,twinRows,Equiv.apply_symm_apply]

omit [DecidableEq D] in
theorem twin_mass (P : Submodule ℝ E) :
    ‖pack c (twinRows b s v)‖^2 ≤ 2*‖firstOp Pᗮ.starProjection (pack c (twinRows b s v))‖^2 +
      ((finrank ℝ P:ℝ)*‖mat (raw v)‖)^2 := by
  rw [twin_norm,twin_project]
  refine (purity_split (splitSet s D) v P).trans
    (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) ?_ _))
  let d := EuclideanSpace.basisFun (I → D) ℝ
  have t := pow_le_pow_left₀ (norm_nonneg _) (first_rank P (pack d v)) 2
  rw [pair_norm d,mul_pow,Real.sq_sqrt (by positivity),← marginal_norm,pack_cov] at t
  simpa only [first_apply,pack_at] using t

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Sums of squared entries and the two Gram matrices of a real array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

def energy (f : A → ℝ) : ℝ := ∑ x, (f x)^2

def area (T : A → B → ℝ) : ℝ := ∑ a, energy (T a)

def pair (T : A → C → ℝ) (U : B → C → ℝ) (a : A) (b : B) : ℝ :=
  ∑ c, T a c * U b c

def mass (T : A → C → ℝ) := area (pair T T)

theorem ep (f : A → ℝ) : 0 ≤ energy f := sum_nonneg fun _ _ => sq_nonneg _

theorem ap (T : A → B → ℝ) : 0 ≤ area T := sum_nonneg fun _ _ => ep _

theorem mp (T : A → B → ℝ) : 0 ≤ mass T := ap _

theorem area_flip (T : A → B → ℝ) : area (flip T) = area T := by
  unfold area energy
  exact sum_comm

theorem energy_equiv (e : A ≃ B) (f : A → ℝ) (g : B → ℝ)
    (k : ∀ a, f a = g (e a)) : energy f = energy g :=
  Fintype.sum_equiv e _ _ (fun a => by rw [k])

theorem area_equiv {T : A → B → ℝ} {U : C → D → ℝ}
    (e : A ≃ C) (w : B ≃ D) (k : ∀ a b, T a b = U (e a) (w b)) : area T = area U :=
  Fintype.sum_equiv e _ _ (fun a => energy_equiv w _ _ (k a))

theorem mass_equiv {T : A → B → ℝ} {U : C → D → ℝ}
    (e : A ≃ C) (w : B ≃ D) (k : ∀ a b, T a b = U (e a) (w b)) : mass T = mass U :=
  area_equiv e e fun a c => Fintype.sum_equiv w _ _ (fun b => by rw [k,k])

theorem pair_area (T : A → C → ℝ) (U : B → C → ℝ) :
    area (pair T U) =
      ∑ i, ∑ j, pair (flip T) (flip T) i j * pair (flip U) (flip U) i j := by
  let f (x : A × B) (y : C × C) := T x.1 y.1 * U x.2 y.1 * (T x.1 y.2 * U x.2 y.2)
  have h := sum_comm (s := univ) (t := univ) (f := f)
  simp only [Fintype.sum_prod_type,f] at h
  simp only [area,energy,pair,flip,sq,sum_mul_sum]
  rw [h]
  simp only [mul_mul_mul_comm (T _ _) (U _ _) (T _ _) (U _ _)]

theorem mass_flip (T : A → B → ℝ) : mass (flip T) = mass T := by
  unfold mass
  rw [pair_area T T]
  simp only [area,energy,sq]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A weighted Cauchy inequality for mixed Gram matrices and monotonicity under diagonal contractions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

theorem gram_amgm (T : A → C → ℝ) (U : B → C → ℝ) (z : ℝ) :
    2*z*area (pair T U) ≤ mass T + z^2*mass U := by
  rw [pair_area,← mass_flip T,← mass_flip U]
  simp only [mass,area,energy,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    linarith only [sq_nonneg (pair (flip T) (flip T) i j - z * pair (flip U) (flip U) i j)]

theorem mass_le (T : A → B → ℝ) : mass T ≤ (area T)^2 := by
  rw [area,sq,sum_mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_mul_sq_le_sq_mul_sq univ (T i) (T j)

theorem gram_area (T : A → B → ℝ) : energy (fun x : A × B => T x.1 x.2) = area T := by
  rw [energy,Fintype.sum_prod_type]; rfl

theorem scale_area (T : A → B → ℝ) (s : A → ℝ) (p : ∀ a, |s a| ≤ 1) :
    area (fun i j => s i*T i j) ≤ area T := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  change (s i*T i j)^2 ≤ (T i j)^2
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (p i))

theorem mass_scale (T : A → B → ℝ) (s : A → ℝ) (p : ∀ a, |s a| ≤ 1) :
    mass (fun i j => s i*T i j) ≤ mass T := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have g (x) : s x ^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (p x)
  have w (a b) : pair (fun i j => s i*T i j) (fun i j => s i*T i j) a b =
      s a*s b*pair T T a b := by
    simp only [pair,mul_sum,mul_mul_mul_comm (s a) _ (s b)]
  rw [w,mul_pow,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left (sq_nonneg _) (g _)).trans (g _))

theorem mass_scale_col (T : A → B → ℝ) (s : B → ℝ) (p : ∀ a, |s a| ≤ 1) :
    mass (fun i j => s j*T i j) ≤ mass T := by
  rw [← mass_flip,← mass_flip T]
  exact mass_scale _ _ p

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! One label for the sampled subspace and a separate label for each exceptional basis direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

abbrev WalshBits (D : Type) [Fintype D] := Fin (Nat.log 2 (Fintype.card D)+1)

omit [DecidableEq D] in
theorem bits_fit (D : Type) [Fintype D] :
    Fintype.card D < Fintype.card (WalshBits D → Bool) := by
  rw [Fintype.card_fun,Fintype.card_bool,show Fintype.card (WalshBits D) =
    Nat.log 2 (Fintype.card D)+1 from Fintype.card_fin _]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem bits_small (D : Type) [Fintype D] [Nonempty D] :
    Fintype.card (WalshBits D → Bool) ≤ 2*Fintype.card D := by
  rw [Fintype.card_fun,Fintype.card_bool,show Fintype.card (WalshBits D) =
    Nat.log 2 (Fintype.card D)+1 from Fintype.card_fin _,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Fintype.card_pos.ne'))

def GoodTag (q : Finset D) (f : D → L → Bool) :=
  ∀ a b, f a = f b ↔ a=b ∨ a ∈ q ∧ b ∈ q

omit [DecidableEq D] in
theorem some_tag (q : Finset D) : ∃ f : D → WalshBits D → Bool, GoodTag q f := by
  classical
  have z : Fintype.card (Option D) ≤ Fintype.card (WalshBits D → Bool) := by
    rw [Fintype.card_option]
    exact bits_fit D
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le z
  refine ⟨fun i => e (if i ∈ q then none else some i),fun a b => ?_⟩
  rw [e.injective.eq_iff]
  by_cases h : a=b
  · subst b; simp
  by_cases ha : a ∈ q <;> by_cases hb : b ∈ q <;> simp [ha,hb,h]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
