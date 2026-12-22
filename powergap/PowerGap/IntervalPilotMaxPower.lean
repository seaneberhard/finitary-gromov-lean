/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotPairBranch
public import PowerGap.PilotPrelude

/-! Motion of the remainder is measured at the same distinguished slot. The number of slots is paid only when the order drops. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

omit [Finite A] [DecidableEq (Rot E)] in
theorem branch_motion {V : Rot E} (v : ∀ x ∈ Q, V x = x) {δ a u : ℝ}
    (e : ‖firstOp Qᗮ.starProjection (T-H-W)‖ ≤ δ)
    (h : ‖H-rotateFirst b c V H‖ ≤ a)
    (w : ‖firstOp Qᗮ.starProjection ((3/2:ℝ) • W-rotateFirst b c V ((3/2:ℝ) • W))‖ ≤ u) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤ 2*δ+a+2/3*u := by
  let g := rotateFirst b c V
  have eq : T-g T = (T-W-g (T-W)) + (W-g W) := by rw [map_sub]; abel
  rw [show T-rotateFirst b c V T = _ from eq,first_sum]
  have y : T-H-W = T-W-H := by abel
  rw [y] at e
  apply (norm_add_le _ _).trans
  refine add_le_add (part_motion b c Q v e h) ?_
  rw [map_smul,← smul_sub,first_scalar,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)] at w
  unfold g
  linarith only [w]

variable {V : Rot E} {q : ℕ}

theorem branch_estimate (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (v : Admissible Q J K V) (ord : Fintype.card I ≤ q) (size : q ≤ momentOrder t (finrank ℝ E))
    (prev : PathMove b s U V t i h q) (n : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε)
    (p : 0 ≤ ε) (r : ℕ)
    (cost : (tower t 5)^r*ε ≤ blockTrack t i h*tower t 20759) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤
      slotCost (Fintype.card (I × UnitIndex J K))*pathLoss t q r := by
  induction r generalizing T ε with
  | zero =>
    have f := norm_sub_le T (rotateFirst b c V T)
    rw [LinearIsometryEquiv.norm_map] at f
    exact (first_contract _ _).trans (f.trans ((by linarith only [n] : ‖T‖+‖T‖ ≤ 2).trans
      (path_start _ _ _)))
  | succ r ih =>
    have ep := mul_nonneg (tower_pos t 5).le p
    have y := cost
    rw [pow_succ,mul_assoc] at y
    have le := le_mul_of_one_le_left ep (one_le_pow₀ (tower_one t 5) (n := r))
    obtain ⟨X,W,e,m,f,z⟩ := pair_branch b c a prep (ord.trans size) captures n fix p (le.trans y)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [m]
    have wf : InPlace b c s U ((3/2:ℝ) • W) (tower t 5*ε) := by
      intro R hR
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [f R hR,ep]
    have tail := ih wn wf ep y
    have step := assembly_motion b c v.left v.right X
      (r := 6*pathLoss t q (r+1)) (fun j => prev.six b _ ((tail_card j.1).le.trans ord)
        _ _ (z j).1 p cost (z j).2)
    exact (branch_motion b c v.fix e step tail).trans (path_pay _ _ _ _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Induct on tensor order. Each call passes its remaining precision allowance to every lower-order coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 1500000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem path_step [Finite A] (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (v : Admissible Q J K V) (qmax : q+1 ≤ momentOrder t (finrank ℝ E))
    (prev : PathMove b s U V t i h q) : PathMove b s U V t i h (q+1) := by
  intro I F _ _ _ _ _ c ord r X n ε ep cost fix
  have size := ord.trans qmax
  apply (telescope_slots b c Q v.fix X).trans
  have k : (Fintype.card (I × UnitIndex J K):ℝ) ≤ power t 20540 :=
    (le_mul_of_one_le_left (by positivity) (by norm_num)).trans (unit_count big (size.trans (moment_order_le big _)) J K)
  apply le_trans _ (path_spend big (size.trans (moment_order_le big _)) k q r)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [map_sub,focus_rotate]
  have d := tail_card j
  have under : Fintype.card {l // l ≠ j} ≤ q := by omega
  have place : InPlace b (tails j D) s U (focusAt b c j X) ε := by
    intro W hW
    rw [← focus_rotate,← map_sub,LinearIsometryEquiv.norm_map]
    exact fix W hW
  apply (branch_estimate b (tails j D) a prep captures v under (by omega) prev
    (by rwa [LinearIsometryEquiv.norm_map]) place ep r cost).trans
  refine mul_le_mul_of_nonneg_right ?_ (path_positive _ _ _).le
  rw [slotCost,slotCost,Fintype.card_prod,Fintype.card_prod]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ d.le)) (by norm_num))

theorem path_move [Finite A] (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (v : Admissible Q J K V) (qmax : q ≤ momentOrder t (finrank ℝ E)) :
    PathMove b s U V t i h q := by
  induction q with
  | zero => exact path_zero b v
  | succ _ ih => exact path_step b a prep captures v qmax (ih (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A single precision allowance covers the full tensor expansion. Its exponent is linear in the moment order up to fixed powers of the base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 1500000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem path_ready (big : 6000001 ≤ t) {ε : ℝ}
    (p : 0 ≤ ε) (use : ε ≤ blockTrack t i h*tower t 20750) :
    (tower t 5)^(4*t^20640)*ε ≤ blockTrack t i h*tower t 20759 := by
  have d : 4*t^20640 ≤ t^20641 := by
    rw [pow_succ' t 20640]
    exact Nat.mul_le_mul_right _ (by omega)
  have k := tensor_power (a := 5) (c := 20750) big d (by decide)
  have l := (block_δ big i).le.trans (block_base big i h)
  refine (mul_le_mul k use p (tower_pos _ _).le).trans ?_
  rw [mul_left_comm,← sq]
  exact mul_le_mul_of_nonneg_left (tower_raise big (by decide) (by omega)) l

theorem path_exact (big : 6000001 ≤ t) (dim : q ≤ t^20530) :
    pathLoss t q (4*t^20640) ≤ (tower t 20610)⁻¹ := by
  have a : (5/6:ℝ)^(4*t^20640) ≤ (tower t 20640)⁻¹ := by
    rw [tower,pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have f := tensor_power (a := 5) (c := 20610) big dim (by decide)
  have w : 2 ≤ tower t 20610 := le_trans (by norm_num) (tower_big big _ (by decide))
  rw [pathLoss]
  refine (mul_le_mul f (add_le_add le_rfl a) (by have := tower_pos t 20640; positivity)
    (tower_pos _ _).le).trans ?_
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (tower_pos _ _).le)
    (tower_pos _ _).le).trans (by rw [← sq,← pow_succ]; exact tower_raise big (by decide) (by omega))

theorem path_invariance [Finite A] (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (X : F) (n : ‖X‖ ≤ 1)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ blockTrack t i h*tower t 20750)
    (v : Admissible Q J K V) :
    ‖X - liftRot b c V X‖ ≤ (tower t 20610)⁻¹ := by
  have ep := mul_nonneg ((block_δ big i).le.trans (block_base big i h)) (tower_pos t 20750).le
  exact (path_move b a prep captures v ord c le_rfl _ X n _ ep
    (path_ready big ep le_rfl) fix).trans (path_exact big (ord.trans (moment_order_le big _)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An approximation to left invariance on all products of boundedly many real matrix coefficients, by a single finitely supported distribution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 1500000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

def testProd {I : Type} [Fintype I] (z w : I → E) (U : Rot E) :=
  ∏ j, ⟪U (z j),w j⟫

def MomentLaw (law : Law E) (t : ℕ) (Q : Submodule ℝ E) (J K : E →L[ℝ] E) :=
  ∀ V, Admissible Q J K V → ∀ {I : Type} [Fintype I], Fintype.card I ≤ momentOrder t (finrank ℝ E) →
    ∀ z w : I → E, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) →
      |law.mean (testProd z w) - law.mean (fun U => testProd z w (V*U))| ≤ (tower t 20610)⁻¹

section
variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)

theorem testProd_mean (z w : I → E) (law : Law E) (V : Rot E) :
    law.mean (testProd z w)-law.mean (fun U => testProd z w (V*U)) =
      ⟪law.mean (productAt b c z)-liftRot b c V (law.mean (productAt b c z)),mono b c w⟫ := by
  rw [inner_sub_left,Law.mean_inner]
  have eq : liftRot b c V (law.mean (productAt b c z)) =
      law.mean (fun U => productAt b c z (V*U)) := by
    unfold Law.mean productAt
    simp only [map_sum,map_smul,lift_pure]
    rfl
  rw [eq,Law.mean_inner]
  simp only [productAt,mono_inner,testProd]
  rfl

theorem testProd_displace {z : I → E} (w : I → E) (n : ∀ j, ‖w j‖ ≤ 1) {δ : ℝ}
    (bound : ‖law.mean (productAt b c z)-liftRot b c V (law.mean (productAt b c z))‖ ≤ δ) :
    |law.mean (testProd z w)-law.mean (fun U => testProd z w (V*U))| ≤ δ := by
  rw [testProd_mean b c]
  refine (inner_estimate _ ?_).trans bound
  rw [mono_norm]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => n i)).trans_eq (by simp)
end

variable [Finite A] [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}

theorem design_from_comparison (a : Ready big i h s U J K)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (test : law.Compares (relatives s U) (blockTrack t i h)
      (blockTrack t i h*tower t 20740) (blockTrack t i h*tower t 20740)) :
    MomentLaw law t Q J K := by
  classical
  intro V v I _ ord z w n m
  let D := Fin (finrank ℝ E)
  let F := EuclideanSpace ℝ (I → D)
  obtain ⟨Q',r',c',fixed⟩ := stable_cover a
  obtain ⟨b,z,wz⟩ := CutGram.align (forbidden J K Q')
  have prep : Prepared b a := ⟨Q',z,r',wz,c',fixed⟩
  let c : OrthonormalBasis (I → D) ℝ F := EuclideanSpace.basisFun _ _
  apply testProd_displace b c w m
  apply path_invariance b a prep captures c ord _ (mean_norm _ (productAt_bound b c n)) _ v
  intro W hW
  have p := track_positive big i h
  refine (productAt_fixed b c n hW (mul_nonneg p.le (tower_pos _ _).le) p.le test).trans ?_
  refine design_move big i h (design_small big a.index a.stage) rfl ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact design_precision big a.dim (ord.trans (moment_order_le big _)) i h

theorem short_design (a : Ready big i h s U J K) :
    ∃ (Q : Submodule ℝ E) (law : Law E) (q : ℕ), finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      law.Short (relatives s U) q ∧ q ≤ 2^(t^287363) ∧
      q*blockTrack t i h ≤ (tower t 20725)⁻¹ ∧ MomentLaw law t Q J K ∧
      Fixed (relatives s U) id (forbidden J K Q).starProjection (blockTrack t i h*tower t 20775) := by
  obtain ⟨Q,rk,cap,fixed⟩ := stable_cover a
  have p := track_positive big i h
  have ep := mul_pos p (tower_pos t 20740)
  obtain ⟨j,low,high⟩ := integral_step ep (design_small big a.index a.stage)
  have fee := design_length big a.dim i h high
  obtain ⟨ν,short,test⟩ := short_law (a := 0) (l := t^287363)
    (relatives s U) ep p (track_box big i h) low le_rfl
  rw [pow_zero,inv_one,mul_one] at test
  exact ⟨Q,ν,_,rk,short,fee.2,fee.1,design_from_comparison a cap test,fixed⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Symmetrization by taking independent samples and multiplying one by the inverse of the other. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : Law E}
  {S : Finset (Rot E)} {q : ℕ}

def diffMark (p : Mark E × Mark E) : Mark E :=
  (p.1.1+p.2.1,p.1.2*p.2.2⁻¹)

variable [DecidableEq (Rot E)]

def diffs (ν : Law E) := (ν.atoms ×ˢ ν.atoms).image diffMark

def diffMass (ν : Law E) (i : Mark E) :=
  ∑ p ∈ ν.atoms ×ˢ ν.atoms, if diffMark p = i then ν.mass p.1 * ν.mass p.2 else 0

theorem diffs_eval (ν : Law E) (f : Rot E → ℝ) :
    ∑ i ∈ diffs ν, diffMass ν i * f i.2 = ν.mean (fun Y => ν.mean (fun X => f (X*Y⁻¹))) := by
  unfold diffMass
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ ν.atoms ×ˢ ν.atoms, ν.mass p.1 * ν.mass p.2 * f (diffMark p).2 := by
      refine sum_congr rfl fun p hp => ?_
      simp only [ite_mul,zero_mul,sum_ite_eq,ite_eq_left (show diffMark p ∈ diffs ν from mem_image_of_mem _ hp)]
    _ = _ := by
      rw [sum_product,sum_comm]
      simp only [Law.mean,smul_eq_mul,mul_sum,diffMark]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def symLaw (ν : Law E) : Law E where
  atoms := diffs ν
  mass := diffMass ν
  pos := fun _ _ => sum_nonneg fun p hp => by
    split
    · exact mul_nonneg (ν.pos _ (mem_product.mp hp).1) (ν.pos _ (mem_product.mp hp).2)
    exact le_rfl
  total := by simpa only [mul_one,Law.mean_const] using diffs_eval ν (fun _ => 1)

theorem sym_eval (ν : Law E) (f : Rot E → ℝ) :
    (symLaw ν).mean f = ν.mean (fun Y => ν.mean (fun X => f (X*Y⁻¹))) :=
  diffs_eval ν f

def Reversible (ν : Law E) := ∀ f : Rot E → ℝ, ν.mean (fun U => f U⁻¹) = ν.mean f

theorem reversible_sym (ν : Law E) : Reversible (symLaw ν) := by
  intro f
  rw [sym_eval,sym_eval]
  simp only [mul_inv_rev,inv_inv,Law.mean,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sym_short (inv : S⁻¹ = S) (short : ν.Short S q) :
    (symLaw ν).Short S (2*q) := by
  intro i hi
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp (show i ∈ diffs ν from hi)
  obtain ⟨a,b⟩ := mem_marks.mp (short (mem_product.mp h).1)
  obtain ⟨c,d⟩ := mem_marks.mp (short (mem_product.mp h).2)
  rw [mem_marks]
  change x.1+y.1 ≤ 2*q ∧ x.2*y.2⁻¹ ∈ S^(x.1+y.1)
  rw [pow_add]
  refine ⟨by rw [two_mul]; exact Nat.add_le_add a c,Finset.mul_mem_mul b ?_⟩
  have w : y.2⁻¹ ∈ (S^y.1)⁻¹ := mem_inv.mpr ⟨y.2,d,rfl⟩
  rwa [← inv_pow,inv] at w

omit [DecidableEq (Rot E)] in
theorem mean_difference (ν : Law E) (f g : Rot E → ℝ) {δ : ℝ}
    (h : ∀ V, |f V-g V| ≤ δ) : |ν.mean f-ν.mean g| ≤ δ := by
  simp only [Law.mean,smul_eq_mul,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun i => ν.mass i*δ) ?_).trans_eq ?_
  · intro i hi
    rw [abs_mul,abs_of_nonneg (ν.pos i hi)]
    exact mul_le_mul_of_nonneg_left (h _) (ν.pos _ hi)
  rw [← sum_mul,ν.total,one_mul]

set_option exponentiation.threshold 1200000

theorem MomentLaw.sym {t : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
    (a : MomentLaw ν t Q J K) : MomentLaw (symLaw ν) t Q J K := by
  intro V v I _ ord z w n m
  rw [sym_eval,sym_eval]
  refine mean_difference _ _ _ fun Y => ?_
  simp only [← mul_assoc]
  exact a V v ord (fun i => (Y⁻¹ : Rot E) (z i)) w
    (fun i => by rw [LinearIsometryEquiv.norm_map]; exact n i) m

theorem relatives_inv {A : Type} (s : Finset A) (U : A → Rot E) :
    (relatives s U)⁻¹ = relatives s U := by
  have good (V) (h : V ∈ relatives s U) : V⁻¹ ∈ relatives s U := by
    obtain ⟨x,hx,y,hy,rfl⟩ := unpack h
    rw [mul_inv_rev,inv_inv]
    exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩
  refine Subset.antisymm ?_ ?_
  · intro V h
    obtain ⟨W,hW,rfl⟩ := mem_inv.mp h
    exact good _ hW
  exact fun V h => mem_inv.mpr ⟨V⁻¹,good _ h,inv_inv _⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The same reversible law works for all product tests of degree up to the order selected for this block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 1500000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}

structure Design (ν : Law E) (Q : Submodule ℝ E) (q t i h : ℕ) (s : Finset A)
    (U : A → Rot E) (J K : E →L[ℝ] E) [FiniteDimensional ℝ E] : Prop where
  rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))
  short : ν.Short (relatives s U) (2*q)
  length : q ≤ 2^(t^287363)
  error : q*blockTrack t i h ≤ (tower t 20725)⁻¹
  sym : Reversible ν
  moments : MomentLaw ν t Q J K
  stable : Fixed (relatives s U) id (forbidden J K Q).starProjection (blockTrack t i h*tower t 20775)

variable [FiniteDimensional ℝ E] {q : ℕ}

theorem design [Finite A] (a : Ready big i h s U J K) :
    ∃ Q ν q, Design ν Q q t i h s U J K := by
  obtain ⟨Q,ν,q,rk,m,len,e,u,fixed⟩ := short_design a
  exact ⟨Q,symLaw ν,q,rk,sym_short (relatives_inv _ _) m,len,e,reversible_sym _,u.sym,fixed⟩

theorem Design.right (d : Design law Q q t i h s U J K) (v : Admissible Q J K V)
    {I : Type} [Fintype I] (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (z w : I → E) (n : ∀ i, ‖z i‖ ≤ 1) (m : ∀ i, ‖w i‖ ≤ 1) :
    |law.mean (fun Y => testProd z w Y⁻¹) - law.mean (fun Y => testProd z w (V*Y⁻¹))| ≤
      (tower t 20610)⁻¹ := by
  rw [d.sym (testProd z w),d.sym (fun U => testProd z w (V*U))]
  exact d.moments V v ord z w n m

theorem Design.left (d : Design law Q q t i h s U J K)
    {I : Type} [Fintype I] (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (z w : I → E) (n : ∀ i, ‖z i‖ ≤ 1) (m : ∀ i, ‖w i‖ ≤ 1)
    (v : Admissible Q J K V) :
    |law.mean (testProd z w) - law.mean (fun Y => testProd z w (V*Y))| ≤ (tower t 20610)⁻¹ :=
  d.moments V v ord z w n m

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A counterexample to the proposed strict exponent would give adjusted blocks with all the moment estimates simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 1500000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E} {q : ℕ}

theorem word_central (j : Central s U J) (v : V ∈ (relatives s U)^q) :
    J*op V = op V*J := by
  induction q generalizing V with
  | zero =>
    rw [pow_zero,Finset.mem_one] at v
    rw [v,map_one,mul_one,one_mul]
  | succ q ih =>
    rw [pow_succ] at v
    obtain ⟨X,x,Y,y,rfl⟩ := mem_mul.mp v
    rw [map_mul,← mul_assoc,ih x,mul_assoc,central_rel j y,mul_assoc]

variable [FiniteDimensional ℝ E] [Finite A]

theorem atom_word (a : Ready big i h s U J K) (d : Design law Q q t i h s U J K)
    {x : Mark E} (m : x ∈ law.atoms) :
    x.2 ∈ (relatives s U)^(2*q) := by
  have ne := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^574794)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨y,hy⟩ := ne
  have one : 1 ∈ relatives s U :=
    mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hy,hy⟩,inv_mul_cancel _⟩
  obtain ⟨len,w⟩ := mem_marks.mp (d.short m)
  exact pow_subset_pow_right one len w

theorem atom_central (a : Ready big i h s U J K) (d : Design law Q q t i h s U J K)
    {x : Mark E} (m : x ∈ law.atoms) :
    J*op x.2 = op x.2*J ∧ K*op x.2 = op x.2*K :=
  ⟨word_central a.left (atom_word a d m),word_central a.right (atom_word a d m)⟩

def DesignBlock (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (Rot E)) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E), Ready big i h s B J K ∧
      ∃ Q ν q, Design ν Q q t i h s B J K

theorem design_block (h : ReadyBlock t) : DesignBlock t := by
  obtain ⟨big,I,F,f,e₁,e₂,e₃,d,i,h,s,B,J,K,r⟩ := h
  exact ⟨big,I,F,f,e₁,e₂,e₃,d,i,h,s,B,J,K,r,design r⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First-order rotations obtained by the Cayley transform of a skew contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 1200000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

open ContinuousLinearMap
variable [FiniteDimensional ℝ E] {H D : E →L[ℝ] E} {s : ℝ}

structure Tangent (Q : Submodule ℝ E) (J K H : E →L[ℝ] E) : Prop where
  skew : adjoint H = -H
  bound : ‖H‖ ≤ 1
  left : J * H = H * J
  right : K * H = H * K
  kill : ∀ x ∈ Q, H x = 0

def shift (H : E →L[ℝ] E) (a : ℝ) := (1 : E →L[ℝ] E) + a • H

omit [FiniteDimensional ℝ E] in
theorem shift_apply (H : E →L[ℝ] E) (a : ℝ) (x : E) : shift H a x = x + a • H x := rfl

theorem Tangent.perp (h : Tangent Q J K H) (x : E) : ⟪x,H x⟫ = 0 := by
  have a := adjoint_inner_left H x x
  rw [h.skew,neg_apply,inner_neg_left,real_inner_comm] at a
  linarith

theorem Tangent.shift_norm (h : Tangent Q J K H) (a : ℝ) (x : E) :
    ‖shift H a x‖^2 = ‖x‖^2 + ‖a • H x‖^2 := by
  rw [shift_apply,norm_add_sq_real,real_inner_smul_right,h.perp]
  ring

theorem Tangent.lower (h : Tangent Q J K H) (a : ℝ) (x : E) : ‖x‖ ≤ ‖shift H a x‖ := by
  nlinarith [h.shift_norm a x,norm_nonneg (shift H a x),sq_nonneg ‖a • H x‖]

theorem Tangent.inj (h : Tangent Q J K H) (a : ℝ) : Function.Injective (shift H a) := by
  intro x y eq
  have g := h.lower a (x-y)
  rw [map_sub,eq,sub_self,norm_zero] at g
  exact sub_eq_zero.mp (norm_le_zero_iff.mp g)

def Tangent.equiv (h : Tangent Q J K H) (a : ℝ) :=
  LinearEquiv.ofInjectiveEndo (shift H a).toLinearMap (h.inj a)

def Tangent.cayley (h : Tangent Q J K H) (s : ℝ) : Rot E :=
  ⟨(h.equiv (-(s/2))).symm.trans (h.equiv (s/2)),by
    intro x
    obtain ⟨y,rfl⟩ := (h.equiv (-(s/2))).surjective x
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    change ‖shift H (s/2) y‖ = ‖shift H (-(s/2)) y‖
    have e : ‖shift H (s/2) y‖^2 = ‖shift H (-(s/2)) y‖^2 := by
      rw [h.shift_norm,h.shift_norm,neg_smul,norm_neg]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e⟩

theorem Tangent.cayley_apply (h : Tangent Q J K H) (s : ℝ) (y : E) :
    h.cayley s (shift H (-(s/2)) y) = shift H (s/2) y := by
  change h.equiv (s/2) ((h.equiv (-(s/2))).symm (h.equiv (-(s/2)) y)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem shift_comm (c : D*H = H*D) (a : ℝ) (x : E) :
    D (shift H a x) = shift H a (D x) := by
  have e : D (H x) = H (D x) := congrArg (fun T : E →L[ℝ] E => T x) c
  rw [shift_apply,map_add,map_smul,e,shift_apply]

theorem Tangent.cayley_comm (h : Tangent Q J K H) (s : ℝ) (c : D*H = H*D) :
    D * op (h.cayley s) = op (h.cayley s) * D := by
  ext x
  obtain ⟨y,hy⟩ := (h.equiv (-(s/2))).surjective x
  change shift H (-(s/2)) y = x at hy
  rw [← hy]
  change D (h.cayley s (shift H _ _)) = h.cayley s (D (shift H _ _))
  rw [h.cayley_apply,shift_comm c,shift_comm c,h.cayley_apply]

theorem Tangent.admissible (h : Tangent Q J K H) (s : ℝ) : Admissible Q J K (h.cayley s) := by
  refine ⟨h.cayley_comm s h.left,h.cayley_comm s h.right,?_⟩
  intro x hx
  simpa only [shift_apply,h.kill x hx,smul_zero,add_zero] using h.cayley_apply s x

theorem Tangent.contract (h : Tangent Q J K H) (x : E) : ‖H x‖ ≤ ‖x‖ :=
  (H.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h.bound)

theorem Tangent.remainder (h : Tangent Q J K H) (s : ℝ) :
    ‖op (h.cayley s) - 1 - s • H‖ ≤ s^2 := by
  apply opNorm_le_bound _ (sq_nonneg _)
  intro x
  obtain ⟨y,hy⟩ := (h.equiv (-(s/2))).surjective x
  change shift H (-(s/2)) y = x at hy
  have b := h.lower (-(s/2)) y
  rw [hy] at b
  have e : (op (h.cayley s) - 1 - s • H) x = (s^2/2) • H (H y) := by
    change h.cayley s x - x - s • H x = _
    rw [← hy,h.cayley_apply,shift_apply,shift_apply,map_add,map_smul]
    module
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul (by nlinarith [sq_nonneg s]) ((h.contract _).trans ((h.contract _).trans b))
    (norm_nonneg _) (sq_nonneg _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A dual norm for polynomials in real matrix coefficients. Multiplication adds degrees and multiplies costs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m n : ℕ} {C D δ : ℝ} {f g : Rot E → ℝ}

def OnProducts (m : ℕ) (δ : ℝ) (L : (Rot E → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ m → ∀ z w : I → E, (∀ i, ‖z i‖ ≤ 1) →
    (∀ i, ‖w i‖ ≤ 1) → |L (testProd z w)| ≤ δ

def PolyTest (m : ℕ) (C : ℝ) (f : Rot E → ℝ) : Prop :=
  ∀ (L : (Rot E → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ), 0 ≤ δ → OnProducts m δ L → |L f| ≤ C*δ

variable {L : (Rot E → ℝ) →ₗ[ℝ] ℝ}

theorem PolyTest.nonneg (p : PolyTest m C f) : 0 ≤ C := by
  have h := p 0 1 (by simp) (by intro I a b z w n r; simp)
  simpa using h

theorem PolyTest.weaken (p : PolyTest m C f) (h : m ≤ n) (k : C ≤ D) : PolyTest n D f := by
  intro L δ a b
  exact (p L δ a (fun t => b (t.trans h))).trans (mul_le_mul_of_nonneg_right k a)

theorem PolyTest.const (a : ℝ) (h : |a| ≤ C) : PolyTest m C (fun _ : Rot E => a) := by
  intro L δ d b
  have v := b (I := Empty) (by simp) (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  have w : |L (fun _ => 1)| ≤ δ := by unfold testProd at v; simpa using v
  rw [show (fun _ : Rot E => a) = a • (fun _ => (1:ℝ)) by ext; simp]
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul h w (abs_nonneg _) ((abs_nonneg _).trans h)

theorem PolyTest.coeff {z w : E} (a : ‖z‖ ≤ 1) (b : ‖w‖ ≤ 1) :
    PolyTest 1 1 (fun U => ⟪U z,w⟫) := by
  intro L δ _ h
  have e := h (I := Unit) (by simp) (fun _ => z) (fun _ => w)
    (fun _ => a) (fun _ => b)
  unfold testProd at e
  simpa using e

def testMul (L : (Rot E → ℝ) →ₗ[ℝ] ℝ) (g : Rot E → ℝ) : (Rot E → ℝ) →ₗ[ℝ] ℝ where
  toFun f := L (fun U => f U * g U)
  map_add' f f' := by
    rw [← map_add]
    simp only [Pi.add_apply,add_mul]
    rfl
  map_smul' a f := by
    rw [RingHom.id_apply,← map_smul]
    simp only [Pi.smul_apply,smul_mul_assoc]
    rfl

theorem OnProducts.mul {I : Type} [Fintype I] (h : OnProducts (m+n) δ L)
    (a : Fintype.card I ≤ n) (z w : I → E) (u : ∀ i, ‖z i‖ ≤ 1) (v : ∀ i, ‖w i‖ ≤ 1) :
    OnProducts m δ (testMul L (testProd z w)) := by
  intro A _ b x y r s
  have e := h (I := A ⊕ I) (by rw [Fintype.card_sum]; omega) (Sum.elim x z) (Sum.elim y w)
    (by rintro (i|i); exact r i; exact u i) (by rintro (i|i); exact s i; exact v i)
  unfold testProd at e
  simpa only [testMul,LinearMap.coe_mk,AddHom.coe_mk,testProd,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr] using e

theorem PolyTest.mul (p : PolyTest m C f) (q : PolyTest n D g) :
    PolyTest (m+n) (C*D) (fun U => f U * g U) := by
  intro L δ a b
  rw [mul_assoc]
  apply p (testMul L g) (D*δ) (mul_nonneg q.nonneg a)
  intro I _ h x y u v
  have z := q (testMul L (testProd x y)) δ a
    (OnProducts.mul (show OnProducts (n+m) δ L by rwa [add_comm]) h x y u v)
  change |L (fun U => testProd x y U * g U)| ≤ _
  simp_rw [mul_comm (testProd x y _)]
  exact z

theorem PolyTest.sub (p : PolyTest m C f) (q : PolyTest m D g) :
    PolyTest m (C+D) (fun U => f U - g U) := by
  intro L δ a b
  change |L (f-g)| ≤ _
  rw [map_sub,add_mul]
  exact (abs_sub _ _).trans (add_le_add (p L δ a b) (q L δ a b))

theorem PolyTest.scale (p : PolyTest m C f) (a : ℝ) :
    PolyTest m (|a| * C) (fun U => a*f U) := by
  intro L δ u v
  change |L (a • f)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p L δ u v) (abs_nonneg _)

theorem poly_sum {I : Type} (s : Finset I) {F : I → Rot E → ℝ} (p : ∀ i ∈ s, PolyTest m C (F i)) :
    PolyTest m (s.card*C) (fun U => ∑ i ∈ s, F i U) := by
  intro L δ a b
  rw [show (fun U => ∑ i ∈ s, F i U) = ∑ i ∈ s, F i by ext; simp, map_sum,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum fun i hi => p i hi L δ a b).trans_eq (by simp)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The real trace and the normalized real trace on continuous endomorphisms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dR (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : ℝ := finrank ℝ F

theorem dR_nonneg (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : 0 ≤ dR F :=
  Nat.cast_nonneg _

def realTr : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun X := LinearMap.trace ℝ E X.toLinearMap
  map_add' X Y := by
    rw [← map_add]
    rfl
  map_smul' a X := by
    rw [RingHom.id_apply,← map_smul]
    rfl

def tau : (E →L[ℝ] E) →ₗ[ℝ] ℝ := (dR E)⁻¹ • realTr

theorem tau_eq (X : E →L[ℝ] E) : tau X = (dR E)⁻¹ * realTr X := rfl

theorem realTr_comm (X Y : E →L[ℝ] E) : realTr (X*Y) = realTr (Y*X) :=
  LinearMap.trace_mul_comm ℝ X.toLinearMap Y.toLinearMap

theorem tau_comm (X Y : E →L[ℝ] E) : tau (X*Y) = tau (Y*X) := by
  rw [tau_eq,realTr_comm,tau_eq]

theorem realTr_basis {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E) (X : E →L[ℝ] E) :
    realTr X = ∑ i, ⟪X (b i),b i⟫ := by
  change LinearMap.trace ℝ E X.toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact sum_congr rfl fun i _ => real_inner_comm _ _

variable [FiniteDimensional ℝ E]

theorem dR_one [Nontrivial E] : 1 ≤ dR E := by
  unfold dR
  exact_mod_cast finrank_pos (R := ℝ) (M := E)

theorem dR_pos [Nontrivial E] : 0 < dR E := zero_lt_one.trans_le dR_one

theorem realTr_one : realTr (1 : E →L[ℝ] E) = dR E := LinearMap.trace_one ℝ E

theorem tau_one [Nontrivial E] : tau (1 : E →L[ℝ] E) = 1 := by
  rw [tau_eq,realTr_one,inv_mul_cancel₀ dR_pos.ne']

theorem realTr_bound (X : E →L[ℝ] E) : |realTr X| ≤ dR E * ‖X‖ := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis b]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin (finrank ℝ E)) : |⟪X (b i),b i⟫| ≤ ‖X‖ := by
    refine (inner_estimate _ (b.orthonormal.1 i).le).trans ((X.le_opNorm _).trans ?_)
    rw [b.orthonormal.1,mul_one]
  exact (sum_le_sum fun i _ => h i).trans_eq (by simp [dR])

theorem tau_bound (X : E →L[ℝ] E) : |tau X| ≤ ‖X‖ := by
  by_cases h : dR E = 0
  · simp [tau_eq,h]
  rw [tau_eq,abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E))]
  refine (mul_le_mul_of_nonneg_left (realTr_bound X) (inv_nonneg.mpr (dR_nonneg E))).trans ?_
  rw [← mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem tau_norm (X : E →L[ℝ] E) : ‖tau X‖ ≤ ‖X‖ := by
  rw [Real.norm_eq_abs]
  exact tau_bound _

theorem realTr_adj (X : E →L[ℝ] E) : realTr (adjoint X) = realTr X := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis b,realTr_basis b]
  apply sum_congr rfl
  intro i _
  rw [adjoint_inner_left,real_inner_comm]

theorem tau_adj (X : E →L[ℝ] E) : tau (adjoint X) = tau X := by
  rw [tau_eq,realTr_adj,tau_eq]

theorem realTr_rank (x y : E) : realTr (rankOne ℝ x y) = ⟪y,x⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis b,← b.sum_inner_mul_inner y x]
  apply sum_congr rfl
  intro i _
  rw [rankOne_apply,real_inner_smul_left,real_inner_comm x]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A local maximum along a chain of powers and the integral trace exponent it determines. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M B : ℕ} {f : ℕ → ℝ}

theorem local_maximum (big : 2 ≤ t) (mp : 0 < M)
    (start : 1 < f 1) (cap : ∀ i, f i ≤ (t:ℝ)^B) :
    ∃ k, 0 < k ∧ k ≤ M^B ∧ f 1 ≤ f k ∧
      ∀ j < M, f (k*(j+1)) ≤ (t:ℝ)*f k := by
  have tp : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  by_contra! bad
  have step (i : ℕ) (hi : i ≤ B) :
      ∃ k, 0 < k ∧ k ≤ M^i ∧ f 1 ≤ f k ∧ (t:ℝ)^i < f k := by
    induction i with
    | zero => exact ⟨1,by decide,by simp,le_rfl,by simpa using start⟩
    | succ i ih =>
      obtain ⟨k,p,l,v,u⟩ := ih (by omega)
      obtain ⟨j,hj,z⟩ := bad k p (l.trans (Nat.pow_le_pow_right mp (by omega))) v
      refine ⟨k*(j+1),by positivity,?_,?_,?_⟩
      · rw [pow_succ]
        exact Nat.mul_le_mul l hj
      · exact v.trans ((le_mul_of_one_le_left (by linarith) tp).trans z.le)
      · rw [pow_succ']
        exact (mul_lt_mul_of_pos_left u (by linarith)).trans z
  obtain ⟨k,_,_,_,lt⟩ := step B le_rfl
  exact lt.not_ge (cap k)

theorem choose_exponent {x : ℝ} (tp : 1 ≤ (t:ℝ)) {a b : ℕ}
    (bounds : a ≤ b) (lo : ((t:ℝ)^b)⁻¹ ≤ x) (hi : x ≤ ((t:ℝ)^a)⁻¹) :
    ∃ v, a ≤ v ∧ v ≤ b ∧ ((t:ℝ)^v)⁻¹ ≤ x ∧ x ≤ ((t:ℝ)^(v-1))⁻¹ := by
  let S := (Icc a b).filter (fun i => ((t:ℝ)^i)⁻¹ ≤ x)
  have n : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨bounds,le_rfl⟩,lo⟩⟩
  let v := S.min' n
  have h := mem_filter.mp (show v ∈ S from min'_mem _ _)
  obtain ⟨av,vb⟩ := mem_Icc.mp h.1
  refine ⟨v,av,vb,h.2,?_⟩
  rcases av.eq_or_lt with e|l
  · exact hi.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ tp (show v-1 ≤ a by omega)))
  by_contra! over
  have x : v-1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,over.le⟩
  have : v ≤ v-1 := min'_le _ _ x
  omega

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
