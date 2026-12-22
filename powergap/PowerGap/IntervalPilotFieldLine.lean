/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBalancedPieces
public import PowerGap.IntervalPilotPairSmallCost
public import PowerGap.IntervalPilotRegroupSlot
public import PowerGap.IntervalPilotResponse
public import PowerGap.IntervalPilotTierFit
public import PowerGap.IntervalPilotTransposeBlocks
public import PowerGap.PilotPrelude
public import PowerGap.Spectrum

/-! An insertion-space estimate at a variable order below the block dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

theorem tier_protected {t u : ℕ} (bound : u ≤ 9050) (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A purity is the squared norm of a second, shorter tensor. Projecting its two outside slots gives a bound with two copies of the error. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Coordinates of the reduced density and the two-sided projection estimate for a flat marginal. -/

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Sums of squared entries and the two Gram matrices of a real array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A weighted Cauchy inequality for mixed Gram matrices and monotonicity under diagonal contractions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One label for the sampled subspace and a separate label for each exceptional basis direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Orthogonal sign columns indexed by binary characters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

def walsh (f x : L → Bool) : ℝ := ∏ i, if f i then signAt x i else 1

omit [DecidableEq L] in
theorem walsh_abs (f x : L → Bool) : |walsh f x| = 1 := by
  unfold walsh
  rw [abs_prod]
  apply prod_eq_one
  intro i _
  simp only [signAt]
  split_ifs <;> norm_num

theorem walsh_mean (f g : L → Bool) :
    (univ.expect fun x : L → Bool => walsh f x * walsh g x) = diag f g := by
  by_cases h : f = g
  · subst g
    have m (x) : walsh f x * walsh f x = 1 := by
      rw [← sq,← sq_abs,walsh_abs,one_pow]
    simp [m]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let z := fun (j : L) (b : Bool) =>
    (if f j then (if b then (1:ℝ) else -1) else 1) *
    (if g j then (if b then (1:ℝ) else -1) else 1)
  have zi : univ.expect (z i) = 0 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    cases u : f i <;> cases w : g i <;> simp [u,w] at hi ⊢
  rw [diag,ite_eq_right h]
  simp only [walsh,← prod_mul_distrib]
  exact (mean_prod z).trans (prod_eq_zero (mem_univ i) zi)

omit [DecidableEq L] in
theorem walsh_bit (f x : L → Bool) (v : Bool) :
    (if decide (0 < (if v then (1:ℝ) else -1) * walsh f x) then (1:ℝ) else -1) =
      (if v then (1:ℝ) else -1) * walsh f x := by
  have w := walsh_abs f x
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp w with h|h <;> cases v <;> norm_num [h]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The repeated list has a deterministic block and the original random Gram matrix on the remaining coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool}

def tagged (f : D → L → Bool) (u : Table M D) : Table (M × (L → Bool)) D :=
  fun j => decide (0 < signAt u (j.1.1,j.2) * walsh (f j.2) j.1.2)

omit [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq L] in
theorem tagged_sign (f : D → L → Bool) (u : Table M D) (m : M) (w : L → Bool) (a : D) :
    signAt (tagged f u) ((m,w),a) = signAt u (m,a) * walsh (f a) w :=
  walsh_bit (f a) w (u (m,a))

omit [Fintype D] [DecidableEq D] in
theorem tagged_entry (f : D → L → Bool) (u : Table M D) (a b : D) :
    gram (tagged f u) a b = gram u a b * diag (f a) (f b) := by
  rw [← walsh_mean,Fintype.expect_eq_sum_div_card]
  unfold gram
  rw [Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul_sum,Fintype.sum_prod_type]
  simp only [tagged_sign,mul_mul_mul_comm (signAt u (_,a)) (walsh _ _)]

omit [Fintype D] in
theorem tagged_gram [Nonempty M] (h : GoodTag q f) (u : Table M D) (a b : D) :
    gram (tagged f u) a b = if a ∈ q ∧ b ∈ q then gram u a b else diag a b := by
  rw [tagged_entry]
  by_cases e : a=b
  · subst b; simp
  by_cases z : a ∈ q ∧ b ∈ q <;> simp [diag,h a b,z,e]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Covariance of the repeated lists vanishes whenever an exceptional coordinate is selected. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool} [Nonempty M] [DecidableEq M]

abbrev taggedRows (f : D → L → Bool) (u : I → Table M D) := fun i => tagged f (u i)

def gate (q : Finset D) (a : D) : ℝ := if a ∈ q then 1 else 0

def walshMask (q : Finset D) (s : Finset I) (x : I → D) := ∏ i ∈ s, gate q (x i)

theorem mean_tagged (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (x y : D) :
    (univ.expect fun u : Table M D => gram (tagged f u) x y) = diag x y := by
  simp only [tagged_gram h]
  by_cases r : x ∈ q ∧ y ∈ q <;> simp [r,mean_gram]

theorem mean_tagged_weight (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (p : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight (taggedRows f u) p) = diag p.1 p.2 := by
  unfold weight taggedRows
  rw [mean_prod (fun i v => gram (tagged f v) (p.1 i) (p.2 i))]
  simp only [mean_tagged M h,diag_prod]

theorem tagged_cov (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (a b c d : D) :
    (univ.expect fun u : Table M D => gram (tagged f u) a b * gram (tagged f u) c d) =
      gate q a * gate q b * (gate q c * gate q d) * cov M a b c d + diag a b * diag c d := by
  have k (x y : D) (z : ¬(x ∈ q ∧ y ∈ q)) : gate q x * gate q y = 0 := by
    unfold gate; split_ifs <;> simp_all
  by_cases s : a ∈ q ∧ b ∈ q
  · by_cases t : c ∈ q ∧ d ∈ q
    · simp [gate,s.1,s.2,t.1,t.2,tagged_gram h,cov]
    have p (u : Table M D) : gram (tagged f u) c d = diag c d := by rw [tagged_gram h,ite_eq_right t]
    simp only [k _ _ t,p,← expect_mul,mean_tagged M h,mul_zero,zero_mul,zero_add]
  have p (u : Table M D) : gram (tagged f u) a b = diag a b := by rw [tagged_gram h,ite_eq_right s]
  simp only [k _ _ s,p,← mul_expect,mean_tagged M h,zero_mul,zero_add]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The only purity terms required are those projected on both sides in every selected slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool} [Nonempty M] [DecidableEq M]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def screenedPiece (q : Finset D) (M : Type) [Fintype M] [DecidableEq M] (s : Finset I)
    (a b : (I → D) × (I → D)) :=
  (walshMask q s a.1 * walshMask q s a.2 * (walshMask q s b.1 * walshMask q s b.2)) * piece M s a b

theorem screened_cov (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (a b : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight (taggedRows f u) a * weight (taggedRows f u) b)
      - diag a.1 a.2 * diag b.1 b.2 =
        ∑ s ∈ univ.powerset.erase ∅, screenedPiece q M s a b := by
  simp only [weight,taggedRows,← prod_mul_distrib]
  rw [mean_prod (fun i (v : Table M D) =>
    gram (tagged f v) (a.1 i) (a.2 i) * gram (tagged f v) (b.1 i) (b.2 i))]
  simp only [tagged_cov M h]
  rw [prod_add, sum_erase_eq_sub (by simp)]
  simp only [screenedPiece,walshMask,piece,prod_mul_distrib,prod_empty,one_mul,mul_assoc,
    sdiff_empty,diag_prod]

def screened (q : Finset D) (s : Finset I) (v : (I → D) → E) (x : I → D) :=
  walshMask q s x • v x

theorem screened_quad (M : Type) [Fintype M] [DecidableEq M]
    (q : Finset D) (s : Finset I) (v : (I → D) → E) :
    quad (screenedPiece q M s) (pairs v) = quad (piece M s) (pairs (screened q s v)) := by
  simp only [quad,screenedPiece,pairs,screened,TensorProduct.inner_tmul,
    real_inner_smul_left,real_inner_smul_right]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem screened_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (h : GoodTag q f) (v : (I → D) → E) :
    (univ.expect fun u : I → Table M D => ‖sampled (taggedRows f u) v - raw v‖^2) ≤
      ∑ s ∈ univ.powerset.erase ∅, (2 / (Fintype.card M:ℝ))^s.card *
        purity (splitSet s D) (screened q s v) := by
  simp only [sampled,raw_mix]
  rw [mix_variance (fun u : I → Table M D => weight (taggedRows f u)) _ _
    (mean_tagged_weight M h)]
  simp_rw [screened_cov M h]
  rw [quad_sum _ (screenedPiece q M)]
  exact sum_le_sum fun s _ => (screened_quad _ _ _ _).trans_le (second_piece M _ _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Projected reduced purities in real coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

abbrev Vacant (s : Finset I) := {i // i ∉ s}

def layout (s : Finset I) (T : (I → D) → ℝ) (x : s → D) (y : Vacant s → D) : ℝ :=
  T ((splitSet s D).symm (x,y))

def mask (q : Finset D) (x : A → D) := ∏ i, gate q (x i)

def table (q : Finset D) (s : Finset I) (T : (I → D) → ℝ)
    (x : s → D) (y : Vacant s → D) := mask q x * layout s T x y

def pureCut (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) := mass (table q s T)

omit [Fintype D] in
theorem mask_abs (q : Finset D) (x : A → D) : |mask q x| ≤ 1 := by
  unfold mask
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
    unfold gate; split <;> norm_num)

omit [DecidableEq D] in
theorem area_layout (s : Finset I) (T : (I → D) → ℝ) :
    area (layout s T) = energy T := by
  rw [← gram_area]
  exact energy_equiv (splitSet s D).symm _ _ fun _ => rfl

theorem table_area (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    area (table q s T) ≤ energy T :=
  (scale_area (layout s T) (mask q) (mask_abs q)).trans_eq (area_layout _ _)

theorem cut_energy (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    pureCut q s T ≤ (energy T)^2 :=
  (mass_le (table q s T)).trans (pow_le_pow_left₀ (ap _) (table_area q s T) _)

theorem cut_small (q : Finset D) (s : Finset I) (h : energy T ≤ 1) :
    pureCut q s T ≤ 1 :=
  (cut_energy q s T).trans ((pow_le_pow_left₀ (ep _) h 2).trans_eq (one_pow 2))

theorem cut_nonneg (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    0 ≤ pureCut q s T := mp _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A basis in which the exceptional projection is a coordinate restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

def Aligned (b : OrthonormalBasis D ℝ E) (q : Finset D) (P : Submodule ℝ E) : Prop :=
  ∀ x, Pᗮ.starProjection (b x) = gate q x • b x

theorem align (P : Submodule ℝ E) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (q : Finset (Fin (finrank ℝ E))),
      Aligned b q P := by
  classical
  obtain ⟨b,v,h⟩ := exists_diagonal Pᗮ.starProjection_isSymmetric
  refine ⟨b,univ.filter (fun i => b i ∈ Pᗮ),fun x => ?_⟩
  simp only [gate,mem_filter,mem_univ,true_and]
  split
  next m => rw [one_smul,starProjection_eq_self_iff]; exact m
  next m =>
    rw [h.eval]
    have z : v x = 0 := by
      by_contra a
      have n : v x • b x ∈ Pᗮ := (h.eval x) ▸ Pᗮ.starProjection_apply_mem (b x)
      have u := Pᗮ.smul_mem (v x)⁻¹ n
      rw [inv_smul_smul₀ a] at u
      exact m u
    rw [z]

theorem Aligned.left (h : Aligned b q P) (x : D) (a : x ∈ q) : b x ∈ Pᗮ := by
  have u := h x
  rw [gate,ite_eq_left a,one_smul,starProjection_eq_self_iff] at u
  exact u

theorem Aligned.right (h : Aligned b q P) (x : D) (a : x ∉ q) : b x ∈ P := by
  have u := h x
  rw [gate,ite_eq_right a,zero_smul,starProjection_apply_eq_zero_iff,orthogonal_orthogonal] at u
  exact u

theorem Aligned.count (h : Aligned b q P) : qᶜ.card ≤ finrank ℝ P := by
  rw [← axis_rank b]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact h.right _ (mem_compl.mp x.prop)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Coordinate arrays of a tensor with any chosen slot distinguished. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

def entries (b : OrthonormalBasis D ℝ E) (i : I) (T : E ⊗[ℝ] Tail i D) (x : I → D) :=
  ⟪mat T (tails i D (splitAt i D x).2),b (x i)⟫

omit [DecidableEq D] in
theorem entries_energy (b : OrthonormalBasis D ℝ E) (i : I) (T : E ⊗[ℝ] Tail i D) :
    energy (entries b i T) = ‖T‖^2 := by
  rw [pair_norm (tails i D),energy,← (splitAt i D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  have g (a : D) (z : {j // j ≠ i} → D) : (splitAt i D).symm (a,z) i = a :=
    congrArg Prod.fst ((splitAt i D).apply_symm_apply (a,z))
  simp only [entries,g,Equiv.apply_symm_apply,b.sum_sq_inner_left]

omit [DecidableEq D] in
theorem entries_sub (b : OrthonormalBasis D ℝ E) (i : I)
    (T U : E ⊗[ℝ] Tail i D) (x : I → D) :
    entries b i (T-U) x = entries b i T x - entries b i U x := by
  rw [entries,map_sub,sub_apply,inner_sub_left]; rfl

omit [DecidableEq D] in
theorem entries_sum (b : OrthonormalBasis D ℝ E) (i : I) {A : Type} [Fintype A]
    (T : A → E ⊗[ℝ] Tail i D) (x : I → D) :
    entries b i (∑ a, T a) x = ∑ a, entries b i (T a) x := by
  simp only [entries,map_sum,sum_apply,sum_inner]

theorem masked_entry (h : Aligned b q P) (T : E ⊗[ℝ] Tail i D) (x : I → D) :
    entries b i (firstOp Pᗮ.starProjection T) x = gate q (x i)*entries b i T x := by
  have e (v : E) : ⟪Pᗮ.starProjection v,b (x i)⟫ = ⟪v,Pᗮ.starProjection (b (x i))⟫ :=
    Pᗮ.starProjection_isSymmetric _ _
  rw [entries,first_apply,e,h,real_inner_smul_right]; rfl

omit [DecidableEq D] in
theorem entries_focus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    (i : I) (T : F) (x : I → D) :
    entries b i (focusAt b c i T) x = ⟪T,c x⟫ := by
  rw [← (focusAt b c i).inner_map_map T _,focus_basis]
  rw [entries,mat_inner]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Real, complex and quaternionic lines, treated uniformly using four real spans. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

def fieldLine (J K : E →L[ℝ] E) (x : E) : Submodule ℝ E :=
  (ℝ ∙ x ⊔ ℝ ∙ J x) ⊔ (ℝ ∙ K x ⊔ ℝ ∙ J (K x))

theorem fieldLine_le :
    fieldLine J K x ≤ P ↔ x ∈ P ∧ J x ∈ P ∧ K x ∈ P ∧ J (K x) ∈ P := by
  simp only [fieldLine,sup_le_iff,span_singleton_le_iff_mem,and_assoc]

theorem fieldLine_self (J K : E →L[ℝ] E) (x : E) : x ∈ fieldLine J K x :=
  (fieldLine_le.mp le_rfl).1

theorem fieldLine_map (a : J*op V = op V*J) (b : K*op V = op V*K) (x : E) :
    ∀ y ∈ fieldLine J K x, V y ∈ fieldLine J K (V x) := by
  have j (w : E) : V (J w) = J (V w) := DFunLike.congr_fun a.symm w
  have k (w : E) : V (K w) = K (V w) := DFunLike.congr_fun b.symm w
  change fieldLine J K x ≤ (fieldLine J K (V x)).comap V.toLinearEquiv.toLinearMap
  rw [fieldLine_le]
  change V x ∈ fieldLine J K (V x) ∧ V (J x) ∈ fieldLine J K (V x) ∧ V (K x) ∈ fieldLine J K (V x) ∧ V (J (K x)) ∈ fieldLine J K (V x)
  simp only [j,k]
  exact fieldLine_le.mp le_rfl

variable [FiniteDimensional ℝ E]

theorem add_rank_bound (P Q : Submodule ℝ E) :
    finrank ℝ (P ⊔ Q : Submodule ℝ E) ≤ finrank ℝ P + finrank ℝ Q := by
  have := finrank_sup_add_finrank_inf_eq P Q
  omega

theorem line_rank_le (J K : E →L[ℝ] E) (x : E) :
    finrank ℝ (fieldLine J K x) ≤ 4 := by
  have one (v : E) : finrank ℝ (ℝ ∙ v : Submodule ℝ E) ≤ 1 := by
    by_cases z : v = 0
    · subst v; rw [span_singleton_eq_bot.mpr rfl,finrank_bot]; decide
    exact (finrank_span_singleton z).le
  have two (a b : E) : finrank ℝ (ℝ ∙ a ⊔ ℝ ∙ b : Submodule ℝ E) ≤ 2 :=
    (add_rank_bound _ _).trans (Nat.add_le_add (one a) (one b))
  exact (add_rank_bound _ _).trans (Nat.add_le_add (two _ _) (two _ _))

theorem field_skew (s : ScalarList J K) : adjoint J = -J ∧ adjoint K = -K ∧
    adjoint (J*K) = -(J*K) ∧ K*J = -(J*K) := by
  rcases s with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,a⟩
  · simp
  · simp [j.skew]
  exact ⟨j.skew,k.skew,(j.pair k (by rw [a,neg_neg])).skew,a⟩

theorem field_square (s : ScalarList J K) :
    (∀ w ∈ P, J (J w) ∈ P) ∧ (∀ w ∈ P, K (K w) ∈ P) := by
  have h {L : E →L[ℝ] E} (l : Imaginary L) (w : E) (v : w ∈ P) :
      L (L w) ∈ P := by
    change (L*L) w ∈ P
    rw [l.square]; exact P.neg_mem v
  rcases s with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,_⟩
  · simp
  · exact ⟨h j,fun _ _ => P.zero_mem⟩
  exact ⟨h j,h k⟩

theorem field_stable (s : ScalarList J K) (x : E) :
    (∀ v ∈ fieldLine J K x, J v ∈ fieldLine J K x) ∧
      (∀ v ∈ fieldLine J K x, K v ∈ fieldLine J K x) := by
  let L := fieldLine J K x
  obtain ⟨b,h,j,k⟩ := (fieldLine_le (J := J) (K := K) (x := x) (P := L)).mp le_rfl
  obtain ⟨c,d⟩ := field_square (P := L) s
  have u : L ≤ L.comap J.toLinearMap := fieldLine_le.mpr ⟨h,c x b,k,c (K x) j⟩
  have flip (y : E) : K (J y) = -J (K y) :=
    DFunLike.congr_fun (field_skew s).2.2.2 y
  have v : L ≤ L.comap K.toLinearMap := by
    refine fieldLine_le.mpr ⟨j,?_,d x b,?_⟩
    · change K (J x) ∈ L
      rw [flip]
      exact L.neg_mem k
    change K (J (K x)) ∈ L
    rw [flip]
    exact L.neg_mem (u (d x b))
  exact ⟨fun _ a => u a,fun _ a => v a⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
