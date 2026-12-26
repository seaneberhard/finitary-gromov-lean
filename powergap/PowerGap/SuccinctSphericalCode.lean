/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctConjugateMoments
public import PowerGap.SuccinctDiscReturnStart
public import PowerGap.SuccinctJoinedRule
public import PowerGap.SuccinctRankUpgrade
public import PowerGap.SuccinctScreenRow
public import PowerGap.SuccinctShieldedRule

/-! The projected trace recurrence has a second moment bound independent of the exceptional rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E] {c : ℝ}

theorem joined_loop_square (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c ≤ dR E) :
    law.mean (fun U => (loopSum (screen P (units4 J K)) B X (spun Z U) k)^2) ≤
      1024*(k+1:ℝ)^2*(squareRank 0 (dR E)+c⁻¹)*(dR E)⁻¹ := by
  let e := stdOrthonormalBasis ℝ E
  have q := zero_lt_one.trans_le cp
  have l := joined_collected e big dim a s p x z y small q fit
  have u := square_comparison
    (fun U => screened_diff e p.bound (units4_bound s) y x (spun_small z U) k) l
  exact u.trans (collected_budget dR_pos le_rfl q (collected_stride big dim q fit) k)

theorem joined_expectation {c : ℝ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*L+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 1 ≤ c) (fit : c ≤ dR E) :
    law.mean (sumErrors L (screen P (units4 J K)) X Z) ≤
      2*(4*(L*(1024*(L:ℝ)^2*(squareRank 0 (dR E)+c⁻¹)*(dR E)⁻¹))) := by
  have cp' := zero_lt_one.trans_le cp
  have aux (m : ℕ) (i : Fin 4) (k : ℕ) (u : k ∈ range L) :
      law.mean (fun U => (coordinateError (screen P (units4 J K)) X Z U m i k)^2) ≤
        1024*(L:ℝ)^2*(squareRank 0 (dR E)+c⁻¹)*(dR E)⁻¹ := by
    have l := mem_range.mp u
    have r := mul_small ((adjoint.norm_map _).le.trans (screen_bound p.bound (units4_bound s) i)) (pow_small x (m+1))
    refine (joined_loop_square (k := k) big dim a s p x z r (by omega) cp fit).trans ?_
    have h := squareRank_nonneg (r := 0) (dR_nonneg E)
    have b := dR_nonneg E
    gcongr
    exact_mod_cast l
  unfold sumErrors
  simp_rw [expect_sum,weighted_mean,expect_sum]
  apply rowWeight_bound
  · have := squareRank_nonneg (r := 0) (dR_nonneg E)
    have := dR_nonneg E
    positivity
  intro m
  refine (sum_le_sum fun i _ =>
    sum_le_sum fun k hk => aux m i k hk).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]

theorem joined_scaled {i h l u : ℕ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*t^h+17 ≤ momentOrder t (finrank ℝ E))
    (hi : power t i ≤ dR E) (fit : power t u ≤ dR E)
    (lo : squareRank 0 (dR E) ≤ (power t u)⁻¹)
    (room : h*4+l*2 < i+u) :
    law.mean (scaledErrors t h l (screen P (units4 J K)) X Z) ≤ 1/2 := by
  unfold scaledErrors
  rw [weighted_mean]
  refine le_trans ?_ (discounted_cost big hi lo room)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (power_pos big _).le)
  unfold bothErrors
  rw [Law.mean_add,rev,two_mul]
  exact add_le_add (joined_expectation big dim a s p x z small (power_one big _) fit)
    (joined_expectation big dim a s p z x small (power_one big _) fit)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Use the ordinary unprojected test at degree one and the rank-independent estimate on the long rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E]

theorem sample_floor {n : ℕ} (big : 6000001 ≤ t) (rk : t^2114046 ≤ n) :
    power t (2*powerLength t n+40) ≤ (n:ℝ) := by
  have nh := Nat.le_log_of_pow_le (by omega : 1 < t) rk
  have ne : n ≠ 0 := ((pow_pos (by omega : 0 < t) _).trans_le rk).ne'
  refine (power_mono big ?_).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t ne))
  unfold powerLength
  omega

theorem shielded_joint (big : 6000001 ≤ t) {τ : ℕ}
    (cut : τ ≤ 735000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E)
    (dim : finrank ℝ E ≤ t^3000001) (rk : t^2114046 ≤ finrank ℝ E)
    (q : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    {P : E →L[ℝ] E} (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) :
    ∃ u ∈ law.atoms,
      GoodTrace 1 (power t τ)⁻¹ (units4 J K) X Z u.2 ∧
      GoodTrace (t^(powerLength t (finrank ℝ E)+6)) (power t 2)⁻¹ (screen P (units4 J K)) X Z u.2 ∧
      GoodTrace (t^(powerLength t (finrank ℝ E)+6)) (power t 2)⁻¹ (screen P (units4 J K)) Z X u.2⁻¹ := by
  have rs := splitSize_lo t (finrank ℝ E)
  have c : dR Q ≤ power t (splitSize t (finrank ℝ E)) := by unfold power dR; exact_mod_cast q
  let n := powerLength t (finrank ℝ E)
  have ord : power t (2*n+40) ≤ dR E := sample_floor big rk
  have fit : power t (2*n+20) ≤ dR E := (power_mono big (by omega)).trans ord
  have d : power t (((splitSize t (finrank ℝ E))+10)+τ) ≤ dR E := Nat.cast_le.mpr ok
  have f := rank_allowance (s := ((splitSize t (finrank ℝ E))-9)-τ) big d c (dR_nonneg Q) (by omega)
  have low := rank_discount (s := 2*n+20) (j := 0) (r := 0) big ord (power_pos big _).le le_rfl (by omega)
  have l : 10*t^0+17 ≤ momentOrder t (finrank ℝ E) := by
    rw [pow_zero]
    exact le_trans (by omega : 10*1+17 ≤ t) ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _))
  have first := relaxed_errors (l := τ) big dim a rev s x z l d f (by omega)
  have all := joined_scaled (l := 2) big dim a rev s p x z (test_orders big (finrank ℝ E)) ord fit low (by unfold n; omega)
  obtain ⟨u,hu,k,m⟩ := one_atom_pair (fun _ => scaledErrors_nonneg big _ _)
    (fun _ => scaledErrors_nonneg big _ _) first all
  exact ⟨u,hu,by simpa only [pow_zero] using (read_errors big k).1,read_errors big m⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The deterministic linear loss need only be paid on a shorter prefix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem prefix_cost {d : ℕ} (big : 6000001 ≤ t) (rank : t^2114046 ≤ d) :
    4000*power t (Disc.prefixDegree (powerLength t d)+40)*power t (splitSize t d) ≤ (d:ℝ) := by
  rw [mul_assoc,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 2114046).trans_le rank
  obtain ⟨r₁,r₂⟩ := rank_lines h
  exact (power_gain big (by unfold Disc.prefixDegree powerLength; omega :
      Disc.prefixDegree (powerLength t d)+40+(splitSize t d) < Nat.log t d)
    (by norm_num)).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))

omit [FiniteDimensional ℝ E] in
theorem screen_budget (big : 6000001 ≤ t) (rk : t^2114046 ≤ finrank ℝ E)
    (q : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))) :
    let f := 4*dR Q*(dR E)⁻¹
    0 ≤ f ∧ (↑(t^(Disc.prefixDegree (powerLength t (finrank ℝ E))):ℕ):ℝ)*f ≤ 1 ∧
      (power t 2)⁻¹ + 96*((↑(t^(Disc.prefixDegree (powerLength t (finrank ℝ E))):ℕ):ℝ)*f) ≤ (power t 1)⁻¹ := by
  intro f
  have b : power t 2114046 ≤ dR E := by unfold power dR; exact_mod_cast rk
  have c : dR Q ≤ power t (splitSize t (finrank ℝ E)) := by unfold power dR; exact_mod_cast q
  have dp := (power_pos big _).trans_le b
  have rp := dR_nonneg Q
  have u : power t (Disc.prefixDegree (powerLength t (finrank ℝ E)))*f ≤ (power t 2)⁻¹ := by
    unfold f
    rw [← mul_assoc,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ dp (power_pos big _),one_mul,mul_left_comm _ (4:ℝ),mul_assoc]
    apply le_trans _ (prefix_cost big rk)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left c (power_pos big _).le) (power_pos big _).le)
        (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [power_mul,power_mul,mul_assoc (4000:ℝ),power_mul]
    exact mul_le_mul (by norm_num) (power_mono big (by omega)) (power_pos big _).le (by norm_num)
  refine ⟨by unfold f; positivity,u.trans (inv_le_one_of_one_le₀ (power_one big _)),?_⟩
  have z : 97*(power t 2)⁻¹ ≤ (power t 1)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
    exact power_gain big (by decide) (by norm_num)
  change _ + 96*(power t (Disc.prefixDegree (powerLength t (finrank ℝ E)))*f) ≤ _
  linarith only [u,z]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Read both prefixes from one sample, retaining a finer first-moment estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E]
  {A₀ : Type} [Finite A₀] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
  {s : Finset A₀} {T : A₀ → Rot E}

theorem Design.shielded (a : Ready big i h s T J K) (d : Design law Q q t i h s T J K)
    {τ : ℕ} (cut : τ ≤ 735000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (cx : Commute J X) (cz : Commute J Z) :
    ∃ U ∈ (relatives s T)^(2*q), Commute J (op U) ∧
      Meets 1 (2*(power t τ)⁻¹) (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) ∧
      Disc.Certified (t^((powerLength t (finrank ℝ E))+6)) (t^(powerLength t (finrank ℝ E)))
        (t^(Disc.prefixDegree (powerLength t (finrank ℝ E))))
        (t^(Disc.excessDegree t (finrank ℝ E) (powerLength t (finrank ℝ E)))) (2*(power t 1)⁻¹)
        (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) := by
  obtain ⟨P,p⟩ := shield Q (units4 J K)
  obtain ⟨u,hu,k,l,r⟩ := shielded_joint big cut ok a.dim a.rank d.rank d.moments d.sym a.units p x z
  have c : Commute J (op u.2) := (atom_central a d hu).1
  have j := scalar_skew (scalar_cases a.units).1
  have y := commute_spun c j cz
  obtain ⟨ep,cost,fee⟩ := screen_budget big a.rank d.rank
  have window := Disc.window_powers (m := powerLength t (finrank ℝ E)) big
    (by have := powerLength_lo t (finrank ℝ E); omega)
    (by have := powerLength_hi t (finrank ℝ E); omega) ep cost
  have small : 2*(power t 1)⁻¹ ≤ 1/1000 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos big _) (by norm_num : (0:ℝ) < 1000)]
    linarith only [power_big big 1 (by decide)]
  have save : t^2920000 ≤ finrank ℝ E →
      (↑(t^350000:ℕ):ℝ)*(4*dR Q*(dR E)⁻¹) ≤ 1 := by
    intro dim
    have rank : finrank ℝ Q ≤ t^2560000 := d.rank.trans
      (Nat.pow_le_pow_right (by omega) ((splitSize_hi _ _).trans (by decide)))
    exact Disc.direct_excess_rank big dim rank
  have ex := window.rank_excess big ((powerLength_hi _ _).trans (by decide)) ep save
  exact ⟨u.2,atom_word a d hu,c,k.meets a.units cx y,
    Disc.certify window p.bound p.trace ep a.units x z cx cz c l r (Disc.within_tol big) cost fee small ex⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The word length of one step is twice the input length plus four times the design length parameter. No simultaneous choice across different words is required. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 25000000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def CanSquare (D : Finset (Rot E)) (J : E →L[ℝ] E) (q t l : ℕ) (ε : ℝ) : Prop :=
  ∀ (n : ℕ) ⦃V⦄, V ∈ D^n → ∃ W ∈ D^(2*n+4*q), SquaresBias (t^l) ε J V W ∧ (TwoTraces J V → Disc.AtLevel t l W)

omit [FiniteDimensional ℝ E] in
theorem word_inv (sym : D⁻¹ = D) (v : V ∈ D^n) : V⁻¹ ∈ D^n := by
  have p : V⁻¹ ∈ (D^n)⁻¹ := mem_inv.mpr ⟨V,v,rfl⟩
  rwa [← inv_pow,sym] at p

omit [FiniteDimensional ℝ E] in
theorem word_commutator (sym : D⁻¹ = D) (v : V ∈ D^n) (u : U ∈ D^(2*q)) :
    ⁅V,U⁆ ∈ D^(2*n+4*q) := by
  rw [commutatorElement_def,show 2*n+4*q = n+2*q+n+2*q by omega,pow_add,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (mul_mem_mul v u) (word_inv sym v)) (word_inv sym u)

omit [FiniteDimensional ℝ E] in
theorem sample_error (big : 6000001 ≤ t) : 2*(power t 1)⁻¹ ≤ 1/1000 := by
  rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos big _) (by norm_num : (0:ℝ) < 1000)]
  linarith only [power_big big 1 (by decide)]

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

theorem Ready.has_one (p : Ready big i h a R J K) : 1 ∈ relatives a R := by
  obtain ⟨y,hy⟩ := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^4228094)).trans_le
    (p.size.trans (cost_le_card _ _ _)))
  exact mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hy,hy⟩,inv_mul_cancel _⟩

theorem Ready.nontrivial (p : Ready big i h a R J K) : Nontrivial E :=
  finrank_pos_iff.mp ((pow_pos (by omega : 0 < t) _).trans_le p.rank)

theorem Design.commutator (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    {τ : ℕ} (cut : τ ≤ 735000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E)
    (v : V ∈ (relatives a R)^n) :
    ∃ U ∈ (relatives a R)^(2*q), SquaresBias (t^(powerLength t (finrank ℝ E))) (2*(power t τ)⁻¹) J V ⁅V,U⁆ ∧
      (TwoTraces J V → Disc.AtLevel t (powerLength t (finrank ℝ E)) ⁅V,U⁆) := by
  let := Ready.nontrivial p
  have j := scalar_skew (scalar_cases p.units).1
  have x : Commute J (op V) := word_central p.left v
  have z := commute_adj x j
  obtain ⟨U,hu,c,g,f⟩ := d.shielded p cut ok (norm_op V) (show ‖adjoint (op V)‖ ≤ 1 by
    rw [adj_op_inv]; exact norm_op _) x z
  have l : 2 ≤ t^(Disc.prefixDegree (powerLength t (finrank ℝ E))) := le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by unfold Disc.prefixDegree; omega) _)
  have tail := local_commutator_step p.units c l (sample_error big) f.early f.reverse
  have h := commutator_first p.units c (le_refl 1) g
  exact ⟨U,hu,⟨h,tail.second,fun v => (f.commutator p.units c v).1⟩,f.commutator p.units c⟩

theorem Design.can_square (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    {τ : ℕ} (cut : τ ≤ 735000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E) :
    CanSquare (relatives a R) J q t (powerLength t (finrank ℝ E)) (2*(power t τ)⁻¹) := by
  intro n V v
  obtain ⟨U,hu,u⟩ := d.commutator p cut ok v
  exact ⟨_,word_commutator (relatives_inv _ _) v hu,u⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The deficit from one grows geometrically until the first moment drops below one percent. The last squaring and mixed product retain a polynomial bias. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t i j k : ℕ} {x y c : ℝ}

abbrev invPower (t i : ℕ) : ℝ := (power t i)⁻¹

theorem invPower_pos (big : 6000001 ≤ t) (i : ℕ) : 0 < invPower t i :=
  inv_pos.mpr (power_pos big i)

theorem invPower_gain (big : 6000001 ≤ t) (lt : i < j) {c : ℝ} (l : c ≤ 6000001) :
    c * invPower t j ≤ invPower t i := by
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
  exact power_gain big lt l

theorem invPower_mono (big : 6000001 ≤ t) (lt : i ≤ j) :
    invPower t j ≤ invPower t i :=
  (inv_le_inv₀ (power_pos big _) (power_pos big _)).mpr (power_mono big lt)

theorem invPower_mul (t i j : ℕ) : invPower t i * invPower t j = invPower t (i+j) := by
  rw [invPower,invPower,invPower,← mul_inv,power_mul]

theorem invPower_tiny (big : 6000001 ≤ t) (lt : 1 ≤ i) :
    invPower t i ≤ 1/6000001 := by
  rw [invPower,one_div]
  exact (inv_le_inv₀ (power_pos big _) (by norm_num)).mpr (power_big big _ lt)

theorem keep_bias {k : ℕ} (big : 6000001 ≤ t) (b : invPower t i ≤ x)
    (j₁ : i+i < j) (j₂ : j ≤ k) :
    invPower t j ≤ x^2 - 2*invPower t k := by
  have g := invPower_gain big j₁ (by norm_num : (3:ℝ) ≤ 6000001)
  rw [← invPower_mul,← sq] at g
  linarith only [g,invPower_mono big j₂,pow_le_pow_left₀ (invPower_pos big _).le b 2]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A logarithmic number of commutators suffices. Iterating the exact length map keeps the cost polynomial in t relative to the design length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t i j k : ℕ} {x y c : ℝ}

theorem length_twice {q m n k : ℕ} (a : m+4*q ≤ 2^k*(n+4*q)) :
    2*m+4*q+4*q ≤ 2^(k+1)*(n+4*q) := by
  rw [pow_succ',mul_assoc]
  omega

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Implement the asymmetric moment estimate using the same finite design for each pair of input words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 25000000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def CanMix (D : Finset (Rot E)) (J : E →L[ℝ] E) (q t l : ℕ) (ε : ℝ) : Prop :=
  ∀ (n m : ℕ) ⦃V W⦄, V ∈ D^n → W ∈ D^m → bias J V ≤ 1/100 → TwoTraces J W →
    ∃ Z ∈ D^(n+m+4*q), ‖ctau J (op Z) - ctau J (op W) * ctau J (op V)‖ ≤ ε ∧ Disc.AtLevel t l Z

omit [FiniteDimensional ℝ E] in
theorem word_mixed (sym : D⁻¹ = D) (v : V ∈ D^n) (w : W ∈ D^m) (u : U ∈ D^(2*q)) :
    V*U*W*U⁻¹ ∈ D^(n+m+4*q) := by
  rw [show n+m+4*q = n+2*q+m+2*q by omega,pow_add,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (mul_mem_mul v u) w) (word_inv sym u)

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

theorem Design.can_mix (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    {τ : ℕ} (cut : τ ≤ 735000) (ok : t^(((splitSize t (finrank ℝ E))+10)+τ) ≤ finrank ℝ E) :
    CanMix (relatives a R) J q t (powerLength t (finrank ℝ E)) (2*(power t τ)⁻¹) := by
  let := Ready.nontrivial p
  intro n m V W v w b e
  have x : Commute J (op V) := word_central p.left v
  have z : Commute J (op W) := word_central p.left w
  obtain ⟨U,hu,c,g,f⟩ := d.shielded p cut ok (norm_op V) (norm_op W) x z
  have first : Meets 1 (2*(power t τ)⁻¹) (mixGrid J V W U) (flipGrid J V W U) := g
  have h := first.first (mix_start p.units b W U).1 (le_refl 1)
  rw [mix_row,traces_first,flip_col p.units c,traces_first,mixGrid,moments_base,pow_one] at h
  exact ⟨_,word_mixed (relatives_inv _ _) v w hu,h,f.mixed p.units c b e⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A real lower bound for the first trace survives to the third power in the mixed product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 25000000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

variable {U₀ : Rot E}

omit [DecidableEq (Rot E)] in
theorem real_product (v : bias J V ≤ 1/100) (a : SquaresBias L ε J V U)
    (e : ‖ctau J (op W) - ctau J (op U) * ctau J (op V)‖ ≤ ε) :
    (bias J V)^2 * tau (op V) - 2*ε ≤ tau (op W) := by
  let c : ℂ := (↑((bias J V)^2:ℝ))
  have x : ‖(ctau J (op U) - c)*ctau J (op V)‖ ≤ ε := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v.trans (by norm_num))).trans a.first
  have z := (norm_sub_le_norm_sub_add_norm_sub (ctau J (op W)) (ctau J (op U)*ctau J (op V))
      (c*ctau J (op V)))
  rw [← sub_mul] at z
  have p := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    (z.trans (add_le_add e x)))
  unfold c at p
  rw [Complex.sub_re,Complex.re_ofReal_mul,ctau_re,ctau_re] at p
  linarith only [p]

omit [DecidableEq (Rot E)] in
theorem real_third (big : 6000001 ≤ t) {i j k : ℕ}
    (v : invPower t i ≤ tau (op V)) (b : bias J V ≤ 1/100)
    (a : SquaresBias L (2*invPower t k) J V U)
    (e : ‖ctau J (op W) - ctau J (op U) * ctau J (op V)‖ ≤ 2*invPower t k)
    (p : i+i+i < j) (z : j ≤ k) : invPower t j ≤ tau (op W) := by
  have l := invPower_gain big p (by norm_num : (5:ℝ) ≤ 6000001)
  rw [← invPower_mul,← invPower_mul,← sq] at l
  have q := mul_le_mul (pow_le_pow_left₀ (invPower_pos big _).le (v.trans (real_le_bias J _)) 2)
    v (invPower_pos big _).le (sq_nonneg _)
  linarith only [q,real_product b a e,l,invPower_mono big z]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A word with positive real trace and a small sum of absolute power traces, starting from a single relative letter in the prescribed bias range. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 25000000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def BiasedWord (t L : ℕ) (_J : E →L[ℝ] E) (W : Rot E) : Prop :=
  invPower t 623124 ≤ tau (op W) ∧ Disc.AtLevel t L W

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An elementary slab translation gives the needed lower bound for small caps, without a formula for spherical volume. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

def capRadius (a : ℝ) := 1+4*a^2

def traceCap (a : ℝ) (u : E) : Set E :=
  Metric.ball (0:E) (capRadius a) ∩ {z | a ≤ ⟪z,u⟫}

theorem cap_radius_ge (a : ℝ) : 1 ≤ capRadius a := by
  unfold capRadius
  linarith only [sq_nonneg a]

theorem unit_cap (p : 0 ≤ a) (x : ‖u‖ = 1) :
    Metric.ball (0:E) 1 ⊆ (traceCap a u ∪ traceCap a (-u)) ∪
      ((fun z => z + (2*a) • u) ⁻¹' traceCap a u) := by
  intro z hz
  have inside := Metric.ball_subset_ball (cap_radius_ge a) hz
  by_cases h : a ≤ ⟪z,u⟫
  · exact Or.inl (Or.inl ⟨inside,h⟩)
  by_cases g : a ≤ ⟪z,-u⟫
  · exact Or.inl (Or.inr ⟨inside,g⟩)
  rw [inner_neg_right] at g
  refine Or.inr ⟨?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right]
    rw [Metric.mem_ball,dist_zero_right] at hz
    apply lt_of_pow_lt_pow_left₀ 2 (zero_le_one.trans (cap_radius_ge a))
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,x,
      mul_one,sq_abs,capRadius]
    have b := mul_le_mul_of_nonneg_left (le_of_not_ge h) p
    nlinarith [norm_nonneg z,sq_nonneg (a^2)]
  change a ≤ ⟪z + (2*a) • u,u⟫
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,x]
  linarith

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_traceCap (a : ℝ) (u : E) : MeasurableSet (traceCap a u) :=
  measurableSet_ball.inter (measurableSet_le measurable_const
    (continuous_id.inner continuous_const).measurable)

variable [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
theorem cap_finite (a : ℝ) (u : E) : μ (traceCap a u) ≠ ⊤ :=
  ne_of_lt ((measure_mono (Set.inter_subset_left (s := Metric.ball (0:E) (capRadius a))
    (t := {z | a ≤ ⟪z,u⟫}))).trans_lt measure_ball_lt_top)

theorem cap_lower (p : 0 ≤ a) (x : ‖u‖ = 1) :
    μ.real (Metric.ball (0:E) 1) ≤ (μ.real (traceCap a u) + μ.real (traceCap a (-u))) +
      μ.real (traceCap a u) := by
  have fr : μ ((fun z => z + (2*a) • u) ⁻¹' traceCap a u) ≠ ⊤ := by
    rw [measure_preimage_add_right]; exact cap_finite _ _ _
  have m := measureReal_mono (μ := μ) (unit_cap p x)
    (measure_union_ne_top (measure_union_ne_top (cap_finite _ _ _) (cap_finite _ _ _)) fr)
  have e := m.trans (measureReal_union_le _ _)
  rw [Measure.real_def _ (_ ⁻¹' _),measure_preimage_add_right] at e
  exact e.trans (add_le_add_left (measureReal_union_le _ _) _)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The number of small caps meeting a fixed point is bounded by summing their centers. Only a one-sided assumption on inner products is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

def SmallAngles (s : Finset I) (f : I → E) (θ : ℝ) : Prop :=
  (∀ i ∈ s, ‖f i‖ = 1) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i,f j⟫ ≤ θ

theorem SmallAngles.restrict (h : SmallAngles s f θ) {r : Finset I} (sub : r ⊆ s) :
    SmallAngles r f θ :=
  ⟨fun i hi => h.1 i (sub hi),fun i hi j hj => h.2 i (sub hi) j (sub hj)⟩

theorem SmallAngles.neg (h : SmallAngles s f θ) :
    SmallAngles s (fun i => -f i) θ := by
  refine ⟨fun i hi => by rw [norm_neg,h.1 i hi],?_⟩
  intro i hi j hj ne
  rw [inner_neg_left,inner_neg_right,neg_neg]
  exact h.2 i hi j hj ne

theorem SmallAngles.total (h : SmallAngles s f θ) (p : 0 ≤ θ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card:ℝ) * (1+(s.card:ℝ)*θ) := by
  classical
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine le_trans ?_ (show (∑ _ ∈ s, (1+(s.card:ℝ)*θ)) = _ by
    rw [sum_const,nsmul_eq_mul]).le
  apply sum_le_sum
  intro i hi
  rw [inner_sum]
  calc
    _ ≤ ∑ j ∈ s, ((if i = j then (1:ℝ) else 0) + θ) := by
      refine sum_le_sum fun j hj => ?_
      split
      · next e => rw [← e,real_inner_self_eq_norm_sq,h.1 i hi,one_pow]; linarith
      next ne => rw [zero_add]; exact h.2 i hi j hj ne
    _ = _ := by rw [sum_add_distrib,sum_ite_eq,ite_eq_left hi,sum_const,nsmul_eq_mul]

theorem SmallAngles.overlap (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ)
    (w : ∀ i ∈ s, z ∈ traceCap a (f i)) : (s.card:ℝ) ≤ θ⁻¹ := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [inv_nonneg.mpr p.le]
  have n : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ne
  obtain ⟨i,hi⟩ := ne
  have l := (w i hi).1
  rw [Metric.mem_ball,dist_zero_right,capRadius,b] at l
  have m : ‖z‖ ≤ 2 := by linarith only [l,e]
  have k : (s.card:ℝ)*a ≤ 2*‖∑ j ∈ s, f j‖ := by
    have j := norm_inner_le_norm (𝕜 := ℝ) z (∑ i ∈ s, f i)
    rw [Real.norm_eq_abs] at j
    refine le_trans ?_ (((le_abs_self _).trans j).trans
      (mul_le_mul_of_nonneg_right m (norm_nonneg _)))
    rw [inner_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (w i hi).2
  have y := pow_le_pow_left₀ (mul_nonneg n.le r) k 2
  rw [mul_pow,mul_pow,b] at y
  rw [← one_div,le_div_iff₀ p]
  apply le_of_mul_le_mul_left _ n
  linarith only [y,h.total p.le,n]

theorem SmallAngles.indicator (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ) (z : E) :
    ∑ i ∈ s, (traceCap a (f i)).indicator (1 : E → ℝ) z ≤
      (Metric.ball (0:E) (capRadius a)).indicator (fun _ => θ⁻¹) z := by
  classical
  by_cases mem : z ∈ Metric.ball (0:E) (capRadius a)
  · rw [Set.indicator_of_mem mem]
    simp only [Set.indicator_apply,Pi.one_apply,sum_boole]
    exact (h.restrict (filter_subset _ _)).overlap p e r b
      (z := z) (fun _ hi => (mem_filter.mp hi).2)
  rw [Set.indicator_of_notMem mem,sum_eq_zero]
  intro i _
  exact Set.indicator_of_notMem (fun h' : z ∈ traceCap a (f i) => mem h'.1) _

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Integrating the overlap estimate gives a finite spherical code bound with explicit constants. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

variable [FiniteDimensional ℝ E]

section
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem SmallAngles.volume (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ) :
    ∑ i ∈ s, μ.real (traceCap a (f i)) ≤
      μ.real (Metric.ball (0:E) (capRadius a)) * θ⁻¹ := by
  let g := fun i => (traceCap a (f i)).indicator (1 : E → ℝ)
  let z := (Metric.ball (0:E) (capRadius a)).indicator (fun _ => θ⁻¹)
  have ig (i : I) (_ : i ∈ s) : Integrable (g i) μ :=
    (integrable_indicator_iff (measurable_traceCap _ _)).mpr
      (integrableOn_const (cap_finite μ _ _))
  have iz : Integrable z μ := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have l : (∫ x, ∑ i ∈ s, g i x ∂μ) ≤ ∫ x, z x ∂μ :=
    integral_mono (integrable_finsetSum s ig) iz (h.indicator p e r b)
  rw [integral_finsetSum _ ig] at l
  simpa only [g,z,integral_indicator_one (measurable_traceCap _ _),
    integral_indicator_const _ measurableSet_ball,smul_eq_mul] using l

theorem radius_volume (a : ℝ) :
    μ.real (Metric.ball (0:E) (capRadius a)) =
      (capRadius a)^(finrank ℝ E) * μ.real (Metric.ball (0:E) 1) := by
  have e := μ.addHaar_ball_mul_of_pos (0:E) (zero_lt_one.trans_le (cap_radius_ge a)) 1
  rw [mul_one] at e
  rw [Measure.real_def,e,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (pow_nonneg (zero_le_one.trans (cap_radius_ge a)) _),Measure.real_def]

theorem SmallAngles.integrated (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ) :
    (s.card:ℝ)*μ.real (Metric.ball (0:E) 1) ≤
      3 * (μ.real (Metric.ball (0:E) (capRadius a)) * θ⁻¹) := by
  have v := h.volume μ p e r b
  have w := h.neg.volume μ p e r b
  have m := sum_le_sum (s := s) (fun i hi => cap_lower μ r (h.1 i hi))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at m
  linarith only [v,w,m]
end

theorem SmallAngles.card (h : SmallAngles s f θ) (p : 0 < θ) (e : θ ≤ 1/100) :
    (s.card:ℝ) ≤ 3 * θ⁻¹ * (1+64*θ)^(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let a := 4*√θ
  have b : a^2 = 16*θ := by unfold a; rw [mul_pow,Real.sq_sqrt p.le]; norm_num
  have m := h.integrated μ p e (by positivity) b
  rw [radius_volume,capRadius,b,← mul_assoc (4:ℝ),show (4:ℝ)*16 = 64 by norm_num] at m
  apply le_of_mul_le_mul_right _ (show 0 < μ.real (Metric.ball (0:E) 1) from
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne)
  exact m.trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
