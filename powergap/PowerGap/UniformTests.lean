/- Growth project. Uniform trace and rank lemmas. Apache-2.0.
   Includes adaptations of Screen, FrontDetect and Digit. -/
module
public import PowerGap.PaceConjugateMoments
public import PowerGap.CommutatorStep
public import PowerGap.ConjugateMoments
public import PowerGap.JointSample
public import PowerGap.ScreenCard
public import PowerGap.FrontDetectRank
public import PowerGap.UniformDigit

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
namespace ShortBias
open Sketch Finset Module Real ContinuousLinearMap InnerProductSpace
open scoped Pointwise RealInnerProductSpace commutatorElement
set_option maxHeartbeats 650000

theorem budget {r d : ℝ} (rank : 10^60*(r+1) ≤ d) (rp : 0 ≤ r)
    (dim : (10:ℝ)^120 ≤ d) :
    2*(4*((2:ℕ)*(1024*((2:ℕ):ℝ)^2*
       (Pace.Sketch.squareRank r d+(1:ℝ)⁻¹)*d⁻¹))) ≤ 1/10^100 := by
  have dp : 0 < d := lt_of_lt_of_le (by norm_num) dim
  have w := pow_le_pow_left₀ (by positivity) rank 2
  rw [Pace.Sketch.squareRank,inv_one]
  field_simp
  norm_num
  rw [mul_pow,← pow_mul] at w
  have b := mul_le_mul_of_nonneg_right dim dp.le
  rw [← sq] at b
  norm_num at w b
  linarith only [w,b,sq_nonneg (r+1),dp]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {t : ℕ}
  {Q : Submodule ℝ E} {J K M N : E →L[ℝ] E} {law : Law E}
  {X U : Rot E}

theorem short_mean (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : Pace.Sketch.MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1)
    (small : 37 ≤ Pace.Sketch.momentOrder t (finrank ℝ E))
    (rank : 10^60*(dR Q+1) ≤ dR E) (size : (10:ℝ)^120 ≤ dR E) :
    law.mean (sumErrors 2 (units4 J K) M N) ≤ 1/10^100 := by
  have fit : (1:ℝ)^2 ≤ dR E := le_trans (by norm_num) size
  exact le_trans (Pace.Sketch.fast_expectation (L:=2) big dim a s x z small le_rfl fit)
    (budget rank (dR_nonneg Q) size)

theorem short_atom (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : Pace.Sketch.MomentLaw law t Q J K) (rev : Reversible law)
    (s : ScalarList J K) (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1)
    (small : 37 ≤ Pace.Sketch.momentOrder t (finrank ℝ E))
    (rank : 10^60*(dR Q+1) ≤ dR E) (size : (10:ℝ)^120 ≤ dR E) :
    ∃ w ∈ law.atoms, GoodTrace 2 (1/(2*10^40)) (units4 J K) M N w.2 ∧
      GoodTrace 2 (1/(2*10^40)) (units4 J K) N M w.2⁻¹ := by
  have q : law.mean (bothErrors 2 (units4 J K) M N) ≤ 1/10^100 + 1/10^100 := by
    unfold bothErrors
    rw [Law.mean_add,rev]
    exact add_le_add (short_mean big dim a s x z small rank size)
      (short_mean big dim a s z x small rank size)
  obtain ⟨w,m,b⟩ := atom_witness q
  unfold bothErrors at b
  refine ⟨w,m,good_of_square (by norm_num) ?_,good_of_square (by norm_num) ?_⟩
  · norm_num
    linarith only [b,sumErrors_nonneg 2 (units4 J K) N M w.2⁻¹]
  · norm_num
    linarith only [b,sumErrors_nonneg 2 (units4 J K) M N w.2]

theorem two_columns (s : ScalarList J K) (x : Commute J (op X)) (u : Commute J (op U))
    (l : GoodTrace 2 (1/(2*10^40)) (units4 J K) (op X) (adjoint (op X)) U)
    (r : GoodTrace 2 (1/(2*10^40)) (units4 J K) (adjoint (op X)) (op X) U⁻¹) :
    SquaresBias 2 (1/10^40) J X ⁅X,U⁆ := by
  have j := (field_skew s).1
  have z := commute_adj x j
  have f := l.meets s x (commute_spun u j z)
  have g := reversed_equations s x z u r
  rw [show (2:ℝ)*(1/(2*10^40)) = 1/10^40 by norm_num] at f g
  exact commutator_step s u le_rfl (by norm_num) f g

end ShortBias
end BGT.Gap.Power.Rotations
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
namespace Adjustable
open Finset Filter Real Module Sketch Sketch.Spectrum Front
open scoped Pointwise BigOperators RealInnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1050000

section
variable {t C d e h i j k l m n Q M N : ℕ}

theorem power_two_now (cap : k ≤ t) : t^k ≤ 2^(t^2) := by
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ cap)

theorem tower_now (big : 6000001 ≤ t) (cap : k ≤ t) : power t k ≤ tower t 3 := by
  have a : t^k ≤ 2^(t^3) := (power_two_now cap).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide)))
  unfold power tower
  exact_mod_cast a

theorem sample_now {t n x m : ℕ} (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (large : n ≤ 32*x)
    (cap : m ≤ t^(C+1)) :
    16*m*(n-x)^(32*t^4) ≤ n^(32*t^4) := by
  have tp : 0 < t := by omega
  have a : 32*(n-x) ≤ 31*n := by omega
  have b : 2*(n-x)^32 ≤ n^32 := by
    apply le_of_mul_le_mul_left _ (show 0 < (31:ℕ)^32 by positivity)
    rw [← mul_assoc, ← mul_pow]
    refine (Nat.mul_le_mul_right _ (by decide : 31^32*2 ≤ (32:ℕ)^32)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left a _
  have c : 16*m ≤ 2^(t^4) := by
    refine (Nat.mul_le_mul (by omega : 16 ≤ t) cap).trans ?_
    rw [← pow_succ']
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_succ' t 3]
    exact Nat.mul_le_mul_left _ ((by omega : (C+1)+1 ≤ t).trans (Nat.le_self_pow (by decide) t))
  refine (Nat.mul_le_mul_right _ c).trans ?_
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left b _

theorem bins_cost_now (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (q : Q ≤ t^C) :
    binCount Q (width t) ≤ 2^(t^8) := by
  have tp : 0 < t := by omega
  have a : 256*Q+1 ≤ t^(C+1) := by
    have v : 0 < t^C := by positivity
    rw [pow_succ' t C]
    exact (show 256*Q+1 ≤ 257*t^C by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have b : (256*Q+1)*(256*Q+1) ≤ 2^(t^2) :=
    (Nat.mul_le_mul a a).trans (by rw [← pow_add]; exact power_two_now (by omega))
  refine (Nat.pow_le_pow_left b _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (width_le big)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem bins_now (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (q : Q ≤ t^C) (dim : d ≤ t^C)
    (upper : h ≤ C) :
    32*(d*t^h)*binCount Q (width t) ≤ 2^(t^12) := by
  have tp : 0 < t := by omega
  have a : 32*(d*t^h) ≤ 2^(t^2) := by
    refine (Nat.mul_le_mul (by omega : 32 ≤ t) (Nat.mul_le_mul_right _ dim)).trans ?_
    rw [← pow_add,← pow_succ']
    exact power_two_now (by omega)
  refine (Nat.mul_le_mul a (bins_cost_now big wide q)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (power_add (by omega) (by decide) (by decide))

theorem tests_now (big : 6000001 ≤ t) (q : Q ≤ t^C) :
    Fintype.card (Fin Q × Bool) ≤ t^(C+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ t C]
  exact Nat.mul_le_mul q (by omega)

theorem stamp_now {B : Type} [Fintype B] (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (q : Q ≤ t^C) (lower : 3 ≤ h)
    (bd : Fintype.card B = d*2) :
    Fintype.card (Finset B × (B → Stamp Q)) ≤ 2^(d*t^h) := by
  have tp : 0 < t := by omega
  have a : 256*Q+1 ≤ t^(C+1) := by
    have v : 0 < t^C := by positivity
    rw [pow_succ' t C]
    exact (show 256*Q+1 ≤ 257*t^C by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have b : 2*Fintype.card (Stamp Q) ≤ 2^(t^2) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    refine (Nat.mul_le_mul (by omega : 2 ≤ t) (Nat.mul_le_mul a a)).trans ?_
    rw [← pow_add,← pow_succ']
    exact power_two_now (by omega)
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,← mul_pow,bd]
  refine (Nat.pow_le_pow_left b _).trans ?_
  rw [← pow_mul,mul_comm (t^2),mul_assoc]
  refine Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_)
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right tp lower

theorem tuples_now {B : Type} [Fintype B] [Nonempty B] (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t)
    (cap : Fintype.card (Fin M × Bool) ≤ t^(C+1))
    (size : Fintype.card (Finset B × (B → Stamp M)) ≤ 2^N) :
    ∃ p : Fin (8*N) → Fin (width t) → B, TestsAt M p := by
  let C := Finset B × (B → Stamp M)
  choose a g f using fun (q : B → Stamp M) (j : Fin M) => stamp_sets q j
  let l := fun (q : B → Stamp M) (v : Fin M × Bool) => a q v.1 v.2
  let ok (c : C) := 16 * width t * c.1.card ≤ Fintype.card B
  let bad (c : C) : Finset (Fin (width t) → B) :=
    if ok c then tests (width t) c.1 (l c.2) else ∅
  have rate (c : C) : 8 * (bad c).card ≤ Fintype.card (Fin (width t) → B) := by
    by_cases h : ok c
    · rw [show bad c = _ from ite_eq_left h]
      exact tests_small c.1 (l c.2) (Nat.mul_pos (by decide) (pow_pos (by omega) _))
        h (fun i => sample_now big wide (g c.2 i.1 i.2) cap)
    simp [bad,h]
  obtain ⟨p,hp⟩ := simultaneous bad rate size
  refine ⟨p,?_⟩
  intro s z tiny unit
  let c : C := (s,phaseStamp M z unit)
  have lo := hp c
  let U := (univ.filter fun i => p i ∈ bad c)ᶜ
  refine ⟨l c.2,fun j => f c.2 j z unit rfl,U,by unfold U; rw [card_compl,Fintype.card_fin]; omega,?_⟩
  intro v hv
  have h : p v ∉ bad c := fun e => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [show bad c = tests (width t) s (l c.2) from ite_eq_left (show ok c from tiny)] at h
  exact ⟨fun i hi => h (mem_union.mpr (Or.inl (visits i hi))),
    fun j => does_hit fun e => h (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨j,mem_univ _,e⟩)))⟩

theorem price_now (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (q : Q ≤ t^C) (np : 0 < N) :
    Sketch.Spectrum.weight N * ((↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*32))) ≤ tower t 3 := by
  have g : (↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*32)) ≤ power t (12+(5+(C+1+1))) := by
    unfold power
    have h : t^12 * (width t * (128*Q*32)) ≤ t^(12+(5+(C+1+1))) := by
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (width_le big)
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 128 ≤ t) q) (by omega : 32 ≤ t)))).trans ?_
      rw [← pow_succ' t C,← pow_succ,← pow_add,← pow_add]
    exact_mod_cast h
  exact (mul_le_mul (weight_le np) g (by positivity) (by norm_num)).trans
    ((power_gain big (by omega : (12+(5+(C+1+1))) < (C+20)) (by norm_num)).trans
      (tower_now big (by omega)))

theorem screen_room_now (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (q : Q ≤ t^C) (np : 0 < N)
    (long : 3 < l) (span : l < j) :
    Sketch.Spectrum.weight N * ((↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*(32/(tower t j))))) ≤
      (tower t l)⁻¹ := by
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (price_now big wide q np) (tower_pos _ _).le).trans
    (radix_product big (long.trans span) span)

theorem screen_now {B : Type} [Fintype B] (bd : Fintype.card B = d*2)
    (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (dp : 0 < d) (dim : d ≤ t^C)
    (qp : 0 < Q) (q : Q ≤ t^C) (lower : 3 ≤ h) (upper : h ≤ C)
    (high : 4 ≤ k) (long : 3 < l) (span : l < j) :
    Nonempty (Screen B Q (2^(t^j)) (d*t^h) (t^12) t (invPower t k) (tower t l)⁻¹) := by
  have tp : 0 < t := by omega
  have np : 0 < d*t^h := by positivity
  have poswd := width_pos big
  have : Nonempty B := Fintype.card_pos_iff.mp (by rw [bd]; positivity)
  have ht : 128 ≤ 2^(t^j) := by
    have u := large_tower big (show 3 ≤ j by omega)
    unfold tower at u
    exact_mod_cast u
  obtain ⟨f⟩ := weighted_interpolator (Fin (width t)) ht qp np
    (by rw [Fintype.card_fin]; exact bins_now big wide q dim upper)
  obtain ⟨p,g⟩ := tuples_now big wide (tests_now big q) (B := B) (N := d*t^h)
    (stamp_now big wide q lower bd)
  refine ⟨⟨f,p,g,⟨0,poswd⟩,np,arc_sparse big high,?_,(inv_pos.mpr (tower_pos _ _)).le,
    ?_,by positivity⟩⟩
  · rw [show (↑(2^(t^j):ℕ):ℝ) = tower t j by simp [tower]]
    exact screen_room_now big wide q np long span
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (large_tower big long.le))


theorem coords_now (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (dim : d ≤ t^C) :
    d^2+1 ≤ 2^(t^2) := by
  have a : d^2 ≤ t^(C*2) := (Nat.pow_le_pow_left dim 2).trans_eq (pow_mul t C 2).symm
  have p : 0 < t^(C*2) := pow_pos (by omega) _
  calc
    _ ≤ 2*t^(C*2) := by omega
    _ ≤ t*t^(C*2) := Nat.mul_le_mul_right _ (by omega)
    _ = t^(C*2+1) := (pow_succ' _ _).symm
    _ ≤ _ := power_two_now (by omega)

theorem sieve_now (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (dim : d ≤ t^C)
    (deg : M ≤ d*t^m) (room : 2+m ≤ j) :
    (d^2+1)^M ≤ 2^(d*t^j) := by
  refine (Nat.pow_le_pow_left (coords_now big wide dim) _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ deg).trans ?_
  rw [mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) room)

theorem count_now (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (dp : 0 < d) (dim : d ≤ t^C)
    (size : e ≤ d*t^l) (deg : M ≤ d*t^m) (room : 2+m ≤ j) (hi : l ≤ C) :
    2*filterRank d e (d*t^j) M ≤ 2^(d*t^(j+4)) := by
  have pt : 0 < t := by omega
  have p : 0 < d*t^j := Nat.mul_pos dp (Nat.pow_pos pt)
  have en : e ≤ 2^(t^2) := by
    refine le_trans (le_trans size (Nat.mul_le_mul_right _ dim)) ?_
    rw [← pow_add]
    exact power_two_now (by omega)
  have ch : (e+d*t^j-1).choose (d*t^j) ≤ 2^(t^2*(d*t^j)) := by
    have q := Nat.choose_le_sub_pow (e+d*t^j-1) (d*t^j)
    rw [show e+d*t^j-1+1-d*t^j=e by omega] at q
    exact q.trans ((Nat.pow_le_pow_left en _).trans_eq (pow_mul _ _ _).symm)
  unfold filterRank
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ch (sieve_now big wide dim deg room))).trans ?_
  rw [← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_add,← Nat.mul_assoc d,Nat.mul_comm (t^2)]
  have m : 3*t^2 ≤ t^4 := by
    rw [show (4:ℕ)=2+2 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have b := Nat.mul_le_mul_left (d*t^j) m
  have u : 1 ≤ t^2 := Nat.pow_pos pt
  have y := Nat.mul_le_mul_left (d*t^j) u
  rw [Nat.mul_one] at y
  rw [Nat.mul_left_comm (d*t^j) 3] at b
  omega

theorem small_now (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t) (dp : 0 < d) (dim : d ≤ t^C)
    (size : e ≤ d*t^l) (deg : M ≤ d*t^m) (room : 2+m ≤ j) (cap : j ≤ l)
    (angle : l < j+(i+i)) :
    2*(filterRank d e (d*t^j) M:ℝ)*(invPower t (i+1)^(d*t^j))^2 ≤ 1 := by
  have tp : 0 < t := by omega
  have cheap : 8*((e+d*t^j-1:ℕ):ℝ)*invPower t i^2 ≤ ((d*t^j:ℕ):ℝ) := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
    have a : 8*(e+d*t^j-1) ≤ (d*t^j)*t^(i+i) := by
      rw [mul_assoc,← pow_add]
      refine le_trans (b := 16*(d*t^l)) ?_ ?_
      · have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp cap)
        omega
      rw [mul_left_comm]
      refine Nat.mul_le_mul_left _ ?_
      apply (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right tp angle
    unfold power
    exact_mod_cast a
  have two := ((by omega : 2 ≤ t).trans (Nat.le_self_pow (by omega : j ≠ 0) t)).trans
    (Nat.le_mul_of_pos_left _ dp)
  refine le_trans ?_ (small_binomial _ _ two cheap)
  rw [filterRank,Nat.cast_mul,← mul_assoc,mul_assoc (2*_:ℝ),← pow_mul,mul_comm (d*t^j) 2]
  have p := invPower_pos big (i+1)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (filter_discount big (sieve_now big wide dim deg room) i) (by positivity) (by positivity)

theorem decay_now (big : 6000001 ≤ t) (span : 3+j ≤ l+k)
    (cap : n ≤ t) (d : ℕ) :
    (tower t l)⁻¹^(d*t^k) ≤ invPower t n^(d*t^j) := by
  rw [invPower,inv_pow,inv_pow]
  apply (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (pow_pos (power_pos big _) _)).mpr
  refine (pow_le_pow_left₀ (power_pos big _).le
    (tower_now big cap) _).trans ?_
  rw [tower,tower,← pow_mul,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [mul_left_comm,← pow_add,mul_left_comm (t^l),← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) span)

end

section
open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}
variable [Nontrivial E] {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H Q N t m k M : ℕ} {a ε θ u : ℝ} {D : Finset (Rot E)}

set_option exponentiation.threshold 4000000000
theorem card_now {C i j l r : ℕ} (big : 6000001 ≤ t) (wide : 2*C+22 ≤ t)
    (w : Spectrum.Screen (Labels E) Q H N m t ε a)
    (s : ScalarList J K)
    (S : Finset I) (f : I → Rot E) (safe : ReturnFamily J H Q ε S f) (thin : ThinFamily S f J)
    (v : I → F) (unit : ∀ i ∈ S, ‖v i‖ = 1)
    (dim : finrank ℝ E ≤ t^C) (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (room : 2+r ≤ j) (cap : j ≤ l) (hi : l ≤ C) (angle : l < j+(i+i))
    (deg : orderDegree N t Q m ≤ finrank ℝ E*t^r)
    (decay : a^N ≤ invPower t (i+1)^(finrank ℝ E*t^j))
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪v x,v y⟫| ≤ invPower t (i+2) ∨
      Resonance J Q ((f x)⁻¹*f y)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have tp : 0 < t := by omega
  have dp : 0 < finrank ℝ E := finrank_pos
  have small := small_now big wide dp dim size deg room cap angle
  have h := detect_rank w s (fun x : S => f x) (fun x y => safe x x.property y y.property)
    (fun x y e => thin x x.property y y.property (fun l => e (Subtype.ext l)))
    (fun x => v x) (fun x => unit x x.property) le_rfl (by positivity) decay
    (fun x y e => (pair x x.property y y.property (fun l => e (Subtype.ext l))).imp_left
      (fun g => (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans
        (invPower_gain big (by omega) (by norm_num)))) small
  rw [Fintype.card_coe] at h
  exact h.trans (count_now big wide dp dim size deg room hi)


theorem detect {C i j l z p q w : ℕ} (big : 6000001 ≤ t)
    (wide : 2*C+22 ≤ t)
    (s : ScalarList J K) (S : Finset I) (f : I → Rot E)
    (safe : ReturnFamily J (2^(t^w)) (t^q) (invPower t 4) S f)
    (thin : ThinFamily S f J)
    (v : I → F) (unit : ∀ x ∈ S, ‖v x‖ = 1)
    (dim : finrank ℝ E ≤ t^C) (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (height : q ≤ C) (base : 3 ≤ p) (bound : p ≤ C)
    (large : 3 < z) (window : z < w)
    (room : 2+(p+q+19) ≤ j) (cap : j ≤ l)
    (hi : l ≤ C) (angle : l < j+(i+i))
    (span : 3+j ≤ z+p) (fine : i+1 ≤ t)
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪v x,v y⟫| ≤ invPower t (i+2) ∨
      Resonance J (t^q) ((f x)⁻¹*f y)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have c := Nat.pow_le_pow_right (by omega : 0 < t) height
  obtain ⟨b⟩ := screen_now (labels_card E) big wide dp dim
    (Nat.pow_pos (by omega)) c base bound (by decide : 4 ≤ 4) large window
  have d := degree_price big (le_refl (t^q)) (finrank ℝ E) p
  exact card_now big wide b s S f safe thin v unit dim size room cap hi angle d
    (decay_now big span fine _) pair

end
end Adjustable
end BGT.Gap.Power.Rotations
end

@[expose] public noncomputable section
namespace Growth.VariableOrder
open Finset Growth.DigitTest
open scoped Classical
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

variable {t r a j l m H n p q b c z w : ℕ} {f : ℕ → ℝ}

theorem factor (prime : 2 ≤ p) (pos : 0 < n) (a : ℕ) :
    (a+1)^n ≤ (if p < 2^n then 2^(n*n) else 1)*p^a := by
  split
  · let k := a/n
    have low : a+1 ≤ 2^n*2^k := by
      have u : a+1 ≤ n * (k+1) := by
        unfold k
        rw [Nat.mul_add,Nat.mul_one]
        have := Nat.div_add_mod a n
        have := Nat.mod_lt a pos
        omega
      exact u.trans (Nat.mul_le_mul ((Nat.lt_two_pow_self (n:=n)).le) (Nat.lt_two_pow_self (n := k)))
    refine (Nat.pow_le_pow_left low n).trans ?_
    rw [mul_pow,← pow_mul,← pow_mul]
    refine Nat.mul_le_mul le_rfl ?_
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self a n)).trans
      (Nat.pow_le_pow_left prime a)
  · rename_i big
    rw [one_mul]
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a) : a+1 ≤ 2^a) n).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt big) _

private theorem count_minor_primes (S : Finset ℕ) (m a : ℕ) :
    (∏ p ∈ S, if p < m then 2^a else (1:ℕ)) ≤ 2^(a*m) := by
  have h : S.filter (· < m) ⊆ range m := by
    intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  rw [← prod_filter,prod_const,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by simpa using card_le_card h))

theorem degree (pos : 0 < n) (hq : q ≠ 0) :
    q.divisors.card^n ≤ 2^((n*n)*(2^n))*q := by
  rw [Nat.card_divisors hq,← prod_pow]
  refine (prod_le_prod (f := fun p => (q.factorization p+1)^n) (s := q.primeFactors)
      (fun p hp => factor (Nat.prime_of_mem_primeFactors hp).two_le pos _)).trans ?_
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hq]
  exact Nat.mul_le_mul_right _ (count_minor_primes q.primeFactors (2^n) (n*n))

def threshold (H : ℕ) := 2^((H+1)*(H+1)*2^(H+1))

theorem clipped (scale : threshold H ≤ t) (h : 0 < q)
    (le : r ≤ q) (cut : r ≤ t^H) :
    r*q.divisors.card ≤ t*q := by
  apply le_of_pow_le_pow_left₀ (by omega : H+1 ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  have c := (degree (by omega : 0 < H+1) h.ne').trans (Nat.mul_le_mul_right q scale)
  have b : r^(H+1) ≤ t^H*q^H := by
    rw [pow_succ']
    exact Nat.mul_le_mul cut (Nat.pow_le_pow_left le _)
  refine (Nat.mul_le_mul b c).trans ?_
  rw [mul_mul_mul_comm,← pow_succ,← pow_succ]

theorem minor (scale : threshold H ≤ t) (rp : 0 < r) (hi : r ≤ t^H) :
    r.divisors.card ≤ t := by
  apply Nat.le_of_mul_le_mul_left _ rp
  rw [Nat.mul_comm r t]
  exact clipped scale rp le_rfl hi

theorem mass (scale : threshold H ≤ t) (hi : r ≤ t^H)
    (lr : l < r) {g : ℕ → ℝ} {B : ℝ}
    (bp : 0 ≤ B) (gp : ∀ i < l, 0 ≤ g i)
    (bd : ∀ i < l, (min (period r (i+1)) l : ℕ) * g i ≤ B) :
    ∑ i ∈ range l, g i ≤ (t:ℝ) * B :=
  (weighted_sum lr bp gp bd).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast minor scale (by omega : 0 < r) hi) bp)

/-- Trace data for a single return of length r. The two tests are
at threshold b and at the variable order j respectively. -/
structure Bounds (t r c H b w z : ℕ) (f : ℕ → ℝ) : Prop where
  big : 6000001 ≤ t
  scale : threshold H ≤ t
  paid : 1 ≤ z
  interval : c ≤ H
  early : c+(z+2) ≤ b
  second : H ≤ 2*w
  pos : 0 < r
  hi : r ≤ t^H
  unit : ∀ a, 0 ≤ f a ∧ f a ≤ 1
  rough : ∀ a ≤ t^(3*H), 2 < period r a → (t:ℝ)^b * f a ≤ 1
  fine : ∀ a ≤ t^(2*H), ∀ j : ℕ, c ≤ j → j ≤ H → t^j < period r a →
    (∑ i ∈ range (t^j), f (a*(i+1))^2) ≤ (t:ℝ)^2 →
    (t:ℝ)^(max w (j+(z+2))) * f a ≤ 1

theorem Bounds.two (P : Bounds t r c H b w z f) : (2:ℝ) ≤ t :=
  by exact_mod_cast (show 2 ≤ t from le_trans (by decide) P.big)

theorem Bounds.one (P : Bounds t r c H b w z f) : (1:ℝ) ≤ t :=
  le_trans (by norm_num) P.two

theorem Bounds.small_order (P : Bounds t r c H b w z f) (a : ℕ) (sm : m ≤ 2) :
    (m:ℝ) * f a ^ 2 ≤ 2 := by
  have sq := pow_le_one₀ (P.unit a).1 (P.unit a).2 (n:=2)
  have w : (m:ℝ) ≤ 2 := by exact_mod_cast sm
  exact (mul_le_of_le_one_right (Nat.cast_nonneg m) sq).trans w

theorem Bounds.large_order (P : Bounds t r c H b w z f) (a : ℕ) (sm : m ≤ t^(2*j))
    (h : (t:ℝ)^j * f a ≤ 1) : (m:ℝ) * f a ^ 2 ≤ 2 := by
  have s : (m:ℝ) ≤ (t:ℝ)^(2*j) := by exact_mod_cast sm
  have sq := pow_le_one₀ (mul_nonneg (by positivity) (P.unit a).1) h (n:=2)
  refine le_trans (mul_le_mul_of_nonneg_right s (sq_nonneg _)) ?_
  rw [mul_comm 2 j,pow_mul,←mul_pow]
  exact sq.trans (by norm_num)

theorem Bounds.energy (P : Bounds t r c H b w z f) (h : t^j < period r a)
    (e : ∀ i < t^j,
      (min (period r (a*(i+1))) (t^j) : ℕ) * f (a*(i+1))^2 ≤ 2) :
    ∑ i ∈ range (t^j), f (a*(i+1))^2 ≤ (t:ℝ)^2 := by
  have high := (Nat.le_of_dvd P.pos (period_dvd r a)).trans P.hi
  refine (mass P.scale high h (by norm_num : (0:ℝ) ≤ 2)
    (fun i _ => sq_nonneg (f (a*(i+1)))) ?_).trans ?_
  · intro i hi
    rw [← period_mul P.pos]
    exact e i hi
  · rw [sq]
    exact mul_le_mul_of_nonneg_left P.two (by positivity)

theorem Bounds.initial (P : Bounds t r c H b w z f) (u : a ≤ t^(2*H))
    (h : t^c < period r a) : (t:ℝ)^w * f a ≤ 1 := by
  have tp : 0 < t := lt_of_lt_of_le (by decide) P.big
  have hc := P.interval
  have hb := P.early
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.one (le_max_left _ _))
    (P.unit a).1) (P.fine a u c le_rfl P.interval h (P.energy h ?_))
  intro i hi
  let x := a*(i+1)
  by_cases s : period r x ≤ 2
  · exact P.small_order x ((min_le_left _ _).trans s)
  have xb : x ≤ t^(3*H) := by
    refine (Nat.mul_le_mul u hi).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  exact P.large_order x ((min_le_right _ _).trans
    (Nat.pow_le_pow_right tp (by omega))) (P.rough x xb (by omega))

theorem Bounds.advance (P : Bounds t r c H b w z f) (u : a ≤ t^H)
    (jl : c ≤ j) (jh : j ≤ H)
    (h : t^j < period r a) : (t:ℝ)^(j+(z+2)) * f a ≤ 1 := by
  have tp : 0 < t := lt_of_lt_of_le (by decide) P.big
  have hw := P.second
  have hb := P.early
  have au := u.trans (Nat.pow_le_pow_right tp (by omega : H ≤ (2*H)))
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.one (le_max_right _ _))
    (P.unit a).1) (P.fine a au j jl jh h (P.energy h ?_))
  intro i hi
  let x := a*(i+1)
  have xb : x ≤ t^(2*H) := by
    refine (Nat.mul_le_mul u hi).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  by_cases s : period r x ≤ 2
  · exact P.small_order x ((min_le_left _ _).trans s)
  by_cases l : period r x ≤ t^c
  · have beyond := xb.trans (Nat.pow_le_pow_right tp (by omega : (2*H) ≤ (3*H)))
    exact P.large_order x (((min_le_left _ _).trans l).trans
      (Nat.pow_le_pow_right tp (by omega))) (P.rough x beyond (by omega))
  exact P.large_order x ((min_le_right _ _).trans
    (Nat.pow_le_pow_right tp (by omega))) (P.initial xb (lt_of_not_ge l))

theorem window (tp : 0 < t) (lo : t^c < m) (hi : m ≤ t^H) :
    ∃ j : ℕ, c ≤ j ∧ j ≤ H ∧ t^j < m ∧ m ≤ t^(j+1) := by
  have ex : ∃ k : ℕ, m ≤ t^k := ⟨_,hi⟩
  have least := Nat.find_spec ex
  have upper := Nat.find_min' ex hi
  have lower : c < Nat.find ex := by
    by_contra! he
    exact lo.not_ge (least.trans (Nat.pow_le_pow_right tp he))
  let j := Nat.find ex - 1
  refine ⟨j,by unfold j;omega,by unfold j;omega,?_,?_⟩
  · exact lt_of_not_ge (Nat.find_min ex (by unfold j;omega))
  rwa [show j+1 = Nat.find ex by unfold j;omega]

theorem Bounds.damping (P : Bounds t r c H b w z f) (u : a ≤ t^H)
    (h : 2 < period r a) : (t:ℝ)^(z+1) * ((period r a : ℝ)*f a) ≤ 1 := by
  have tp : 0 < t := lt_of_lt_of_le (by decide) P.big
  have hb := P.early
  rw [←mul_assoc]
  by_cases s : period r a ≤ t^c
  · have sm : (period r a : ℝ) ≤ (t:ℝ)^c := by exact_mod_cast s
    have beyond := u.trans (Nat.pow_le_pow_right tp (by omega : H ≤ (3*H)))
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (P.unit a).1) (P.rough a beyond h)
    refine (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ (t:ℝ)^(z+1))).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ P.one (by omega)
  obtain ⟨i,il,ih,l,m⟩ := window tp (lt_of_not_ge s)
    ((Nat.le_of_dvd P.pos (period_dvd _ _)).trans P.hi)
  have sm : (period r a : ℝ) ≤ (t:ℝ)^(i+1) := by exact_mod_cast m
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (P.unit a).1) (P.advance u il ih l)
  refine (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ (t:ℝ)^(z+1))).trans ?_
  rw [←pow_add,show (z+1)+(i+1) = i+(z+2) by omega]

/-- The sum required by the digit test, apart from the possible half turn. -/
theorem Bounds.absolute (P : Bounds t r c H b w z f) :
    (t:ℝ)^z * (∑ i ∈ range (r-1), if 2*(i+1) = r then 0 else f (i+1)) ≤ 1 := by
  have rp := P.pos
  let g := fun i : ℕ => if 2*(i+1) = r then 0 else f (i+1)
  have gp (i : ℕ) (_ : i < r-1) : 0 ≤ g i := by
    unfold g
    split
    · exact le_rfl
    · exact (P.unit _).1
  have tp : 0 < t := lt_of_lt_of_le (by decide) P.big
  have x : 0 < (t:ℝ)^(z+1) := pow_pos (by exact_mod_cast tp) _
  have b (i : ℕ) (hi : i < r-1) :
      (min (period r (i+1)) (r-1) : ℕ) * g i ≤ ((t:ℝ)^(z+1))⁻¹ := by
    unfold g
    split
    · rw [mul_zero];exact (inv_pos.mpr x).le
    next ne =>
      rw [← one_div,le_div_iff₀' x]
      have v : i+1 < r := by omega
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ?_ (P.unit _).1) x.le)
        (P.damping (v.le.trans P.hi) (period_large (by omega) v ne))
      exact_mod_cast min_le_left (period r (i+1)) (r-1)
  have est := mass P.scale P.hi (by omega : r-1 < r) (inv_pos.mpr x).le gp b
  refine (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ (t:ℝ)^z)).trans ?_
  rw [←mul_assoc,←pow_succ,mul_inv_cancel₀ x.ne']

/-- Reinsert the possible half turn, using only a constant bound there. -/
theorem Bounds.total (P : Bounds t r c H b w z f)
    (half : ∀ i, 0 < i → 2*i = r → f i ≤ 1/50) :
    (∑ i ∈ range (r-1), f (i+1)) ≤ 1/40 := by
  let g := fun i : ℕ => if 2*(i+1) = r then (0:ℝ) else f (i+1)
  let q := fun i : ℕ => if i = r/2-1 then (1:ℝ)/50 else 0
  have b : (200:ℝ) ≤ (t:ℝ)^z := by
    exact_mod_cast ((by have := P.big; omega : 200 ≤ t).trans (Nat.le_self_pow (by have := P.paid;omega) t))
  have pos : 0 ≤ ∑ i ∈ range (r-1), g i :=
    sum_nonneg (fun i _ => by unfold g;split; exact le_rfl;exact (P.unit _).1)
  have a : (200:ℝ) * (∑ i ∈ range (r-1), g i) ≤ 1 :=
    (mul_le_mul_of_nonneg_right b pos).trans P.absolute
  have d : (∑ i ∈ range (r-1), q i) ≤ 1/50 := by
    simp only [q,sum_ite_eq']
    split <;> norm_num
  refine le_trans (b:=∑ i ∈ range (r-1), (g i + q i)) (sum_le_sum ?_) ?_
  · intro i _
    by_cases e : 2*(i+1) = r
    · have h : i = r/2-1 := by omega
      simp only [g,q,ite_eq_left e,ite_eq_left h,zero_add]
      exact half _ (by omega) e
    have z : 0 ≤ q i := by unfold q;split <;> norm_num
    simp only [g,ite_eq_right e]
    exact le_add_of_nonneg_right z
  rw [sum_add_distrib]
  linarith only [a,d]

end Growth.VariableOrder
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
namespace FlexibleDigit
open Module Finset Sketch Sketch.Spectrum Sketch.Spectrum.Plane
open Growth.DigitTest Growth.VariableOrder
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey
open Growth.ScalarGrid.Compression Front
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000
set_option maxRecDepth 3400
set_option exponentiation.threshold 190000000

structure Plan (t : ℕ) where
  limit : ℕ
  radix : ℕ
  orders : ℕ
  jet : ℕ
  prec : ℕ
  big : 120000000 ≤ t
  across : 10000 ≤ limit
  wide : 2*limit+22 ≤ t
  positive : 1 ≤ orders
  size : orders = radix*4
  capacity : orders ≤ limit
  fit : 3*orders+1 ≤ t
  work : radix*5+2 ≤ jet
  short : orders+1 ≤ jet
  deep : jet+400000 ≤ prec

variable {t k d N : ℕ}

def Plan.error (p : Plan t) := (tower t (p.prec+1))⁻¹

theorem induction_ready {u v : ℕ} (h : 8*u ≤ v) (hp : 50000 ≤ u)
    (wide : 2*(660000*v)+22 ≤ t) :
    ∃ p : Plan t, p.limit=660000*v ∧ p.orders=165000*v ∧
      p.jet=209000*v ∧ p.prec+1=220000*v-26000*u := by
  exact ⟨⟨660000*v,41250*v,165000*v,209000*v,220000*v-26000*u-1,
    by omega,by omega,wide,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega⟩,rfl,rfl,rfl,by dsimp;omega⟩

theorem horizon_now (p : Plan t) : Nat.log 2 (t^p.orders) ≤ t^2 := by
  have big := p.big
  have wg := p.wide
  have cp := p.capacity
  have a := Nat.pow_le_pow_left (Nat.lt_two_pow_self : t < 2^t).le p.orders
  rw [←pow_mul] at a
  refine (Nat.log_mono_right (b:=2) a).trans ?_
  rw [Nat.log_pow (by decide),sq]
  exact Nat.mul_le_mul_left _ (by omega)

theorem scale_price_now (p : Plan t) (hi : k ≤ t^p.limit) :
    scale k ≤ Real.exp ((t:ℝ)^2) := by
  have big := p.big
  have wg := p.wide
  have tp : 1 ≤ t := by omega
  have mul : 6*k+6 ≤ t^(p.limit+1) := by
    rw [pow_succ]
    refine le_trans (b:=t^p.limit*12) ?_ (Nat.mul_le_mul_left _ (by omega))
    have a := one_le_pow₀ tp (n:=p.limit)
    omega
  have m : scale k ≤ (t:ℝ)^(p.limit+1) := by unfold scale; exact_mod_cast mul
  refine m.trans (le_trans (base_exp (Nat.cast_nonneg t)
    (by linarith only : (t:ℝ) ≤ t + 1) _) ?_)
  rw [Real.exp_le_exp,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (p.limit+1) ≤ t)) (by positivity)

theorem polynomial_price_now (p : Plan t) (hi : k ≤ t^p.limit) :
    scale k^(109*k*Nat.log 2 (t^p.orders)) ≤ Real.exp (8300*(↑(k*t^1000):ℝ)) := by
  have big := p.big
  have f := scale_price_now p hi
  have r := horizon_now p
  have i : 109*k*Nat.log 2 (t^p.orders)*t^2 ≤ 8300*(k*t^1000) :=
    calc
      _ ≤ 109*k*t^2*t^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r)
      _ = 109*(k*t^4) := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  refine (pow_le_pow_left₀ (zero_le_one.trans (scale_one k)) f _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  exact_mod_cast i

theorem work_price_now (p : Plan t) :
    work (t^p.radix) ≤ t^(p.radix*5+1) := by
  have big := p.big
  let a := t^p.radix
  have ap : 1 ≤ a := one_le_pow₀ (by omega : 1 ≤ t)
  have first : 6*a+1 ≤ 7*a := by omega
  calc
    _ ≤ (7*a)^4 * (4*(6*a)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left first 4)
    _ = a^5*57624 := by ring
    _ ≤ a^5*t := Nat.mul_le_mul_left _ (by omega)
    _ = t^(p.radix*5+1) := by unfold a;rw [←pow_mul,←pow_succ]

theorem word_budget_now (p : Plan t) (low : t^p.jet < d)
    (dim : d ≤ 8*k) :
    (d/t^p.jet+1)*work (t^p.radix) ≤ k := by
  have big := p.big
  have tp : 0 < t := by omega
  have a : t^p.jet ≤ d :=
    (Nat.pow_le_pow_right tp le_rfl).trans low.le
  have b := Nat.div_mul_le_self d (t^p.jet)
  have e : work (t^p.radix) * 16 ≤ t^p.jet := by
    refine (Nat.mul_le_mul (work_price_now p) (show 16 ≤ t by omega)).trans ?_
    rw [←pow_succ]
    exact Nat.pow_le_pow_right tp p.work
  apply (mul_le_mul_iff_left₀ (by decide : (0:ℕ) < 16)).mp
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ e).trans ?_
  rw [add_mul,one_mul]
  omega

theorem grade_now (p : Plan t) (low : t^p.jet < d)
    (hi : d ≤ t^p.limit) (dim : d ≤ 4*N) (size : N ≤ d) :
    Parameters N (N-1) (t^p.orders) (t^1000) (d/t^p.jet) := by
  have big := p.big
  have tp : 0 < t := by omega
  have cap : 4*t^p.orders ≤ N := by
    have a : 16*t^p.orders ≤ d := by
      refine (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans ?_
      rw [mul_comm,←pow_succ]
      exact (Nat.pow_le_pow_right tp p.short).trans low.le
    omega
  have lon : 2 ≤ t^p.orders :=
    (by omega : 2 ≤ t).trans (Nat.le_self_pow (by have := p.positive;omega) t)
  have cost := word_budget_now p low (by omega : d ≤ 8*(N-1))
  have wit : Room (N-1) (t^p.radix) (t^p.orders) (d/t^p.jet) := by
    refine ⟨pow_pos tp _,lon,by omega,?_,cost⟩
    rw [←pow_mul,p.size]
  have l : 1 ≤ work (t^p.radix) := wit.positive
  have j := (Nat.le_mul_of_pos_right _ l).trans cost
  refine ⟨⟨_,wit⟩,by omega,cap,by omega,pow_pos tp _,by omega,?_,
    polynomial_price_now p ((Nat.sub_le N 1).trans (size.trans hi))⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _
    ((horizon_now p).trans (Nat.pow_le_pow_right tp (by decide))))

theorem jet_price_now (p : Plan t) (d : ℕ) :
    d*t^400000 ≤ (d/t^p.jet+1)*t^p.prec := by
  have big := p.big
  have tp : 0 < t := by omega
  have fit : d ≤ (d/t^p.jet+1)*t^p.jet :=
    ((Nat.div_lt_iff_lt_mul (pow_pos tp _)).mp (Nat.lt_succ_self _)).le
  refine (Nat.mul_le_mul_right _ fit).trans ?_
  rw [mul_assoc,←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp p.deep)

theorem digit_polynomial_now (big : 120000000 ≤ t) {n j : ℕ} (e : n ≤ t) (order : 2 ≤ j) :
    (t:ℝ)^n ≤ tower t j := by
  have a : t^n ≤ 2^(t^j) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self : t < 2^t).le n).trans ?_
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    refine (Nat.mul_le_mul_left t e).trans ?_
    rw [←sq]
    exact Nat.pow_le_pow_right (by omega) order
  unfold tower
  exact_mod_cast a

theorem digit_error_now (p : Plan t) :
    4*(((t^p.orders:ℕ):ℝ)*p.error+p.error) ≤ (tower t p.prec)⁻¹ := by
  have big := p.big
  have ft := p.fit
  have dp := p.deep
  have tp : (8:ℝ) ≤ t := by exact_mod_cast (by omega : 8 ≤ t)
  have one : (1:ℝ) ≤ (t:ℝ)^p.orders := one_le_pow₀ (by linarith)
  rw [Nat.cast_pow,←add_one_mul,←mul_assoc,Plan.error]
  apply charge_step (i:=p.prec) (by omega)
  refine le_trans (b := (t:ℝ)^(p.orders+1)) ?_ (digit_polynomial_now big (by omega) (by omega))
  rw [pow_succ' (t:ℝ) p.orders]
  have a := mul_le_mul_of_nonneg_right tp (by positivity : 0 ≤ (t:ℝ)^p.orders)
  linarith only [one,a]

theorem digit_errors_now (p : Plan t) :
    ((t^p.orders:ℕ):ℝ)*(↑(t^p.orders:ℕ)*(↑(t^p.orders:ℕ)*p.error+p.error)) ≤
      1/1000 := by
  have big := p.big
  have ft := p.fit
  have dp := p.deep
  let u := (t:ℝ)^p.orders
  have tp : (2000:ℝ) ≤ t := by exact_mod_cast (by omega : 2000 ≤ t)
  have one : (1:ℝ) ≤ u := one_le_pow₀ (by linarith)
  simp only [Nat.cast_pow]
  change u*(u*(u*p.error+p.error)) ≤ _
  have e : 1000*(u+1) ≤ (t:ℝ)^(p.orders+1) := by
    rw [pow_succ' (t:ℝ) p.orders]
    have a := mul_le_mul_of_nonneg_right tp (by positivity : 0 ≤ u)
    change 1000*(u+1) ≤ (t:ℝ)*u
    linarith only [one,a]
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 1000)]
  rw [show 1000*(u*(u*(u*p.error+p.error))) =
      u*u*(1000*(u+1))*(tower t (p.prec+1))⁻¹ by unfold Plan.error;ring,
    mul_inv_le_iff₀ (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ u*u)).trans ?_
  unfold u
  rw [←pow_add,←pow_add]
  exact digit_polynomial_now big (by omega) (by omega)

theorem digit_budget_now (p : Plan t) (low : t^p.jet < d) (dim : d ≤ t^p.limit) :
    DigitCost d d (t^p.orders) (t^1000) (d/t^p.jet) (p.error) := by
  refine ⟨fun _ x y => ⟨grade_now p low dim x y,y⟩,
    (inv_pos.mpr (tower_pos _ _)).le,?_,digit_errors_now p⟩
  linarith only [(digit_error_now p).trans (inv_le_one_of_one_le₀ (tower_ge_one _ _))]

theorem digit_signal_now (p : Plan t) (d : ℕ) :
    digitLoss d (t^p.orders) (t^1000) (d/t^p.jet) (p.error) ≤
      invPower (t^27) 11^(d*(t^27)^10000) := by
  have big := p.big
  have B : 6000001 ≤ t := by omega
  have ep : 0 < p.error := inv_pos.mpr (tower_pos _ _)
  have c : 0 ≤ ceilingCost d (t^1000) := (Real.exp_pos _).le
  have a : 0 < invPower (t^27) 11 := inv_pos.mpr (power_pos
    (B.trans (Nat.le_self_pow (by decide) _)) _)
  unfold digitLoss
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (digit_error_now p) _) c).trans ?_
  have u := tower_pos t p.prec
  rw [inv_pow,mul_inv_le_iff₀ (by positivity),←inv_mul_le_iff₀ (by positivity),←inv_pow]
  have v : (invPower (t^27) 11)⁻¹ ≤ tower t 3 := by
    rw [invPower,inv_inv,power,←pow_mul,Nat.cast_pow]
    exact natural_bound B _ (by decide)
  have l : (invPower (t^27) 11)⁻¹ ^ (d*(t^27)^10000) ≤ tower t 270003 ^ d := by
    rw [←pow_mul t 27,mul_comm d,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) v _).trans_eq (Sketch.Spectrum.Plane.tower_raise t 3 270000)) _
  have q := (digit_ceiling d B).trans (pow_le_pow_left₀ (tower_pos _ _).le
    (tower_mono B (by decide : 1001 ≤ 270003)) d)
  refine (mul_le_mul l q c (pow_nonneg (tower_pos _ _).le _)).trans ?_
  rw [←mul_pow]
  refine (pow_le_pow_left₀ (by have := tower_pos t 270003; positivity)
    ((tower_join B 270003).trans (tower_mono B (by decide : 270003+1 ≤ 400000))) d).trans ?_
  rw [tower,tower,←pow_mul,←pow_mul,mul_comm _ d,mul_comm _ (d/t^p.jet+1)]
  exact pow_le_pow_right₀ (by norm_num) (jet_price_now p d)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J X : E →L[ℝ] E}
  [Nontrivial E] [Nontrivial P] {K : E →L[ℝ] E} {I : Type}
  {W : Submodule ℝ (I → ℝ)} {m L Q : ℕ} {η ε δ : ℝ}
  {H N t o j r : ℕ} {a u z : ℝ}

open Front
set_option exponentiation.threshold 4000000000


theorem digit_card_now [Fintype I] (p : Plan t)
    (s : ScalarList J K) (h : Sketch.Spectrum.Plane.Preserves P J) (f : I → Rot E)
    (c : ∀ i j, Commute J (op ((f i)⁻¹*f j)))
    (count : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^p.jet < finrank ℝ E) (dim : finrank ℝ E ≤ t^p.limit)
    (all : ∀ i j, i ≠ j → DigitNear P J ((f i)⁻¹*f j) (t^p.orders) (p.error)) :
    Fintype.card I ≤ 2^(finrank ℝ E*t^270108) := by
  have big := p.big
  have wg := p.wide
  have dp : 0 < finrank ℝ E := finrank_pos
  have tp : 0 < t := by omega
  have b : 6000001 ≤ t^27 := le_trans (by omega : 6000001 ≤ t) (Nat.le_self_pow (by decide) _)
  have lim : finrank ℝ E ≤ (t^27)^p.limit := by
    rw [←pow_mul]
    exact dim.trans (Nat.pow_le_pow_right tp (by omega))
  have sz : finrank ℝ ℝ ≤ finrank ℝ E*(t^27)^10000 := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (by positivity)
  have deg : 264980*(finrank ℝ E*t^1000) ≤ finrank ℝ E*(t^27)^100 := by
    rw [←pow_mul,mul_left_comm]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right _ (by omega : 264980 ≤ t)).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right tp (by decide)
  have room : 2+100 ≤ 10000 := by decide
  have wide : 2*p.limit+22 ≤ t^27 := wg.trans (Nat.le_self_pow (by decide) _)
  have sm := Adjustable.small_now (i:=10) b wide dp lim sz deg room le_rfl (by omega)
  have price := Adjustable.count_now b wide dp lim sz deg room p.across
  rw [←pow_mul t 27 (10000+4)] at price
  apply le_trans _ price
  apply row_rank f _ sm
  intro W one rows
  obtain ⟨T,mem,diag,_,hit⟩ := digit_matrix s h f c one rows count (digit_budget_now p low dim)
  exact ⟨T,mem,diag,fun i j ne => (hit i j (all i j ne)).trans (digit_signal_now p _)⟩

omit [Nontrivial P] in
theorem digit_pigeonhole_now (p : Plan t)
    (s : ScalarList J K) (h : Sketch.Spectrum.Plane.Preserves P J) (S : Finset I) (f : I → Rot E)
    (c : ∀ i ∈ S, ∀ j ∈ S, Commute J (op ((f i)⁻¹*f j)))
    (count : finrank ℝ E ≤ 2*finrank ℝ P)
    (low : t^p.jet < finrank ℝ E) (dim : finrank ℝ E ≤ t^p.limit)
    (large : 2^(finrank ℝ E*t^270108) < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ DigitNear P J ((f i)⁻¹*f j) (t^p.orders) (p.error) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have : Nontrivial P := finrank_pos_iff.mp (show 0 < finrank ℝ P by omega)
  by_contra! all
  have a := digit_card_now p s h (fun x : S => f x)
    (fun i j => c i i.property j j.property) count low dim
    (fun i j ne => all i i.property j j.property (fun e => ne (Subtype.ext e)))
  rw [Fintype.card_coe] at a
  exact large.not_ge a

open ContinuousLinearMap
variable {V : Rot E} {p : Plan t}

/-- The savings z adds z+2 to the order tested in the fine estimate. -/
structure Bands (p : Plan t) where
  first : ℕ
  rough : ℕ
  floor : ℕ
  saving : ℕ
  base : Growth.VariableOrder.threshold p.orders ≤ t
  paid : 1 ≤ saving
  interval : first ≤ p.orders
  early : first+(saving+2) ≤ rough
  long : p.orders ≤ 2*floor

theorem bands_exist {v : ℕ} (pos : 0 < v) (ord : p.orders=165000*v)
    (base : Growth.VariableOrder.threshold p.orders ≤ t) :
    ∃ a : Bands p, a.first=57200*v ∧ a.rough=59400*v ∧
      a.floor=88000*v ∧ a.saving+2=880*v := by
  exact ⟨⟨57200*v,59400*v,88000*v,880*v-2,base,by omega,by omega,by omega,by omega⟩,
    rfl,rfl,rfl,by dsimp;omega⟩

variable {c : Bands p}

/-- Only the trace and commutation assumptions for one relative element. -/
structure Control {t : ℕ} {p : Plan t} (c : Bands p)
    (P : Submodule ℝ E) (J : E →L[ℝ] E) (V : Rot E) : Prop where
  moves : Shift P V p.error
  sharp : ∀ i ≤ t^(3*p.orders+1), 1/100 < bias J (V^i) → 1-bias J (V^i) ≤ (1/100)^2
  scalar : ∀ i ≤ t^p.orders, 1/100 < bias J (V^i) → ScalarOn P J V i p.error
  rough : ∀ a ≤ t^(3*p.orders), bias J (V^a) ≤ 1/100 → bias J ((V^a)^2) ≤ 1/100 →
    component P J V a ≤ invPower t c.rough
  fine : ∀ a ≤ t^(2*p.orders), ∀ j, c.first ≤ j → j ≤ p.orders →
    (∑ i ∈ range (t^j), component P J V (a*(i+1))^2) ≤ (t:ℝ)^2 →
    component P J V a ≤ invPower t (max c.floor (j+(c.saving+2)))

omit [Nontrivial P] in
theorem Control.profile (s : ScalarList J K) (w : Control c P J V)
    (lo : 0 < r) (hi : r ≤ t^p.orders) (first : 1/100 < bias J (V^r))
    (early : ∀ j : ℕ, 0 < j → j < r → bias J (V^j) ≤ 1/100) :
    Bounds t r c.first p.orders c.rough c.floor c.saving (component P J V) := by
  have big := p.big
  have tp : 0 < t := by omega
  have rb := hi.trans (Nat.pow_le_pow_right tp (by omega : p.orders ≤ 3*p.orders+1))
  refine ⟨by omega,c.base,c.paid,c.interval,c.early,c.long,lo,hi,component_unit s P V,?_,?_⟩
  · intro a ha h
    have q (i : ℕ) (ip : 0 < i) (it : i ≤ 2) : bias J (V^(a*i)) ≤ 1/100 := by
      have e := Nat.mul_le_mul ha (it.trans (by omega : 2 ≤ t))
      rw [←pow_succ] at e
      apply le_of_not_gt
      intro bad
      have dv := (period_test (r:=r) (a:=a) (i:=i) lo).mpr
        (digit_divides s lo rb first early w.sharp _ e bad)
      exact h.not_ge ((Nat.le_of_dvd ip dv).trans it)
    apply convert_power big
    apply w.rough a ha
    · simpa only [mul_one] using q 1 (by decide) (by decide)
    · rw [←pow_mul];exact q _ (by decide) le_rfl
  intro a ha j jl jh _ g
  exact convert_power big (w.fine a ha j jl jh g)

omit [Nontrivial P] in
theorem Control.near (s : ScalarList J K) (w : Control c P J V)
    (rk : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (small : bias J V ≤ 1/100) (hit : Resonance J (t^p.orders) V) :
    DigitNear P J V (t^p.orders) p.error := by
  have big := p.big
  let ix := (Icc 1 (t^p.orders)).filter (fun i => 1/100 < bias J (V^i))
  have ne : ix.Nonempty := by
    obtain ⟨j,hj,g⟩ := hit
    exact ⟨j,mem_filter.mpr ⟨hj,g⟩⟩
  let r := ix.min' ne
  obtain ⟨hr,h⟩ := mem_filter.mp (show r ∈ ix from min'_mem ix ne)
  obtain ⟨rp,rq⟩ := mem_Icc.mp hr
  have first : 1 < r := lt_of_le_of_ne rp (by
    intro e; rw [←e,pow_one] at h;exact h.not_ge small)
  have early : ∀ j : ℕ, 0 < j → j < r → bias J (V^j) ≤ 1/100 := by
    intro j jp jr
    exact le_of_not_gt fun g => jr.not_ge (min'_le ix j (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨jp,by omega⟩,g⟩))
  have profile := w.profile s rp rq h early
  refine ⟨r,first,rq,w.moves,w.scalar _ rq h,component P J V,
    fun _ _ _ => ⟨le_max_left _ _,le_max_right _ _⟩,profile.total ?_⟩
  intro i ip hi
  exact component_half s big rk (early i ip (by omega))

omit [Nontrivial P] in
theorem avoids (c : Bands p)
    (s : ScalarList J K) (h : Sketch.Spectrum.Plane.Preserves P J) (S : Finset I) (f : I → Rot E)
    (comm : ∀ i ∈ S, ∀ j ∈ S, Commute J (op ((f i)⁻¹*f j)))
    (thin : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → bias J ((f i)⁻¹*f j) ≤ 1/100)
    (control : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Control c P J ((f i)⁻¹*f j))
    (rk : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (low : t^p.jet < finrank ℝ E) (dim : finrank ℝ E ≤ t^p.limit)
    (large : 2^(finrank ℝ E*t^270108) < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ Resonance J (t^p.orders) ((f i)⁻¹*f j) := by
  have big := p.big
  have count : finrank ℝ E ≤ 2*finrank ℝ P := by
    have w : 2 ≤ t^70000 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _)
    have o := (Nat.mul_le_mul_left (finrank ℝ Pᗮ) w).trans rk
    have u := P.finrank_add_finrank_orthogonal
    omega
  obtain ⟨i,a,j,b,ne,miss⟩ := digit_pigeonhole_now p s h S f comm count low dim large
  exact ⟨i,a,j,b,ne,fun hit => miss ((control i a j b ne).near s rk
    (thin i a j b ne) hit)⟩


end
end FlexibleDigit
end BGT.Gap.Power.Rotations
