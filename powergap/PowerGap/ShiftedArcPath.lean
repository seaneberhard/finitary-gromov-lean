/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShiftedArcNet
public import PowerGap.ShiftedBridgeOrbit
public import PowerGap.ShiftedJointCluster
public import PowerGap.ShiftedKernelFlip
public import PowerGap.ShiftedOpeningSafe
public import PowerGap.ShiftedScoreOdds
public import PowerGap.ShiftedSparseProjection

/-! A finite Ramsey bound using a maximal set of mutually large inner products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

variable {I : Type} {s : Finset I} {H : I → I → ℝ} {a : ℝ} {R m : ℕ}

theorem find_neighbors (sym : ∀ x y, H x y = H y x)
    (bound : ∀ b ⊆ s, (∀ x ∈ b, ∀ y ∈ b, x ≠ y → a < H x y) → b.card ≤ R)
    (large : R*m < s.card) :
    ∃ x ∈ s, ∃ v ⊆ s, m ≤ v.card ∧ x ∉ v ∧ ∀ y ∈ v, H x y ≤ a := by
  let F (x y : I) : ℝ := if x = y then -a else -H x y
  have r (x y : I) : F x y = F y x := by
    by_cases eq : x = y
    · rw [eq]
    simp only [F,ite_eq_right eq,ite_eq_right (Ne.symm eq),sym x y]
  obtain ⟨b,sub,far,cov⟩ := score_net s F (-a) r (by intro x _; simp [F])
  have cap : b.card ≤ R := by
    apply bound _ sub
    intro x hx y hy ne
    simpa only [F,ite_eq_right ne,neg_lt_neg_iff] using far x hx y hy ne
  let A (x : I) := s.filter fun y => x ≠ y ∧ H x y ≤ a
  have k : ∃ x ∈ b, m ≤ (A x).card := by
    by_contra! bad
    have u : s ⊆ b.biUnion (fun x => insert x (A x)) := by
      intro y hy
      obtain ⟨x,hx,g⟩ := cov y hy
      refine mem_biUnion.mpr ⟨x,hx,mem_insert.mpr ?_⟩
      by_cases ne : x = y
      · exact Or.inl ne.symm
      exact Or.inr (mem_filter.mpr ⟨hy,ne,by simpa only [F,ite_eq_right ne,neg_le_neg_iff] using g⟩)
    apply large.not_ge
    refine (card_le_card u).trans (card_biUnion_le.trans ?_)
    have z := sum_le_sum (s := b)
      (f := fun x => (insert x (A x)).card) (g := fun _ => m) (fun x hx =>
        (card_insert_le _ _).trans (bad x hx))
    rw [sum_const,smul_eq_mul] at z
    exact z.trans (Nat.mul_le_mul_right _ cap)
  obtain ⟨x,hx,hi⟩ := k
  exact ⟨x,sub hx,A x,filter_subset _ _,hi,fun z => (mem_filter.mp z).2.1 rfl,
    fun y hy => (mem_filter.mp hy).2.2⟩

theorem ramsey_small (sym : ∀ x y, H x y = H y x)
    (bound : ∀ b ⊆ s, (∀ x ∈ b, ∀ y ∈ b, x ≠ y → a < H x y) → b.card ≤ R)
    (large : (R+1)^m ≤ s.card) :
    ∃ u ⊆ s, u.card = m ∧ ∀ x ∈ u, ∀ y ∈ u, x ≠ y → H x y ≤ a := by
  induction m generalizing s with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    rw [pow_succ',add_mul,one_mul] at large
    have q : R*(R+1)^m < s.card := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity)) large
    obtain ⟨x,hx,v,hv,hg,miss,ok⟩ := find_neighbors sym bound q
    obtain ⟨u,hu,eq,sep⟩ := ih (s := v) (fun b hb => bound b (hb.trans hv)) hg
    refine ⟨insert x u,insert_subset hx (hu.trans hv),?_,?_⟩
    · rw [card_insert_of_notMem (fun e => miss (hu e)),eq]
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|h <;> rcases mem_insert.mp hj with rfl|k
    · exact (ne rfl).elim
    · exact ok _ (hu k)
    · rw [sym]; exact ok _ (hu h)
    exact sep _ h _ k ne

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! A large mean forces a large family with *all* distinct inner products positive at the mean-square scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open TensorProduct InnerProductSpace
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset I} {x : I → E} {v : E} {R N : ℕ}

theorem projection_limit (unit : ∀ i ∈ s, ‖x i‖ = 1)
    (proj : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (low : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i,x j⟫ ≤ ‖v‖^2/8) :
    ‖v‖^2 * s.card ≤ 8 := by
  have lower := projected_mean x (fun _ => (1:ℝ)) v s proj
  simp only [real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one,sum_const,nsmul_eq_mul] at lower
  have upper (i : I) (hi : i ∈ s) :
      ∑ j ∈ s, ⟪x i,x j⟫ ≤ (s.card:ℝ)*(‖v‖^2/8)+1 := by
    have b := sum_le_sum (s := s) (f := fun j => ⟪x i,x j⟫)
      (g := fun j => ‖v‖^2/8 + if i = j then 1 else 0) (by
        intro j hj
        split_ifs with h
        · subst j
          rw [real_inner_self_eq_norm_sq,unit i hi,one_pow]
          exact le_add_of_nonneg_left (by positivity)
        rw [add_zero]
        exact low i hi j hj h)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hi] using b
  have h := lower.trans (sum_le_sum upper)
  rw [sum_const,nsmul_eq_mul] at h
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr e.card_pos : 0 < (s.card:ℝ))
  linarith only [h]

theorem rich_clique (ne : s.Nonempty) (pos : 0 < N)
    (unit : ∀ i ∈ s, ‖x i‖ = 1)
    (avg : (𝔼 i ∈ s, ⟪x i,v⟫) = ‖v‖^2)
    (eps : 8*(N:ℝ)⁻¹ < ‖v‖^2)
    (large : N*(N*(R+1)^N) ≤ s.card) :
    ∃ u ⊆ s, R < u.card ∧ ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ‖v‖^2/8 < ⟪x i,x j⟫ := by
  obtain ⟨_,_,w,sub,_,size,proj⟩ := projection_row ne pos unit avg (by linarith only [eps])
  by_contra! bad
  have bound : ∀ b ⊆ w, (∀ i ∈ b, ∀ j ∈ b, i ≠ j → ‖v‖^2/8 < ⟪x i,x j⟫) → b.card ≤ R := by
    intro b h k
    by_contra! lt
    obtain ⟨i,hi,j,hj,ne,le⟩ := bad b (h.trans sub) lt
    exact le.not_gt (k i hi j hj ne)
  have big : (R+1)^N ≤ w.card := Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left (large.trans size) pos) pos
  obtain ⟨u,h,e,g⟩ := ramsey_small (H := fun i j => ⟪x i,x j⟫)
    (fun _ _ => real_inner_comm _ _) bound big
  have k := projection_limit (x := x) (v := v)
    (fun i hi => unit i (sub (h hi))) (fun i hi => (proj i (h hi)).1) g
  rw [e] at k
  rw [← div_eq_mul_inv,div_lt_iff₀ (Nat.cast_pos.mpr pos)] at eps
  exact eps.not_ge k

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! A pairwise resonant family uses a screen with constant auxiliary vector. Its cost has no angular loss. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open TensorProduct BGT.Gap.Power.Rotations.Shifted.Sketch.Spectrum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {J K : E →L[ℝ] E}
  {t e : ℕ} {D f : Finset (Rot E)}

theorem resonant_limit (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (b : NoStart t e D J)
    (safe : SafeFamily t D J f id) (thin : ThinFamily f id J)
    (pairs : ∀ U ∈ f, ∀ V ∈ f, U ≠ V → Resonance J (openingPowers t) (U⁻¹*V)) :
    f.card ≤ 2^(finrank ℝ E*t^455488) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^455461 from Nat.pow_le_pow_right (by omega) (by decide))
    (by decide : 3 ≤ 100) (by decide)
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 459360)
    (by decide : 459360 < 459361)
  have deg := degree_price big (show openingPowers t ≤ t^455363 from le_rfl) (finrank ℝ E) 100
  have decay : (tower t 459360)⁻¹^(finrank ℝ E*t^100) ≤
      invPower t (10+1)^(finrank ℝ E*t^455484) := by
    refine le_trans ?_ (resonance_decay_at (a := 100) big (scale.large big) (by decide) (by decide))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  have size : finrank ℝ ℝ ≤ finrank ℝ E*t^455484 := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (pow_pos (by omega) _)
  exact w.card (i := 10) (j := 455484) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) f id safe thin (fun _ => (1:ℝ))
    (fun _ _ => norm_one) scale.max size
    (by decide : 2+(100+455363+19) ≤ 455484) (by decide) (by decide)
    (by decide) deg decay (fun U u V v ne => Or.inr (pairs U u V v ne))

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! From a biased mean to a relative rotation whose short powers all have small scalar bias. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open TensorProduct BGT.Gap.Power.Rotations.Shifted.Sketch.Spectrum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {J K : E →L[ℝ] E}
  {t e i : ℕ} {D f : Finset (Rot E)}

theorem bridge_pair (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (b : NoStart t e D J)
    (safe : SafeFamily t D J f id) (low : ∀ U ∈ f, ∀ V ∈ f, U ≠ V → bias J (U⁻¹*V) < 1/50)
    (ne : f.Nonempty) (hi : invPower t i ≤ meanScore f) (cap : i+1 ≤ 414516)
    (size : t^(i+1)*(t^(i+1)*(2^(finrank ℝ E*t^455488)+1)^(t^(i+1))) ≤ f.card) :
    ∃ U ∈ f, ∃ V ∈ f, invPower t (i+1) ≤ |tau (op (U⁻¹*V))| ∧ RawOpening t J (U⁻¹*V) := by
  have fwd := invPower_gain big (show i < i+1 by omega) (by norm_num : (9:ℝ) ≤ 6000001)
  have eps : 8*(((t^(i+1):ℕ):ℝ))⁻¹ < meanScore f := by
    change 8*invPower t (i+1) < _
    linarith only [fwd,invPower_pos big (i+1),hi]
  obtain ⟨u,sub,many,high⟩ := rich_clique ne (pow_pos (by omega : 0 < t) _)
    (fun U _ => point_unit U) (mean_id f) eps size
  have dyn : SafeFamily t D J u id := fun U h V k => safe U (sub h) V (sub k)
  have thin : ThinFamily u id J := by
    intro U h V k ne
    have w := SafePair.first (dyn U h V k) 1 ((by decide : 1 ≤ 2).trans (openingPowers_two big))
    rw [pow_one] at w
    exact Early.small b w (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
      (low U (sub h) V (sub k) ne)
  by_contra! absent
  apply many.not_ge
  apply resonant_limit big scale s b dyn thin
  intro U h V k ne
  have z := high U h V k ne
  rw [point,point,frame_pair] at z
  have l : invPower t (i+1) ≤ |tau (op (U⁻¹*V))| := by
    apply le_trans _ (le_abs_self _)
    change meanScore f/8 < _ at z
    linarith only [z,fwd,hi,invPower_pos big (i+1)]
  exact (SafePair.start_or_high (dyn U h V k) big b ((invPower_mono big cap).trans l)).resolve_left
    (absent U (sub h) V (sub k) l)

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! Restart via a translate packing on the phase-labelled mesh. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V W X Y Z : Rot E} {x y z : E} {law : Law E} {t : ℕ}
  {a b c D : Finset (Rot E)} {M T : E →L[ℝ] E} {δ ε l u r v : ℝ}

set_option exponentiation.threshold 25000000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

theorem arc_restart {ℓ : ℕ} (fit : ℓ+8 < 311577) (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : ArcOrbit (relatives S R) t q j P b c) (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k+20*finrank ℝ E ≤ finrank ℝ E*t^2170809)
    (hi : invPower t (ℓ+3) ≤ meanScore a) :
    HigherStart t ℓ J ((relatives S R)^(6*orbitLength t q j)) := by
  let := Ready.nontrivial p
  by_contra bad
  have mem (U : Rot E) (u : U ∈ a) (V : Rot E) (v : V ∈ a) :
      U⁻¹*V ∈ (relatives S R)^(6*orbitLength t q j) := by
    rw [show 6*orbitLength t q j=3*orbitLength t q j+3*orbitLength t q j by omega,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) (o.words (sub u))) (o.words (sub v))
  obtain ⟨f,sf,fn,large,diam⟩ := concentrated_rows fit big p.rank p.units ne hi
    (one_mem_pow (Ready.has_one p)) mem (fun _ v => word_central p.left v) bad
  obtain ⟨s,ss,ap,more⟩ := Sampling.stair_letters p d j
  have gap : 4*invPower t 200 ≤ invPower t 100 := invPower_gain big (by decide) (by norm_num)
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) ap (o.apart.restrict (sf.trans sub))
      diam (arc_fine big) gap ?_
    intro y hy X hx
    obtain ⟨Y,hy,c,_⟩ := o.net (y*X) (by
      refine pow_subset_pow_right (Ready.has_one p)
        (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
      rw [pow_add]
      exact mul_mem_mul (ss hy) (o.words (sub (sf hx))))
    exact ⟨Y,hy,c⟩
  have z := (cost.trans price).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_add] at z
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fn.card_pos).not_ge z

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! The sampled orbit retains enough separated points for the Ramsey argument after the mean iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

variable {t k d j z : ℕ}

theorem ramsey_cost (big : 6000001 ≤ t) (dp : 0 < d) (modest : z ≤ 423500)
    (budget : k ≤ d*t^2170799) :
    2^k*(t^(z+1)*(t^(z+1)*(2^(d*t^455488)+1)^(t^(z+1)))) ≤ 2^(d*t^2170809) := by
  let M := d*t^455488
  let N := t^(z+1)
  have p : 0 < t := by omega
  have mp : 0 < M := Nat.mul_pos dp (pow_pos p _)
  have u : 2^M+1 ≤ 2^(M+1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have h : N ≤ 2^N := (Nat.lt_two_pow_self (n := N)).le
  have half : M*N ≤ d*t^2170799 := by
    unfold M N
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by omega))
  have m : N ≤ M*N := Nat.le_mul_of_pos_left _ mp
  have wide : 5*(d*t^2170799) ≤ d*t^2170809 := by
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right p (by decide)
  refine (Nat.mul_le_mul_left (2^k) (Nat.mul_le_mul h (Nat.mul_le_mul h
    (Nat.pow_le_pow_left u N)))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,add_mul,one_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq (Rot E)] {J K : E →L[ℝ] E} {S₀ : Type} [Finite S₀] {S : Finset S₀}
  {R : S₀ → Rot E} {i h q : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q P : Submodule ℝ E}
  {a b c : Finset (Rot E)}

theorem bridge_size (p : Ready big i h S R J K) (r : Design law Q q t i h S R J K)
    (o : ArcOrbit (relatives S R) t q j P b c) (price : c.card ≤ 2^k*a.card)
    (budget : k ≤ finrank ℝ E*t^2170799) (modest : z ≤ 423500) :
    t^(z+1)*(t^(z+1)*(2^(finrank ℝ E*t^455488)+1)^(t^(z+1))) ≤ a.card := by
  let := Ready.nontrivial p
  obtain ⟨s,sub,ap,many⟩ := Sampling.stair_letters p r j
  have cover (V : Rot E) (w : V ∈ s) : ∃ U ∈ c, separation V U ≤ invPower t 200 := by
    obtain ⟨U,hv,g,_⟩ := o.net V (pow_subset_pow_right (Ready.has_one p)
      (by omega : orbitLength t q j ≤ 32*orbitLength t q j) (sub w))
    exact ⟨U,hv,g⟩
  choose! f mem close using cover
  have a₀ : s.card ≤ c.card := by
    refine card_le_card_of_injOn f mem ?_
    intro U u V v eq
    by_contra ne
    have f₁ := close U u
    rw [eq] at f₁
    have f₂ := close V v
    rw [separation_symm] at f₂
    apply (ap _ u _ v ne).not_ge
    refine ((separation_tri _ _ _).trans (add_le_add f₁ f₂)).trans ?_
    rw [← two_mul]
    exact invPower_gain big (by decide) (by norm_num)
  exact Nat.le_of_mul_le_mul_left ((ramsey_cost big finrank_pos modest budget).trans
    (many.le.trans (a₀.trans price))) (pow_pos (by decide) _)

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! Restore a tested opening word from the first interval, preserving the improved trace exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {U V W : Rot E} {law : Law E} {t : ℕ} {a b c D : Finset (Rot E)}
  {i h q j k n e v z : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E}

theorem bridge_start (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K) (scale : ArcScale t e (finrank ℝ E))
    (none : NoStart t e ((relatives S R)^openingSpan t q) J)
    (step : j < n+t^456501) (fit : nextOpening t n ≤ t^456502) (o : ArcOrbit (relatives S R) t q j P b c)
    (thin : ∀ U ∈ b, ∀ V ∈ b, U ≠ V → bias J (U⁻¹*V) < 1/50)
    (sub : a ⊆ b) (ne : a.Nonempty)
    (price : c.card ≤ 2^k*a.card) (budget : k ≤ finrank ℝ E*t^2170799)
    (hi : invPower t z ≤ meanScore a) (lo : openIndex e+1 ≤ z) (modest : z ≤ 423500) (testCap : z+1 ≤ 414516) :
    ∃ W ∈ (relatives S R)^orbitLength t q (nextOpening t n), ∃ v, openIndex e+2 ≤ v ∧
      v ≤ z+1 ∧ OpeningWord t v J W := by
  let := Ready.nontrivial p
  have mem (U : Rot E) (u : U ∈ a) (V : Rot E) (y : V ∈ a) :
      U⁻¹*V ∈ (relatives S R)^(6*orbitLength t q j) := by
    rw [show 6*orbitLength t q j=3*orbitLength t q j+3*orbitLength t q j by omega,pow_add]
    exact mul_mem_mul (word_inv (relatives_inv _ _) (o.words (sub u))) (o.words (sub y))
  have safe : SafeFamily t ((relatives S R)^openingSpan t q) J a id :=
    fun U u V y => Ready.opening_safe p (mem U u V y) (first_short q step (by unfold nextOpening at fit; omega))
  obtain ⟨U,u,V,y,trace,raw⟩ := bridge_pair big scale p.units none safe
    (fun X x Y y => thin X (sub x) Y (sub y)) ne hi (by omega)
    (bridge_size p d o price budget modest)
  have power (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^orbitLength t q (nextOpening t n) := by
    have w := pow_mem_pow (n := m) (mem U u V y)
    rw [← pow_mul] at w
    exact pow_subset_pow_right (Ready.has_one p)
      ((Nat.mul_le_mul_left _ bound).trans (middle_room big q step)) w
  have all (m : ℕ) (bound : m ≤ testedLength t) :
      (U⁻¹*V)^m ∈ (relatives S R)^openingSpan t q := by
    have wide := opening_wide (j := nextOpening t n) big q fit
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (power m bound)
  have idx := openIndex_range e
  obtain ⟨m,hm,r,cap,l,g⟩ := weighted_word (by omega : 1002 ≤ openIndex e+2)
    big p.scale p.units none (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
    all (by omega : openIndex e+2 ≤ z+1) (by omega) trace raw.2
  exact ⟨_,power m hm,r,l,cap,g⟩

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! The first coordinate identifies each pair after coarse rounding, and the score only uses the projected estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {σ : ℝ}
variable {a b c : Finset (Rot E)}
variable [DecidableEq (Rot E)] {g : Rot E × Rot E → Rot E}

theorem arc_bucket [Nontrivial E] (far : Apart a σ) (fine : 2*δ ≤ σ)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P))
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ ∧
      ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ ε) (Z : Rot E) :
    (bucket a g Z).image Prod.fst ⊆ a ∧
    ((bucket a g Z).image Prod.fst).card = (bucket a g Z).card ∧
    ((bucket a g Z).Nonempty → (𝔼 x ∈ bucket a g Z, rayTest P a U x) ≤
      rayScore P ((bucket a g Z).image Prod.fst) + rayScore P a/20000 + 4*ε) := by
  have sub : bucket a g Z ⊆ a ×ˢ a := filter_subset _ _
  have z : ∀ x ∈ bucket a g Z, separation (x.1*U*x.2⁻¹) Z ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact (cl x (sub e)).1
  have inj := round_injective far fine U Z sub z
  have e : (bucket a g Z).image Prod.fst ⊆ a := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have ne : (bucket a g Z).Nonempty := ⟨x,w⟩
  have start : a.Nonempty := ⟨x.1,(mem_product.mp (sub w)).1⟩
  have q := ray_flat (ne.image Prod.fst) P Z small mix
  rw [expect_image inj] at q
  have u (i) (y : i ∈ bucket a g Z) :
      rayTest P a U i ≤ rayFlatTest P a U Z i.1 + 4*ε := by
    have b := (cl i (sub y)).2
    rw [(mem_filter.mp y).2] at b
    exact arc_round P start b
  refine (expect_le_expect (s := bucket a g Z) u).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add_left q _

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! The fibre estimate with separate error tolerances for injectivity and for the score. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {σ : ℝ}
variable {a b c : Finset (Rot E)}
variable [DecidableEq (Rot E)] {g : Rot E × Rot E → Rot E}

theorem arc_ascent [Nontrivial E] {G K : ℕ} (h : a.Nonempty) (far : Apart a σ)
    (fine : 2*δ ≤ σ) (ep : 0 < ε)
    (start : 10^6*ε ≤ rayScore P a)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (rayMean P a*op U*adjoint (rayMean P a))‖^2 +
      ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P))
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ ∧
      ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ ε)
    (into : ∀ x ∈ a ×ˢ a, g x ∈ c) (k : 0 < K)
    (budget : c.card^2 ≤ G*(a ×ˢ a).card) (pay : 10*G/K ≤ 10*ε) :
    ∃ b ⊆ a, b.Nonempty ∧ c.card ≤ K*b.card ∧
      (15999/8000)*rayScore P a ≤ rayScore P b := by
  have trial := ray_cross_bound h P small ((le_add_of_nonneg_right (sq_nonneg _)).trans mix)
  have cell := arc_bucket far fine small ((le_add_of_nonneg_left (sq_nonneg _)).trans mix) cl
  let y := (2-1/15000)*rayScore P a
  have yp : 0 ≤ y := by unfold y;linarith only [ep,start]
  have m : y + 10*G/K < 𝔼 x ∈ a ×ˢ a, rayTest P a U x := by
    unfold y
    linarith only [ep,start,pay,trial]
  have bound (Z : Rot E) (_ : Z ∈ c) (ne : (bucket a g Z).Nonempty) :
      (𝔼 x ∈ bucket a g Z, rayTest P a U x) ≤ 10 := by
    have n := (ray_score_le P _).trans (meanScore_le (ne.image Prod.fst))
    have l := (ray_score_le P _).trans (meanScore_le h)
    exact ((cell Z).2.2 ne).trans (by linarith only [n,l,start])
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into k budget yp bound m
  obtain ⟨sub,card,ub⟩ := cell Z
  refine ⟨(bucket a g Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp,start,ep]

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! Conditional means on coarse conjugacy representatives. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V W X Y Z : Rot E} {x y z : E} {law : Law E} {t : ℕ}
  {a b c D : Finset (Rot E)} {M T : E →L[ℝ] E} {δ ε l u r v : ℝ}

set_option exponentiation.threshold 25000000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

theorem Design.arc_step (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q)
    (o : ArcOrbit (relatives S R) t q j P b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card)
    (start : 10^6*invPower t 2169799 ≤ rayScore P a)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      (15999/8000)*rayScore P a ≤ rayScore P f := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,m⟩ := ray_middle p d eq (rayMean_small P ne) (rayMean_image P a)
  obtain ⟨g,into,cl⟩ := o.round big (Ready.has_one p) (relatives_inv _ _) hu sub ne
  have b' : c.card^2 ≤ 2^(2*k)*(a ×ˢ a).card := by
    rw [card_product, two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq c.card).le.trans (Nat.mul_le_mul size size)
  exact arc_ascent ne (fun _ hx _ hy l => o.apart _ (sub hx) _ (sub hy) l)
    (arc_fine big) (invPower_pos big _)
    start small m cl into (by positivity) b' (ascent_pay big k)

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! A trace lower bound seeds the projected score. The loss requires only first-power accuracy in the trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

theorem ray_slack {b i : ℕ} (big : 6000001 ≤ t) (lo : 3 ≤ i)
    (small : exceptionalRatio P ≤ invPower t (b+4))
    (seed : invPower t (b+b+1) ≤ rayScore P a) (test : rayScore P a < invPower t i) :
    10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a := by
  let m := rayScore P a
  let p := exceptionalRatio P
  have h : 0 ≤ m := (invPower_pos big _).le.trans seed
  have ep : 0 ≤ p := (sq_nonneg _).trans (ray_ratio _)
  have v : p^2 ≤ invPower t ((b+4)+(b+4)) := by
    rw [← invPower_mul,← sq]
    exact pow_le_pow_left₀ ep small 2
  have k : (6000001:ℝ)^2*invPower t (b+4+(b+4)) ≤ invPower t (b+b+1) := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (invPower_gain big (by omega : b+b+2 < b+4+(b+4))
      (by norm_num)) (by norm_num : (0:ℝ) ≤ 6000001)).trans
        (invPower_gain big (by omega) (by norm_num))
  have q : (6000001:ℝ)^2*invPower t i ≤ 1 := by
    rw [sq,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (invPower_gain big (by omega : 1 < i) (by norm_num))
      (by norm_num : (0:ℝ) ≤ 6000001)).trans ?_
    exact (invPower_gain big (by decide : 0 < 1) (by norm_num)).trans_eq (by simp [invPower,power])
  have g : (6000001:ℝ)^2*m ≤ 1 :=
    (mul_le_mul_of_nonneg_left test.le (by norm_num : (0:ℝ) ≤ 6000001^2)).trans q
  have u : (6000001:ℝ)^2*p^2 ≤ m :=
    ((mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans k).trans seed
  change 10^10*(m+p)^2 ≤ m
  linarith only [h,mul_le_mul_of_nonneg_right g h,u,sq_nonneg (m-p)]

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! Repeat the projected step until the desired threshold, using the same set of centers at every step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {A : Type} [Finite A] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
    {S : Finset A} {R : A → Rot E}

variable {a b c : Finset (Rot E)} {j k n e b₀ r ℓ : ℕ}

theorem ray_start_cost (big : 6000001 ≤ t) (fit : b₀+b₀+3 ≤ 2169799) :
    10^6 * invPower t 2169799 ≤ invPower t (b₀+b₀+1) := by
  rw [show (10:ℝ)^6 = 1000*1000 by norm_num,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (invPower_gain big
    (by omega : b₀+b₀+2 < 2169799) (by norm_num)) (by norm_num : (0:ℝ) ≤ 1000)).trans
      (invPower_gain big (by omega) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end

/-! Grow the projected mean from either sign of the trace, using coarse labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shifted
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V W X Y Z : Rot E} {x y z : E} {law : Law E} {t : ℕ}
  {a b c D : Finset (Rot E)} {M T : E →L[ℝ] E} {δ ε l u r v : ℝ}

set_option exponentiation.threshold 25000000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

omit [DecidableEq (Rot E)] in
theorem arc_seed [Nontrivial E] (P : Submodule ℝ E) (h : a.Nonempty)
    (s : u ≤ |tau (rotMean a)|) :
    u ≤ ‖frame (rayMean P a)‖ + exceptionalRatio P := by
  have j := inner_estimate (frame (rayMean P a)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  have f := (proj_thin P _ (small_rotMean h)).trans
    (show dR P * (dR E)⁻¹ ≤ exceptionalRatio P from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (inv_nonneg.mpr (dR_nonneg _)))
  rw [rayMean,show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,
    mul_sub,mul_one,map_sub] at j
  rw [rayMean,show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,
    mul_sub,mul_one]
  refine s.trans (abs_le.mpr ?_)
  constructor <;> linarith only [abs_le.mp j,abs_le.mp f]

omit [DecidableEq (Rot E)] in
theorem arc_start [Nontrivial E] {b : ℕ} (big : 6000001 ≤ t)
    (h : a.Nonempty) (s : invPower t b ≤ |tau (rotMean a)|)
    (small : exceptionalRatio P ≤ invPower t (b+4)) :
    invPower t (b+b+1) ≤ rayScore P a := by
  have p := arc_seed P h s
  have f := small.trans (invPower_mono big (by omega : b+1 ≤ b+4))
  have k := invPower_gain (c := 2) big (by omega : b < b+1) (by norm_num)
  have l : invPower t b ≤ 2*‖frame (rayMean P a)‖ := by linarith only [p,f,k]
  have z := pow_le_pow_left₀ (invPower_pos big b).le l 2
  rw [sq,invPower_mul,mul_pow] at z
  have g := invPower_gain (c := 4) big (by omega : b+b < b+b+1) (by norm_num)
  unfold rayScore
  linarith only [z,g]

variable {e b₀ r ℓ : ℕ}

theorem arc_path (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (o : ArcOrbit (relatives S R) t q j P b c)
    (price : c.card ≤ 2^k*b.card) (lo : 3 ≤ ℓ)
    (small : exceptionalRatio P ≤ invPower t (b₀+4))
    (fit : b₀+b₀+3 ≤ 2169799) (seed : invPower t (b₀+b₀+1) ≤ rayScore P b) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧
      (invPower t ℓ ≤ rayScore P f ∨
       (15999/8000)^n*invPower t (b₀+b₀+1) ≤ rayScore P f) := by
  induction n with
  | zero =>
    exact ⟨b,Subset.rfl,o.nonempty (Ready.has_one p),price,.inr (by simpa using seed)⟩
  | succ w ih =>
    obtain ⟨a,r,ne,z,g⟩ := ih
    by_cases hit : invPower t ℓ ≤ rayScore P a
    · have y : 2^charges t k w ≤ (2:ℕ)^charges t k (w+1) := by
        rw [charges]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨a,r,ne,z.trans (Nat.mul_le_mul_right _ y),.inl hit⟩
    have f := g.resolve_left hit
    have start := (le_mul_of_one_le_left (invPower_pos big _).le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 15999/8000) (n := w))).trans f
    obtain ⟨g,q,v,card,score⟩ := Design.arc_step p d eq o r ne z
      ((ray_start_cost big fit).trans start) (ray_slack big lo small start (lt_of_not_ge hit))
    refine ⟨g,q.trans r,v,card,.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left f (by norm_num)).trans score

theorem arc_finish (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (o : ArcOrbit (relatives S R) t q j P b c)
    (price : c.card ≤ 2^k*b.card) (lo : 3 ≤ ℓ)
    (small : exceptionalRatio P ≤ invPower t (b₀+4))
    (fit : b₀+b₀+3 ≤ 2169799) (hi : invPower t b₀ ≤ |tau (rotMean b)|)
    (len : b₀+b₀+1 ≤ r+ℓ) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k (rounds t r)*f.card ∧
      invPower t ℓ ≤ meanScore f := by
  let := Ready.nontrivial p
  have seed := arc_start big (o.nonempty (Ready.has_one p)) hi small
  obtain ⟨f,z,u,v,y⟩ := arc_path (n := rounds t r) p d eq o price lo small fit seed
  refine ⟨f,z,u,v,le_trans ?_ (ray_score_le P f)⟩
  rcases y with y|y
  · exact y
  refine le_trans ?_ (le_trans (mul_le_mul (rounds_growth t r).le (invPower_mono big len)
    (invPower_pos big _).le (by positivity)) y)
  rw [invPower,invPower,← power_mul t r ℓ,mul_inv,← mul_assoc,mul_inv_cancel₀
    (power_pos big _).ne',one_mul]

end Sketch
end BGT.Gap.Power.Rotations.Shifted
end
