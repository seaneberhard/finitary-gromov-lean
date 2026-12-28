/- Growth project. Consequences of the covering induction.
   Apache-2.0. -/
module
public import PowerGap.UniformBasis
public import PowerGap.RatioDiameterConsequences

@[expose] public noncomputable section
namespace Growth.Uniform
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Sketch
open Finset Module
open scoped Pointwise RealInnerProductSpace
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 850000

variable {u v : ℕ}
universe w

/-- The two coefficients work throughout the indicated interval at fixed upper end. -/
def Entire (α : ℝ) : Prop :=
  ∃ c d : ℝ, ∀ β : ℝ, 0 < β → β ≤ α →
    Certificate.{w} β c ∧ Ratio.CompleteCertificate.{w} β d

theorem interval_of_cover (pos : 50000 ≤ u) (ratio : 8*u ≤ v)
    (given : Covers (E v) (nextDim u v)) :
    Entire.{w} (1+(nextDim u v:ℝ)/E v) := by
  obtain ⟨T₀,h⟩ := given
  let T := max T₀ (2*nextDim u v+1)
  let N := T^nextDim u v+20000000000000
  have size : 2*nextDim u v+1 ≤ T := le_max_right _ _
  have p : 0 < E v := by unfold E;omega
  have lo : 2*E v ≤ nextDim u v := by unfold E nextDim;omega
  have hi : nextDim u v ≤ 3*E v := by unfold E nextDim;omega
  have packs (t : ℕ) (ht : T ≤ t) :
      RotationPacking (2^(t^(E v))) (t^nextDim u v) (2^(t^(nextDim u v+E v))) :=
    one_rotation (h _ ((le_max_left _ _).trans ht)) pos ratio (size.trans ht)
  have low : (2:ℝ) ≤ (nextDim u v:ℝ)/E v :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast lo)
  have high : (nextDim u v:ℝ)/E v ≤ 3 :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hi)
  have lower : 51/25 ≤ 1+(nextDim u v:ℝ)/E v := by linarith only [low]
  have nn : 0 < 1+(nextDim u v:ℝ)/E v := by positivity
  have big : 20000000000000 ≤ N := Nat.le_add_left _ _
  have lev := Fractional.levels_wide p (by omega) hi le_rfl size
    (show T^nextDim u v ≤ N from Nat.le_add_right _ _) big packs
  have lm : 100 ≤ 4*N^2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) N;omega
  have abs : Certificate.{w} _ _ := lev.certificate_wide lm (by positivity) high
  obtain ⟨r,rp,ev⟩ := Ratio.relative_of_rotation p (by omega) hi le_rfl size packs lower
  obtain ⟨d,dp,f⟩ := Ratio.full_of_uniform nn rp ev
  obtain ⟨c,cp,g⟩ := f.complete lower (by linarith only [high]) dp
  refine ⟨_,c,fun β bp le => ⟨abs.lower ?_ bp le,g.certificate cp bp le⟩⟩
  exact (coefficient_small lm (by linarith only [low])).trans_lt (by norm_num)

theorem interval_at (seed : Covers 27188000 74767000) (step : Step) (m : ℕ) :
    Entire.{w} (4-1/(8*2^m:ℝ)) := by
  let a := 8*2^m
  let u := 6797*(a+50000)
  let v := 8*(2^m*u)
  have big : 50000 ≤ u := by unfold u;omega
  have dv : 6797 ∣ u := ⟨_,rfl⟩
  have eq : v = a*u := (Nat.mul_assoc 8 (2^m) u).symm
  have h : 8*u ≤ v := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have room : v ≤ u*u := eq.le.trans (Nat.mul_le_mul_right _ (by unfold u;omega))
  have r := iterate (P:=Covers) (fun _ hn => seed.inflate hn)
    (fun _ _ p q w => move step p q w) m big dv (rfl : v=8*(2^m*u)) room
  rw [← explicit_ratio m big (rfl : v=8*(2^m*u))]
  exact interval_of_cover big h r

/-- The discrete sequence is cofinal in the open interval. -/
theorem close_to_four {α : ℝ} (h : α < 4) :
    ∃ m : ℕ, α < 4-1/(8*2^m:ℝ) := by
  obtain ⟨m,mh⟩ := exists_nat_gt (1/(4-α))
  have l : (m:ℝ) < 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m))
  have z := (div_lt_iff₀ (sub_pos.mpr h)).mp (mh.trans l)
  have u : 1/(8*2^m:ℝ) < 4-α := (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [z])
  exact ⟨m,by linarith only [u]⟩

theorem interval_below (seed : Covers 27188000 74767000) (step : Step)
    {α : ℝ} (h : α < 4) : Entire.{w} α := by
  obtain ⟨m,hm⟩ := close_to_four h
  obtain ⟨c,d,all⟩ := interval_at.{w} seed step m
  exact ⟨c,d,fun β bp le => all β bp (le.trans hm.le)⟩

open Real

/-- The same lower bound above one threshold, with unit coefficient. -/
structure TailBound (α T : ℝ) : Prop where
  threshold : 2 < T
  series : ∀ {G : Type w} [Group G] (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ R : ℝ, T ≤ R → log ((ball A R).card:ℝ) ≤ (log R)^α →
      SeriesAt (ball A (R^(1/10:ℝ))) ⊤
  growth : ∀ {G : Type w} [Group G] (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ¬Group.IsVirtuallyNilpotent G → ∀ R : ℝ, T ≤ R → (log R)^α < log ((ball A R).card:ℝ)
  simple : ∀ {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ¬ IsMulCommutative G →
    ∀ R : ℝ, T ≤ R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      (log R)^α < log ((ball A R).card:ℝ)
  relative : ∀ {G : Type w} [Group G] (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ¬Group.IsVirtuallyNilpotent G → ∀ r R : ℝ, 1 ≤ r → T ≤ R/r →
      (log (R/r))^α < Ratio.between A r R
  simple_relative : ∀ {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ¬ IsMulCommutative G →
    ∀ r R : ℝ, 1 ≤ r → T ≤ R/r → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      (log (R/r))^α < Ratio.between A r R

theorem cost_eventually {c α β : ℝ} (cp : 0 < c) (gap : β < α) :
    ∃ t : ℝ, ∀ x : ℝ, t ≤ x → (log x)^β ≤ c * (log x)^α := by
  have dp := sub_pos.mpr gap
  refine ⟨exp ((1/c)^(1/(α-β))),?_⟩
  intro x h
  have p := log_le_log (exp_pos _) h
  rw [log_exp] at p
  have pos : 0 < log x := lt_of_lt_of_le (by positivity) p
  have z := rpow_le_rpow (by positivity) p dp.le
  rw [← rpow_mul (by positivity : (0:ℝ) ≤ 1/c),one_div (α-β),inv_mul_cancel₀ dp.ne',rpow_one] at z
  rw [show α = α-β+β by ring, rpow_add pos,← mul_assoc]
  exact le_mul_of_one_le_left (rpow_nonneg pos.le _)
    (by rw [mul_comm];exact (div_le_iff₀ cp).mp z)

/-- The epsilon form of the exponent limit. The threshold can depend on
epsilon. It is uniform in the group, the generating set and the two radii. -/
theorem tail_of_intervals (all : ∀ α : ℝ, α < 4 → Entire.{w} α) (ε : ℝ) (ep : 0 < ε) :
    ∃ T, TailBound.{w} (4-ε) T := by
  let α := 4-min (ε/2) 1
  have lt : α < 4 := by unfold α; have := lt_min (by linarith : 0 < ε/2) zero_lt_one;linarith
  have pos : 0 < α := by unfold α; linarith only [min_le_right (ε/2) 1]
  have gap : 4-ε < α := by unfold α;linarith only [ep,min_le_left (ε/2) 1]
  obtain ⟨c,d,cert⟩ := all α lt
  obtain ⟨a,q⟩ := cert α pos le_rfl
  obtain ⟨x,cost⟩ := cost_eventually a.positive gap
  have r := q.toRelativeCertificate
  obtain ⟨y,price⟩ := cost_eventually r.positive gap
  let T := max 3 (max x y)
  have big : 2 < T := lt_of_lt_of_le (by norm_num : (2:ℝ)<3) (le_max_left _ _)
  have lo : x ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hi : y ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨T,big,?_,?_,?_,?_,?_⟩
  · intro G _ A top R hr h
    exact a.series A top R (by linarith) (h.trans (cost R (lo.trans hr)))
  · intro G _ A top nv R hr
    exact (cost R (lo.trans hr)).trans_lt (a.growth A top nv R (by linarith))
  · intro G _ _ _ A top na R hr endpt
    exact (cost R (lo.trans hr)).trans_lt (a.simple A top na R (by linarith) endpt)
  · intro G _ A top nv u R hu hr
    exact (price _ (hi.trans hr)).trans_lt
      (r.growth_between A top nv hu ((le_div_iff₀ (by linarith : 0 < u)).mp (big.le.trans hr)))
  intro G _ _ _ A top na u R hu hr endpt
  exact (price _ (hi.trans hr)).trans_lt
    (r.simple_between A top na hu ((lt_div_iff₀ (by linarith : 0 < u)).mp (big.trans_le hr)) endpt)

/-- One loss function works for every group, marking and pair of radii.
The hypothesis at x is in fact valid simultaneously at all larger arguments. -/
structure SharedRate (ε : ℝ → ℝ) (T : ℝ) : Prop where
  threshold : 2 < T
  positive : ∀ x, 0 < ε x
  small : ∀ x, ε x ≤ 1
  decreasing : Antitone ε
  vanishing : ∀ δ : ℝ, 0 < δ → ∃ y, ∀ x ≥ y, ε x < δ
  bound : ∀ x ≥ T, ∃ t ≤ x, TailBound.{w} (4-ε x) t

theorem shared_rate_of_intervals (all : ∀ α : ℝ, α < 4 → Entire.{w} α) :
    ∃ (ε : ℝ → ℝ) (T : ℝ), SharedRate.{w} ε T := by
  classical
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0 < d n := by unfold d; positivity
  have anti : Antitone d := by
    intro m n h
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _)
  have gives (n : ℕ) := tail_of_intervals.{w} all (d n) (pos n)
  let s (n : ℕ) := Classical.choose (gives n)
  have hs (n : ℕ) : TailBound.{w} (4-d n) (s n) := Classical.choose_spec (gives n)
  let P (x : ℝ) (n : ℕ) := s n ≤ x
  let k (x : ℝ) := Nat.findGreatest (P x) ⌊x⌋₊
  have km : Monotone k := by
    intro x y h
    exact Nat.findGreatest_mono (P:=P x) (Q:=P y) (fun _ t => le_trans t h) (Nat.floor_mono h)
  refine ⟨fun x => d (k x),s 0,(hs 0).threshold,fun x => pos (k x),?_,?_,?_,?_⟩
  · intro x
    exact (anti (Nat.zero_le _)).trans (by norm_num [d])
  · intro x y h
    exact anti (km h)
  · intro δ hp
    obtain ⟨n,hi⟩ := exists_nat_gt (1/δ)
    have hi' := (div_lt_iff₀ hp).mp hi
    have dn : d n < δ := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by
      linarith only [hi',hp])
    refine ⟨max (n:ℝ) (s n),?_⟩
    intro x hx
    have nx : n ≤ ⌊x⌋₊ := Nat.le_floor ((le_max_left _ _).trans hx)
    exact (anti (Nat.le_findGreatest (P:=P x) nx ((le_max_right _ _).trans hx))).trans_lt dn
  intro x e
  have ok : P x (k x) := Nat.findGreatest_spec (P:=P x) (Nat.zero_le _) e
  exact ⟨_,ok,hs (k x)⟩

theorem SharedRate.diameter {ε : ℝ → ℝ} {T : ℝ} (s : SharedRate.{w} ε T)
    {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬IsMulCommutative G)
    (h : T ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      (log ((Nat.card G:ℝ)/A.card))^(1/(4-ε ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ))) := by
  classical
  let D : ℝ := (SimpleGraph.mulCayley (A:Set G)).diam
  let := Fintype.ofFinite G
  have dp : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2).trans (s.threshold.le.trans h)
  have hp : 0 < 4-ε D := by linarith only [s.small D]
  obtain ⟨t,ht,b⟩ := s.bound D h
  have e := b.simple_relative A top na 1 D le_rfl (by simpa using ht) le_rfl
  rw [div_one] at e
  have ap : 0 < (A.card:ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra! z
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero z)
    simp [emp] at top
  have sub : A ⊆ ball A 1 := by simpa [ball] using mark_sub A
  have smaller : Ratio.between A 1 D ≤ log ((Nat.card G:ℝ)/A.card) := by
    rw [Nat.card_eq_fintype_card]
    exact log_le_log (div_pos (ball_pos _ _) (ball_pos _ _))
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (ball_pos A 1).le).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ap (Nat.cast_le.mpr (card_le_card sub))))
  have z := log_nonneg dp
  have u := rpow_lt_rpow (rpow_nonneg z _) (e.trans_le smaller)
    (by positivity : 0 < 1/(4-ε D))
  rwa [← rpow_mul z,mul_one_div_cancel hp.ne',rpow_one] at u

end Growth.Uniform
end
