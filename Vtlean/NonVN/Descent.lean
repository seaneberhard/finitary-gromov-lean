import Vtlean.NonVN.Reduction
import Vtlean.NonVN.Calibration
import Vtlean.NonVN.Endgame

/-!
# Simultaneous descent by a sum of log volumes

The outer induction measures the floor of the actual radius. The inner
induction uses the floor of the unnormalized potential. Both measures
decrease by at least one when called recursively.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {C c T b L d x : ℝ} {k : ℕ} {S U : Finset G}

structure Setup (C c T b L d : ℝ) (k : ℕ) : Prop where
  cal : Calibration C c T b
  large : 200 ≤ L
  degree : 1 ≤ d
  dL : d ≤ L
  fixed : k = windows C d
  failure : d * (ell L)^4 ≤ b*L

/-- Keep the *unnormalized* sum of log volumes. Initially it is at most
k d L. Every unit of log radius spent is charged at least 2 k d. -/
structure Stage (S : Finset G) (x L d : ℝ) (k : ℕ) : Prop where
  gen : Subgroup.closure (S : Set G) = ⊤
  le : x ≤ L
  outer : volume S (exp x) ≤ d*L
  reserve : potential S k x + 2*k*d*(L-x) ≤ k*(d*L)

theorem Stage.half (s : Stage S x L d k) (hd : 1 ≤ d) (hk : 1 ≤ (k : ℝ)) :
    L/2 ≤ x := by
  have hp : 0 < (k : ℝ) * d := mul_pos (by linarith) (by linarith)
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith [s.reserve, potential_nonneg S k x]

theorem Stage.shrink (s : Stage S x L d k)
    (hg : Subgroup.closure (U : Set G) = ⊤) (h : ∀ r, ball U r ⊆ ball S r) :
    Stage U x L d k :=
  ⟨hg,s.le,(volume_le (h _)).trans s.outer,
    (add_le_add_left (potential_mono h) _).trans s.reserve⟩

theorem floor_drop {p q : ℝ} (hp : 0 ≤ p) (h : p + 1 ≤ q) : ⌊p⌋₊ < ⌊q⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_succ]
  linarith [Nat.floor_le hp]

/-- All the information needed for one iteration after shrinking the marking. -/
structure Iteration (S : Finset G) (x C c T b L d : ℝ) (k : ℕ) where
  j : Fin k
  D : ℕ
  W : ℝ
  data : ReductionData S x C c j D W
  pos : 1 ≤ W
  le : 2*W ≤ x
  smaller : ⌊exp W⌋₊ < ⌊exp L⌋₊
  lt : C * (D : ℝ)^2 < growthTerm b (exp W)
  spend : 2*k*d*(1000*W) ≤ c * D * x / k

theorem Setup.iteration (a : Setup C c T b L d k) (hred : WordReduction.{u} C c)
    (s : Stage S x L d k) (hsym : ∀ g ∈ S, g⁻¹ ∈ S) (hne : 1 ∉ S)
    (hcard : (S.card : ℝ) ≤ 4*(d*L)) (hfull : ¬ ∀ z, z ∈ ball S (exp x)) :
    Nonempty (Iteration S x C c T b L d k) := by
  have hC := a.cal.one
  have hd := a.degree
  have hL := a.large
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨hk1,hk2,hk3⟩ := a.cal.wide hd a.dL a.fixed
  have hx := s.half hd hk1
  have hx0 : 0 < x := by linarith
  have hV : x ≤ d*L := by nlinarith [s.le]
  have hdeg : C*(d*L/x) ≤ 2*C*d := by
    rw [← mul_div_assoc, div_le_iff₀ hx0]
    have h := mul_le_mul_of_nonneg_left hx (by nlinarith : 0 ≤ C*d)
    nlinarith
  have hlog : log (C*(d*L/x)) ≤ k :=
    (Real.log_le_log (by positivity) hdeg).trans hk2
  have hnonempty : 4*log (C*(2+d*L)) ≤ x/(4000*k) :=
    (a.cal.window_lower hd a.dL (D := 1) le_rfl).1.trans
      (a.cal.window_upper hd hL0 hx le_rfl (by nlinarith) hk1 hk3 a.failure)
  have hs : ¬ ∀ z, z ∈ ball S (exp (2/5*x)) :=
    fun he => hfull fun z => ball_mono (Real.exp_le_exp.mpr (by linarith)) (he z)
  obtain ⟨j,D,hD,hbd,valid⟩ := hred S x (d*L) k s.gen hsym hne hx0 hV s.outer
    (by linarith) hs hk1 hlog hnonempty
  obtain ⟨hlo,hw⟩ := a.cal.window_lower hd a.dL hD
  have hup := a.cal.window_upper hd hL0 hx hD (hbd.trans hdeg) hk1 hk3 a.failure
  obtain ⟨r⟩ := valid _ hlo hup
  have hwx : 2 * logW T L D ≤ x := by
    have := (le_div_iff₀ (by linarith : 0 < 4000*(k:ℝ))).mp hup
    nlinarith
  exact ⟨j,D,logW T L D,r,hw,hwx,smaller_radius hL s.le hk1 hw hup,
    a.cal.quotient_bound hD hw (by linarith [s.le]),
    a.cal.spend hd hL0 hx hD hk1 hk3 a.failure⟩

theorem Iteration.advance (a : Setup C c T b L d k) (s : Stage S x L d k)
    (it : Iteration S x C c T b L d k) :
    Stage it.data.T (x - 1000*it.W) L d k ∧
    potential it.data.T k (x - 1000*it.W) + 1 ≤ potential S k x := by
  have drop := it.spend.trans it.data.potential_drop
  have hW := it.pos
  have hd := a.degree
  have hk := (a.cal.wide hd a.dL a.fixed).1
  have hkd : 1 ≤ (k : ℝ)*d := one_le_mul_of_one_le_of_one_le hk hd
  have hunit := mul_le_mul_of_nonneg_right hkd (show 0 ≤ it.W by linarith)
  refine ⟨⟨it.data.gen,by linarith [s.le],it.data.outer.trans s.outer,?_⟩,?_⟩
  · linarith [s.reserve]
  · linarith

/-- Simultaneous hypothesis over groups and real radii. -/
def Earlier (b L : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] (S : Finset G) (R : ℝ),
    ⌊R⌋₊ < ⌊exp L⌋₊ → Subgroup.closure (S : Set G) = ⊤ → 1 < R →
    volume S R < growthTerm b R → HasSeries (ball S R)

theorem Iteration.lift (it : Iteration S x C c T b L d k) (s : Stage S x L d k)
    (ih : Earlier.{u} b L)
    (ht : HasSeries (ball it.data.T (exp (x - 1000*it.W)))) :
    HasSeries (ball S (exp x)) := by
  have hN := it.data.normal
  apply it.data.splice (by linarith [it.pos]) it.le _ ht
  refine ih _ _ it.smaller (map_gen _ (QuotientGroup.mk'_surjective _) s.gen)
    (Real.one_lt_exp_iff.mpr (by linarith [it.pos])) ?_
  exact it.data.quotient.trans_lt it.lt

theorem descend (a : Setup C c T b L d k) (hred : WordReduction.{u} C c)
    (earlier : Earlier.{u} b L) (n : ℕ) :
    ∀ {G : Type u} [Group G] (S : Finset G) (x : ℝ),
      Stage S x L d k → ⌊potential S k x⌋₊ = n → HasSeries (ball S (exp x)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G inst S x s heq
    by_cases hfull : ∀ z, z ∈ ball S (exp x)
    · exact full_series hfull
    have hd := a.degree
    have hk := (a.cal.wide hd a.dL a.fixed).1
    have hx := s.half hd hk
    have hmass : 0 ≤ d*L := by nlinarith [a.large]
    obtain ⟨U,hg,hs,he,hc,hballs⟩ := shrink_generators s.gen hmass
      (enough_radius hd a.dL a.large hx) s.outer
    have su := s.shrink hg hballs
    have hnf : ¬ ∀ z, z ∈ ball U (exp x) := fun h => hfull fun z => hballs _ (h z)
    obtain ⟨it⟩ := a.iteration hred su hs he hc hnf
    obtain ⟨s',hdp⟩ := it.advance a su
    have hr : ⌊potential it.data.T k (x - 1000*it.W)⌋₊ < n :=
      heq ▸ floor_drop (potential_nonneg _ _ _) (hdp.trans (potential_mono hballs))
    have hchild := ih _ hr _ _ s' rfl
    exact Spans.mono (it.lift su earlier hchild) (hballs _)

theorem full_induction (a : Calibration C c T b) (hred : WordReduction.{u} C c)
    (n : ℕ) : ∀ {G : Type u} [Group G] (S : Finset G) (R : ℝ),
      ⌊R⌋₊ = n → Subgroup.closure (S : Set G) = ⊤ → 1 < R →
      volume S R < growthTerm b R → HasSeries (ball S R) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G inst S R hn hS hR hs
    by_cases hfull : ∀ z, z ∈ ball S R
    · exact full_series hfull
    let L := log R
    let d := degree S R
    let k := windows C d
    have hpos : 0 < L := Real.log_pos hR
    have hd : 1 ≤ d := degree_ge_one hS hfull hR
    have hdf : d < b*L := direct_failure hR a.pos.le hs
    have hc := mul_le_mul_of_nonneg_right a.small hpos.le
    have hL : 200 ≤ L := by linarith
    have hdL : d ≤ L := by linarith
    have hf : d * (ell L)^4 ≤ b*L :=
      ((lt_div_iff₀ (pow_pos (ell_pos hpos.le) 4)).mp (degree_lt hR hs)).le
    have setup : Setup C c T b L d k := ⟨a,hL,hd,hdL,rfl,hf⟩
    have e : exp L = R := Real.exp_log (by linarith : 0 < R)
    have hvol : volume S (exp L) ≤ d*L := by
      rw [e]
      exact (degree_mul S hR).ge
    have s : Stage S L L d k := ⟨hS,le_rfl,hvol,by
      simpa using (potential_le (k := k) hpos.le hvol)⟩
    have earlier : Earlier.{u} b L := by
      intro H i T' r' hr hg h1 h2
      rw [e,hn] at hr
      exact ih _ hr T' r' rfl hg h1 h2
    rw [← e]
    exact descend setup hred earlier _ S L s rfl

theorem full_series_of_reduction (a : Calibration C c T b) (hred : WordReduction.{u} C c) :
    FullRadiusSeries.{u} b :=
  fun S R => full_induction a hred _ S R rfl

/-- Every geometric reduction with absolute constants yields Proposition 1.4. -/
theorem short_series_of_reduction (hC : 1 ≤ C) (hc : 0 < c)
    (hred : WordReduction.{u} C c) :
    ∃ b : ℝ, 0 < b ∧ ShortSeries.{u} b := by
  obtain ⟨T,b,a⟩ := calibrate hC hc
  exact ⟨b/100,div_pos a.pos (by norm_num),shorten a.pos (full_series_of_reduction a hred)⟩

/-- The complete implication. Both substantive mathematical inputs are explicit. -/
theorem of_reduction_and_cyclic {C' : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hred : WordReduction.{u} C c) (hC' : 1 ≤ C') (hST : CyclicExtension.{u} C') : Target.{u} := by
  obtain ⟨b,hb,hs⟩ := short_series_of_reduction hC hc hred
  exact of_short_and_cyclic hb hC' hs hST

/-- Explicit spelling of the conditional conclusion, for independent type audits. -/
theorem nonVN_growth_of_reduction_and_cyclic {C' : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hred : WordReduction.{u} C c) (hC' : 1 ≤ C') (hST : CyclicExtension.{u} C') :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ Group.IsVirtuallyNilpotent G →
        ∀ R : ℝ, 1 ≤ R →
          b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4 ≤
            Real.log ((ball S R).card : ℝ) :=
  of_reduction_and_cyclic hC hc hred hC' hST

end Vtlean.NonVN
