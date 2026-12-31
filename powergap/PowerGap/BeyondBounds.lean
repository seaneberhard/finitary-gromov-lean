/- Growth project. Consequences of the generalized short-series criterion.
   Apache-2.0. -/
module
public import PowerGap.BeyondTransfer
public import PowerGap.Certificate
public import PowerGap.RatioBetween
public import PowerGap.BeyondQuotients
public import PowerGap.BeyondDescent
public import PowerGap.BeyondConflict
public import PowerGap.RatioDiameterConsequences

@[expose] public noncomputable section
namespace Growth.SeriesOutput
open BGT.Gap BGT.Gap.Power Finset Subgroup Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 970000
open LiftSeries SmallReserve MinimalVolume ActionMarking RestrictInner
variable {G : Type} [Group G] {S : Finset G} {v u α β c R : ℝ} {D : ℕ}
theorem full (h : Good v α) (s : Alphabet S) (l : v ≤ u)
    (p : 0 ≤ u) (small : mass S D ≤ u^α) (room : (4:ℝ)^100*exp u ≤ D) :
    ShortChain (S^D) (gen S) := by
  let : DecidableEq (gen S) := Classical.typeDecidableEq _
  have e : Eligible (generators S) D v α u :=
    ⟨alphabet s,full_gen S,l,by rwa [mass_exact],fresh p room⟩
  have f : SeriesAt ((generators S)^(D/2)) ⊤ := h _ _ _ _ _ e
  have g := f.map (gen S).subtype
  rw [image_pow,back,← MonoidHom.range_eq_map,Subgroup.range_subtype] at g
  exact short_of_series (g.mono (pow_subset_pow_right s.unit (by omega)))
    (one_mem_pow s.unit)

theorem adequate (large : (20000:ℝ) ≤ log R)
    (room : 4*exp ((3/40:ℝ)*log R) ≤ (⌊R^((1:ℝ)/10)⌋₊:ℝ)) :
    (4:ℝ)^100*exp ((1/20:ℝ)*log R) ≤ (⌊R^((1:ℝ)/10)⌋₊:ℝ) := by
  have m := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  have k := exp_le_exp.mpr
    (show 100*log 4+(1/20)*log R ≤ 3/40*log R by linarith only [m,large])
  rw [exp_add,show (100:ℝ) = ↑(100:ℕ) by norm_num,exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 4)] at k
  exact k.trans (by linarith only [room,exp_pos ((3/40)*log R)])
end Growth.SeriesOutput
end
@[expose] public noncomputable section
namespace Growth.SeriesOutput
open BGT.Gap BGT.Gap.Power Finset Subgroup Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 970000
open LiftSeries SmallReserve MinimalVolume ActionMarking RestrictInner
variable {G : Type} [Group G] {S : Finset G} {v u α β c R : ℝ} {D : ℕ}
theorem reduce (h : Good v α) (hp : 0 < α) :
    ∃ c > 0, ∀ᶠ R : ℝ in atTop, Ratio.Uniform α c R := by
  let a := (1/20:ℝ)
  have ap : 0 < a := by unfold a;norm_num
  let c := a^α/2
  have cp : 0 < c := by unfold c;positivity
  refine ⟨c,cp,?_⟩
  have large := ((tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (100/c))
  filter_upwards [large,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 20000 (v/a))),
    fresh_room (by norm_num : (0:ℝ) < 1/10) (by norm_num : (3:ℝ)/40 < 1/10),
    eventually_ge_atTop (1:ℝ)] with R lg logR room big
  change 100/c ≤ (log R)^α at lg
  have low := (le_max_left _ _).trans logR
  have lo : 1 ≤ log R := by linarith
  have up : 0 ≤ log R := by linarith
  have bound : v ≤ a * log R := by
    rw [mul_comm]
    exact (div_le_iff₀ ap).mp ((le_max_right _ _).trans logR)
  have pos := mul_nonneg ap.le up
  have spare : 100 ≤ c*(log R)^α := by rw [mul_comm];exact (div_le_iff₀ cp).mp lg
  intro β _ le K g d X s sz
  have dd : d = Classical.typeDecidableEq K := Subsingleton.elim _ _
  subst d
  have massR : mass X ⌊R⌋₊ ≤ (a*log R)^α := by
    rw [mass_eq s,Real.mul_rpow ap.le up]
    have m : Ratio.rel X R ≤ c*(log R)^α := sz.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le lo le) cp.le)
    change 100+Ratio.rel X R ≤ _
    unfold c at spare m
    linarith only [spare,m]
  have sub := Nat.floor_mono (tenth_le big)
  exact full h s bound pos ((mass_mono s sub).trans massR) (adequate low room)
end Growth.SeriesOutput
end
@[expose] public noncomputable section
namespace Growth.SeriesOutput
open BGT.Gap BGT.Gap.Power Finset Subgroup Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 970000
open LiftSeries SmallReserve MinimalVolume ActionMarking RestrictInner
variable {G : Type} [Group G] {S : Finset G} {v u α β c R : ℝ} {D : ℕ}
theorem complete (h : Good v α) (low : 51/25 ≤ α) (up : α ≤ 5) :
    ∃ c > 0, Ratio.Complete α c := by
  have ap : 0 < α := by linarith
  obtain ⟨c,p,e⟩ := reduce h ap
  obtain ⟨d,q,f⟩ := Ratio.full_of_uniform ap p e
  exact f.complete_five low up q
end Growth.SeriesOutput
end
@[expose] public noncomputable section
namespace Growth.AbsoluteOutput
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 790000
universe w
variable {G : Type w} [Group G] {A : Finset G} {α β c d R v : ℝ}
theorem smaller (A : Finset G) (R : ℝ) :
    Ratio.logRatio A R ≤ log ((ball A R).card:ℝ) := by
  have p : 0 < ((marking A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  rw [Ratio.logRatio,log_div (ball_pos _ _).ne' p.ne']
  exact sub_le_self _ (log_natCast_nonneg _)

theorem initial [Nontrivial G] (top : Subgroup.closure (A:Set G) = ⊤)
    (hp : 0 < α) (hr : 1 ≤ R) (low : R ≤ 1024) (p : 0 < c)
    (tiny : c*1024^α ≤ 1/4) : c*(log R)^α < log ((ball A R).card:ℝ) := by
  have l : (1:ℝ)/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have b : log R ≤ 1024 := by linarith only [low,log_le_sub_one_of_pos (by linarith : 0 < R)]
  have u := (mul_le_mul_of_nonneg_left (rpow_le_rpow (log_nonneg hr) b hp.le) p.le).trans tiny
  exact (show c*(log R)^α < log 2 by linarith only [u,l]).trans_le
    (log_le_log (by norm_num) (ball_two top hr))

theorem transfer (le : c ≤ d) (hr : 1 ≤ R) :
    c*(log R)^α ≤ d*(log R)^α :=
  mul_le_mul_of_nonneg_right le (rpow_nonneg (log_nonneg hr) _)
end Growth.AbsoluteOutput
end
@[expose] public noncomputable section
namespace Growth.AbsoluteOutput
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 790000
universe w
variable {G : Type w} [Group G] {A : Finset G} {α β c d R v : ℝ}
theorem absolute (h : Ratio.RelativeCertificate.{w} α d)
    (hp : 0 < α) (p : 0 < c) (le : c ≤ d) (tiny : c*1024^α ≤ 1/4) :
    Certificate.{w} α c where
  positive := p
  series := by
    intro G _ A top R hr cap
    rcases le_total 1024 R with big|small
    · have z := ((smaller A R).trans cap).trans (transfer le hr)
      exact (h.small A top (by linarith : 2 ≤ R) z).short big
    cases subsingleton_or_nontrivial G with
    | inl _ =>
      have e : (⊥ : Subgroup G) = ⊤ :=
        top_unique fun x _ => mem_bot.mpr (Subsingleton.elim _ _)
      rw [← e]
      exact .start
    | inr _ => exact False.elim ((initial top hp hr small p tiny).not_ge cap)
  growth := by
    intro G _ A top nv R hr
    rcases le_total 1024 R with big|small
    · exact (transfer le hr).trans_lt ((h.growth A top nv (by linarith : 2 ≤ R)).trans_le
        (smaller A R))
    cases subsingleton_or_nontrivial G with
    | inl _ => exact False.elim (nv ⟨⊥,inferInstance,inferInstance⟩)
    | inr _ => exact initial top hp hr small p tiny
  simple := by
    intro G _ _ _ A top na R hr e
    rcases le_total 1024 R with big|small
    · exact (transfer le hr).trans_lt ((h.simple A top na (by linarith : 2 < R) e).trans_le
        (smaller A R))
    exact initial top hp hr small p tiny
end Growth.AbsoluteOutput
end
@[expose] public noncomputable section
namespace Growth.AbsoluteOutput
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 790000
universe w
variable {G : Type w} [Group G] {A : Finset G} {α β c d R v : ℝ}
theorem choose (hp : 0 < α) (p : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ d ∧ c < 1/2 ∧ c*1024^α ≤ 1/4 := by
  have m : 0 < (1024:ℝ)^α := by positivity
  let c := min d (1/4/1024^α)
  have low : 1 ≤ (1024:ℝ)^α := one_le_rpow (by norm_num) hp.le
  have a : 0 < c := lt_min p (by positivity)
  have b : c*(1024:ℝ)^α ≤ 1/4 := (le_div_iff₀ m).mp (min_le_right ..)
  have t : c ≤ 1/4 := (le_mul_of_one_le_right a.le low).trans b
  exact ⟨c,a,min_le_left ..,by linarith,b⟩
end Growth.AbsoluteOutput
end
@[expose] public noncomputable section
namespace Growth.CommonOutput
open BGT.Gap BGT.Gap.Power Finset Subgroup Real
open scoped Classical Pointwise
set_option maxHeartbeats 790000
universe w
variable {G : Type w} [Group G] {A : Finset G} {α β c d R v : ℝ}
open MinimalVolume
theorem common (h : Good v α) (low : 51/25 ≤ α) (up : α ≤ 5) :
    ∃ c d, 0 < c ∧ 0 < d ∧
      ∀ β : ℝ, 0 < β → β ≤ α →
        Certificate.{w} β c ∧ Ratio.CompleteCertificate.{w} β d := by
  have hp : 0 < α := by linarith
  obtain ⟨d,p,k⟩ := SeriesOutput.complete h low up
  obtain ⟨c,q,le,small,tiny⟩ := AbsoluteOutput.choose hp p
  have a := AbsoluteOutput.absolute
    (Ratio.Complete.certificate.{w} k p hp le_rfl).toRelativeCertificate hp q le tiny
  exact ⟨c,d,q,p,fun β bp b => ⟨a.lower small bp b,k.certificate p bp b⟩⟩
end Growth.CommonOutput
end


/- Growth project. Excluding the marked model and deducing common growth from the packing inputs.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MarkedContradiction
open BGT.Gap BGT.Gap.Power
open MinimalVolume OrbitWindow MarkedTests LabelledMotion
open scoped Classical Pointwise LabelledMotion
set_option exponentiation.threshold 2000000000
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
universe w
variable {α : ℝ} {i : ℕ} {c : Window} {G E : Type} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {D e L j : ℕ} {R : Finset (Word G E)}
theorem excludes (m : Marked c S D e L j E R) : False := by
  obtain ⟨Y,v,B,l,s,f,p,u,Q,V,L₀,d,t,z⟩ := SteeringConclusion.conclusion m
  exact MomentConclusion.exclude m.model (LiftedWindow.input m l s f p u d t z) (fun _ e => e)

theorem criterion (base : Uniform.Covers 27188000 74767000) (step : Uniform.Step)
    (pilot : Uniform.Pilot i) (lo : 4 ≤ α) (hi : α ≤ 40000001/10^7) :
    ∃ v, Good v α := by
  by_contra h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,m⟩ := MarkedTests.examples base step pilot lo hi h
  exact excludes m

theorem common (base : Uniform.Covers 27188000 74767000) (step : Uniform.Step)
    (pilot : Uniform.Pilot i) (lo : 4 ≤ α) (hi : α ≤ 40000001/10^7) :
    ∃ c d, 0 < c ∧ 0 < d ∧ ∀ β : ℝ, 0 < β → β ≤ α →
      Certificate.{w} β c ∧ Ratio.CompleteCertificate.{w} β d := by
  obtain ⟨v,h⟩ := criterion base step pilot lo hi
  exact CommonOutput.common.{w} h (by linarith only [lo]) (by linarith only [hi])
end Growth.MarkedContradiction
end

/- Growth project. Absolute, relative and diameter conclusions with the same two constants.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CommonEstimates
open BGT.Gap.Power Real
universe w
variable {α c d : ℝ} {i : ℕ}
structure Bounds (α c d : ℝ) : Prop where
  absolute : Certificate.{w} α c
  relative : Ratio.CompleteCertificate.{w} α d
  growth_between : ∀ {G : Type w} [Group G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ¬Group.IsVirtuallyNilpotent G →
    ∀ {r R : ℝ}, 1 ≤ r → 2*r ≤ R →
      d*(log (R/r))^α < log (((ball A R).card:ℝ)/(ball A r).card)
  simple_between : ∀ {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ¬ IsMulCommutative G →
    ∀ {r R : ℝ}, 1 ≤ r → 2*r < R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      d*(log (R/r))^α < log (((ball A R).card:ℝ)/(ball A r).card)
  diameter : ∀ {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ¬ IsMulCommutative G →
    2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
        (d⁻¹*log ((Nat.card G:ℝ)/A.card))^(1/α)
  diameter_all : ∀ {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ¬ IsMulCommutative G →
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
      max 2 (exp ((d⁻¹*log ((Nat.card G:ℝ)/A.card))^(1/α)))

theorem extract (hp : 0 < α) (a : Certificate.{w} α c)
    (h : Ratio.CompleteCertificate.{w} α d) : Bounds.{w} α c d := by
  have b := h.toRelativeCertificate
  refine ⟨a,h,?_,?_,?_,?_⟩
  · intro G g A t n r R p q
    exact b.growth_between A t n p q
  · intro G g f s A t n r R p q e
    exact b.simple_between A t n p q e
  · intro G g f s A t n e
    rw [←div_eq_inv_mul]
    exact b.diameter_generators hp A t n e
  intro G g f s A t n
  rw [←div_eq_inv_mul]
  exact b.diameter_generators_all hp A t n

theorem interval (base : Uniform.Covers 27188000 74767000) (step : Uniform.Step)
    (pilot : Uniform.Pilot i) :
    ∃ c d, 0 < c ∧ 0 < d ∧ ∀ α : ℝ, 0 < α → α ≤ 40000001/10000000 →
      Bounds.{w} α c d := by
  obtain ⟨c,d,p,q,h⟩ := MarkedContradiction.common.{w} (α:=40000001/10000000)
    base step pilot (by norm_num) (by norm_num)
  exact ⟨c,d,p,q,fun α u v => extract u (h α u v).1 (h α u v).2⟩

theorem reciprocal :
    (1:ℝ)/(40000001/10000000) = 10000000/40000001 ∧ (10000000:ℝ)/40000001 < 1/4 := by
  norm_num
end Growth.CommonEstimates
end
