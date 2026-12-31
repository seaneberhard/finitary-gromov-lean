/- Consequences valid up to any common endpoint supplied by a relative certificate.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiniteExamples
public import PowerGap.FiniteBoundary
public import PowerGap.FiniteFamilies
public import PowerGap.FiniteProfiles

/- Upgrade the whole finite group theory to any available uniform endpoint. -/
@[expose] public noncomputable section
namespace Growth.FiniteCriteria
open Growth.SubnormalBound Growth.KernelGrowth
open BGT.Gap.Power BGT.Gap.Power.Ratio Real
universe u
variable {P : Family.{u}} {α β c d γ : ℝ}

/-- All subnormal bounds, including the version with kernel in the ball.
    The same d applies to all exponents and all choices of m. -/
structure Uniform (β d : ℝ) : Prop where
  high : 4 ≤ β
  positive : 0 < d
  estimates : ∀ α : ℝ, 0 < α → α ≤ β → Estimates.{u} α d
  localized : ∀ α : ℝ, 0 < α → α ≤ β → Growth.LocalSections.Estimates.{u} α d

/-- One common constant suffices for both formulations. -/
theorem transfer (high : 4 ≤ β) (cp : 0 < c)
    (f : ∀ α : ℝ, 0 < α → α ≤ β → RelativeCertificate.{u} α c) :
    ∃ d, Uniform.{u} β d := by
  have bp : 0 < β := by linarith
  obtain ⟨d,dp,s⟩ := Growth.SubnormalBound.transfer bp cp f
  obtain ⟨e,ep,t⟩ := Growth.LocalSections.transfer bp cp f
  refine ⟨min d e,high,lt_min dp ep,?_,?_⟩
  · intro α ap ab
    have a := s α ap ab
    refine ⟨ap,lt_min dp ep,(min_le_left _ _).trans_lt a.small,?_⟩
    intro G _ m pos b A top q big cap
    have u : 0 ≤ height (q/m) := zero_le_one.trans (le_max_left _ _)
    exact a.early pos b A top big
      (cap.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (rpow_nonneg u _)))
  intro α ap ab
  have a := t α ap ab
  refine ⟨ap,lt_min dp ep,(min_le_right _ _).trans_lt a.small,?_⟩
  intro G _ _ m pos A top q big b cap
  have u : 0 ≤ height (q/m) := zero_le_one.trans (le_max_left _ _)
  exact a.early pos A top big b
    (cap.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg u _)))

def Range (P : Family.{u}) (β : ℝ) : Prop :=
  ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ β →
    ∀ {G : Type u} [Group G] [Finite G], P G → Ordinary G α d

theorem restrict (b : 4 ≤ β) (h : Range P β) : FullRange P := by
  obtain ⟨c,cp,f⟩ := h
  intro δ _ u
  exact ⟨c,cp,fun α ap le => f α ap (le.trans (u.le.trans b))⟩

theorem below (s : Uniform.{u} β d) (γ : ℝ) (_ : 0 < γ) (g : γ < 4) :
    ∃ c > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ γ → Estimates.{u} α c :=
  ⟨d,s.positive,fun α ap le => s.estimates α ap (le.trans (g.le.trans s.high))⟩

theorem bounded (s : Uniform.{u} β d)
    (b : ∃ m : ℕ, 0 < m ∧ UniformBound P m) : Range P β := by
  obtain ⟨m,pos,f⟩ := b
  refine ⟨adjusted β d m,adjust_pos s.positive pos,?_⟩
  intro α ap ab G _ _ h
  exact ordinary (s.estimates α ap ab) ab pos (f h)

theorem anabelian (s : Uniform.{u} β d) :
    Range.{u} (fun G _ => Anabelian G) β := by
  refine bounded s ⟨1,by decide,?_⟩
  intro G _ _ h
  exact anabelian_iff.mp h

theorem diameter (s : Uniform.{u} β d)
    (ap : 0 < α) (ab : α ≤ β)
    {G : Type u} [Group G] [Finite G] (b : Anabelian G)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (big : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      (d⁻¹ * log ((Nat.card G:ℝ)/A.card))^(1/α) :=
  anabelian_diameter (s.estimates α ap ab) b A top big

theorem normal_families (s : Uniform.{u} β d) (cl : Inherited P) :
    ((∃ m : ℕ, 0 < m ∧ UniformBound P m) ↔ Range P β) ∧
    (Range P β ↔ RelativeSaving P) := by
  obtain ⟨e,f⟩ := normal_criterion cl (below s)
  have v : Range P β ↔ FullRange P :=
    ⟨restrict s.high,fun h => bounded s (e.mpr h)⟩
  exact ⟨e.trans v.symm,v.trans f⟩

theorem closed_families (s : Uniform.{u} β d) (cl : Closed P) :
    ((∃ m : ℕ, 0 < m ∧ CyclicOrders P m) ↔ ∃ m : ℕ, 0 < m ∧ UniformBound P m) ∧
    ((∃ m : ℕ, 0 < m ∧ UniformBound P m) ↔ Range P β) ∧
    (Range P β ↔ DiameterSaving P) := by
  obtain ⟨a,e,f⟩ := Growth.SubnormalBound.criterion cl (below s)
  have v : Range P β ↔ FullRange P :=
    ⟨restrict s.high,fun h => bounded s (e.mpr h)⟩
  exact ⟨a,e.trans v.symm,v.trans f⟩

theorem sharp_tests (s : Uniform.{u} β d) (cl : Inherited P) :
    (Range P β ↔ ∃ k : ℕ, 2 ≤ k ∧ Growth.CycleTest.Radius P k) ∧
    (Range P β ↔ Growth.CycleTest.Saving P) := by
  obtain ⟨e,f⟩ := Growth.CycleTest.criterion cl (below s)
  have v : Range P β ↔ FullRange P :=
    ⟨restrict s.high,fun h => bounded s ((normal_criterion cl (below s)).1.mpr h)⟩
  exact ⟨v.trans e,v.trans f⟩

theorem affine (s : Uniform.{0} β d) :
    Range Growth.AffinePlane.family β ∧ ∀ m, ¬ UniformBound Growth.AffinePlane.family m := by
  refine ⟨⟨adjusted β d 14,adjust_pos s.positive (by decide),?_⟩,Growth.AffinePlane.unbounded⟩
  intro α ap ab G _ _ h
  obtain ⟨p,t,hp,f,sf⟩ := h
  have big : 4 ≤ Nat.card (ZMod p) := by rw [Nat.card_eq_fintype_card,ZMod.card];omega
  exact Growth.AffinePlane.all_quotients big (s.estimates α ap ab) ab sf

open Growth.AbsoluteFamily (DiameterAt OrderControl KernelControl GrowthAt)
open Growth.GeneratorLoss (Regular Control Diameter TwoRadius)

theorem absolute_families (s : Uniform.{u} β d) (cl : Inherited P) (a : 1 < α) (up : α ≤ β) :
    (DiameterAt P α ↔ OrderControl P α) ∧ (OrderControl P α ↔ KernelControl P α) ∧
    (KernelControl P α ↔ GrowthAt P α) ∧ (GrowthAt P α ↔ DiameterAt P α) :=
  Growth.AbsoluteFamily.criterion cl a (s.localized α (zero_lt_one.trans a) up)

theorem generator_loss (s : Uniform.{u} β d) (cl : Inherited P) (a : 1 < α) (up : α ≤ β)
    {F : ℝ → ℝ} (reg : Regular α F) :
    (Control P F ↔ TwoRadius P α F) ∧ (TwoRadius P α F ↔ Diameter P α F) ∧
    (Diameter P α F ↔ Control P F) :=
  Growth.GeneratorLoss.criterion cl a (s.localized α (zero_lt_one.trans a) up) reg

theorem exact_threshold (s : Uniform.{0} β d) (a : 1 < α) (up : α ≤ β) :
    ∃ P : Family.{0}, Inherited P ∧
      (∀ {G : Type} [Group G], P G → Finite G ∧ ⁅commutator G,commutator G⁆ = ⊥) ∧
      GrowthAt P α ∧ DiameterAt P α ∧
      ∀ γ : ℝ, α < γ → ¬ DiameterAt P γ ∧ ¬ GrowthAt P γ :=
  Growth.BinaryKernel.threshold a (s.localized α (zero_lt_one.trans a) up)

theorem sharp_loss (s : Uniform.{0} β d) (a : 1 < α) (up : α ≤ β) {F : ℝ → ℝ}
    (reg : Regular α F) (mono : MonotoneOn F (Set.Ici 0)) :
    ∃ P : Family.{0}, Inherited P ∧
      (∀ {G : Type} [Group G], P G → Finite G ∧ ⁅commutator G,commutator G⁆ = ⊥) ∧
      Growth.BinaryKernel.Realizes P F ∧ Control P F ∧ TwoRadius P α F ∧ Diameter P α F ∧
      ∀ J : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 1 ≤ J t) → MonotoneOn J (Set.Ici 0) →
        Diameter P α J → ∃ L > (0:ℝ), ∀ t : ℝ, 0 ≤ t → F t ≤ L * J t :=
  Growth.BinaryKernel.optimal_family a reg mono (s.localized α (zero_lt_one.trans a) up)

end Growth.FiniteCriteria
end

/- Direct forms of the finite group bounds, including all diameter ranges. -/
@[expose] public noncomputable section
namespace Growth.FiniteCriteria
open Growth.SubnormalBound Growth.KernelGrowth
open BGT.Gap.Power BGT.Gap.Power.Ratio Real
universe u
variable {P : Family.{u}} {α β d : ℝ} {G : Type u} [Group G] [Finite G] {m : ℕ}

/-- In order, growth between two radii, growth at one radius,
    diameter from an arbitrary ball, diameter from the original
    generators and the version covering small diameters as well. -/
structure Scaled (G : Type u) [Group G] (m : ℕ) (α d : ℝ) : Prop where
  relative : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ {r R : ℝ}, 1 ≤ r → 2*r < R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      d*(height (R/r/m))^α < between A r R
  absolute : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ {R : ℝ}, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      d*(height (R/m))^α < log ((ball A R).card:ℝ)
  diameter : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → 2*r < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
        m*r*exp ((log ((Nat.card G:ℝ)/(ball A r).card) / d)^(1/α))
  generators : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
        m*exp ((d⁻¹ * log ((Nat.card G:ℝ)/A.card))^(1/α))
  all : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
      max 2 (m*exp ((d⁻¹ * log ((Nat.card G:ℝ)/A.card))^(1/α)))

theorem scaled (h : Estimates.{u} α d) (pos : 0 < m) (b : Bound G m) :
    Scaled G m α d := by
  have gen : ∀ (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
      2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
        m*exp ((d⁻¹ * log ((Nat.card G:ℝ)/A.card))^(1/α)) := by
    intro A top big
    rw [← div_eq_inv_mul]
    exact diameter_generators h.early h.positive h.exponent pos b A top big
  refine ⟨?_,?_,?_,gen,?_⟩
  · intro A top r R hr hR endpt
    exact relative h.early pos b A top hr hR endpt
  · intro A top R big endpt
    exact absolute h.early h.small pos b A top big endpt
  · intro A top r hr big
    exact Growth.SubnormalBound.diameter h.early h.positive h.exponent pos b A top hr big
  intro A top
  rcases le_or_gt ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) 2 with sm|lg
  · exact sm.trans (le_max_left _ _)
  exact (gen A top lg).le.trans (le_max_right _ _)

theorem unscaled (h : Estimates.{u} α d) (b : Anabelian G) :
    Ordinary G α d := by
  have t := ordinary h le_rfl (by decide : 0 < 1) (anabelian_iff.mp b)
  simpa only [adjusted,Nat.cast_one,log_one,add_zero,one_rpow,div_one] using t

/-- Exact loss in the exponent if the leading constant is absorbed. -/
theorem cost_power (tp : 1 < α) (dp : 0 < d) (β : ℝ) :
    d * α^β = α^(β - log d⁻¹ / log α) := by
  have ap := zero_lt_one.trans tp
  have nn := (log_pos tp).ne'
  rw [Real.rpow_def_of_pos ap,Real.rpow_def_of_pos ap,Real.log_inv,mul_sub,mul_div_cancel₀ _ nn,sub_neg_eq_add,Real.exp_add,Real.exp_log dp,mul_comm]

theorem inverse_power (tp : 1 < α) (dp : 0 < d) (β : ℝ) :
    (α / d)^(1/β) = α^(1/β + log d⁻¹ / (β * log α)) := by
  have ap := zero_lt_one.trans tp
  by_cases z : β = 0
  · simp [z]
  rw [Real.rpow_def_of_pos (div_pos ap dp),Real.rpow_def_of_pos ap,Real.log_div ap.ne' dp.ne',
    Real.log_inv]
  congr 1
  field_simp [(log_pos tp).ne']
  ring

theorem rates (s : Uniform.{u} β d) :
    (∃ (ε : ℝ → ℝ) (T : ℝ), Rate.{u} ε T) ∧ (∃ (ρ : ℝ → ℝ) (Y : ℝ), IndexRate.{u} ρ Y) :=
  ⟨shared_rate (below s),index_rate (below s)⟩

/-- The strict test for uniform growth can equivalently exclude
    equality at one fixed radius. -/
theorem equality_test (s : Uniform.{u} β d) (cl : Inherited P) :
    Range P β ↔ ∃ k : ℕ, 2 ≤ k ∧
      ∀ {G : Type u} [Group G] [Finite G], P G →
        ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
        k < (SimpleGraph.mulCayley (A:Set G)).diam →
          (2*k+1)*(ball A 1).card ≠ 3*(ball A k).card := by
  rw [(sharp_tests s cl).1]
  exact exists_congr (fun k => and_congr_right (fun hk => Growth.CayleyBoundary.avoids hk))

open Growth.GeneratorLoss (TwoRadius Control Diameter)

/-- An arbitrary nondecreasing profile, including functions with jumps. -/
theorem profile (s : Uniform.{u} β d) (cl : Inherited P) (a : 1 < α) (up : α ≤ β)
    {F : ℝ → ℝ} {K : ℝ}
    (one : ∀ t, 0 ≤ t → 1 ≤ F t) (mono : MonotoneOn F (Set.Ici 0))
    (kp : 0 < K) (bound : ∀ t, 0 ≤ t → F t ≤ K * (1 + t^(1/α))) :
    (TwoRadius P α F ↔ Control P (Growth.SmallFibre.envelope α F)) ∧
    (Diameter P α F ↔ Control P (Growth.SmallFibre.envelope α F)) :=
  Growth.SmallFibre.criterion cl a (s.localized α (zero_lt_one.trans a) up) one mono kp bound

end Growth.FiniteCriteria
end
