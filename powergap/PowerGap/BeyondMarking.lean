/- Growth project. The dimension, volume and projection charges from the marked group.
   Apache-2.0. -/
module
public import PowerGap.BeyondNormalTests
public import PowerGap.BeyondProjections
public import PowerGap.BeyondOrbit
public import PowerGap.UniformBasis

@[expose] public noncomputable section
namespace Growth.ProjectionPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
theorem power (t u v : ℝ) : (scale t u)^v = scale t (u*v) := by
  unfold scale
  rw [←Real.exp_mul]
  congr 1
  ring

theorem charge (c : Window) (p : 0 < κ) (t₀ : 100*x/κ ≤ c.t) :
    x ≤ κ*scale c.t (1/10) := by
  have s := (div_le_iff₀ p).mp t₀
  have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/10*c.t)) p.le
  unfold scale
  linarith only [u,s,p,mul_pos p (NumericalWindow.positive c.time)]

theorem pays {b₀ : ℝ} (c : Window) (p : 0 < κ) (t₀ : 100*x/κ ≤ c.t)
    (a₀ : 0 ≤ u) (h : scale c.t u ≤ log n)
    (q : 0 ≤ θ) (e : θ ≤ v) (g : b₀+1/10 ≤ u*θ) :
    x*scale c.t b₀ ≤ κ*(log n)^v := by
  have m := scale_mono (NumericalWindow.positive c.time).le
    (g.trans (mul_le_mul_of_nonneg_left e a₀))
  rw [scale_add,mul_comm,←power] at m
  have l := m.trans (Real.rpow_le_rpow (scale_pos ..).le h (q.trans e))
  refine (mul_le_mul_of_nonneg_right (charge c p t₀) (scale_pos ..).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left l p.le

structure Paid (c : Window) (D a b T : ℕ) (κ : ℝ) : Prop where
  sized : Sized c
  real : scale c.t 1000000 = log D
  tensor : scale c.t 2500000 ≤ κ*(log c.p)^((b:ℝ)/a)
  high : 4*scale c.t 2999999 ≤ κ*(log c.z)^((b:ℝ)/a)
  thin : scale c.t 2999900 ≤ κ*(log c.m)^((b:ℝ)/a)
  supply : scale c.t 3999999 ≤ price a b*(log c.z)^(PackingIndex.power a b)
  low : enough a b T ≤ log c.z
end Growth.ProjectionPrices
end
@[expose] public noncomputable section
namespace Growth.ProjectionPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
def threshold (κ : ℝ) (a b T : ℕ) :=
  max (max (10^90) (100*4/κ)) (max (100/price a b) (enough a b T))

theorem pay (p : Sized c) (r : scale c.t 1000000 = log D)
    (kp : 0 < κ) (high : threshold κ a b T ≤ c.t)
    (l : 39999999/10^7 ≤ PackingIndex.power a b) :
    Paid c D a b T κ := by
  obtain ⟨u,w⟩ := max_le_iff.mp high
  have y := (max_le_iff.mp u).2
  obtain ⟨z,q⟩ := max_le_iff.mp w
  have g : 100*1/κ ≤ c.t :=
    (div_le_div_of_nonneg_right (by norm_num) kp.le).trans y
  have v : 29999999/10^7 ≤ (b:ℝ)/a := by unfold PackingIndex.power at l;linarith only [l]
  refine ⟨p,r,?_,?_,?_,?_,?_⟩
  · simpa only [one_mul] using pays (b₀:=2500000) c kp g (by norm_num) p.log_p (by norm_num)
      v (by norm_num)
  · exact pays c kp y (by norm_num) p.log_z.1 (by norm_num) v (by norm_num)
  · simpa only [one_mul] using pays (b₀:=2999900) c kp g (by norm_num) p.log_m (by norm_num)
      v (by norm_num)
  · rw [←mul_one (100:ℝ)] at z
    simpa only [one_mul] using pays (b₀:=3999999) c (price_pos ..) z (by norm_num) p.log_z.1
      (by norm_num) l (by norm_num)
  refine q.trans (le_trans ?_ p.log_z.1)
  unfold scale
  linarith only [Real.add_one_le_exp (9999999/10*c.t),NumericalWindow.positive c.time]

theorem choose (u : 0 < κ) (l : 39999999/10^7 ≤ PackingIndex.power a b)
    (limit : threshold κ a b T ≤ x) (h : scale x 1000000 ≤ log D) :
    ∃ c : Window, x ≤ c.t ∧ Paid c D a b T κ := by
  have d := (scale_pos ..).trans_le h
  let t := log (log D)/1000000
  have t₀ : x ≤ t := by
    rw [show t=log (log D)/1000000 from rfl,le_div_iff₀ (by norm_num),mul_comm,
      Real.le_log_iff_exp_le d]
    exact h
  have t₁ : 10^90 ≤ t := le_trans ((le_max_left ..).trans (le_max_left ..)) (limit.trans t₀)
  obtain ⟨c,hc,b⟩ := NumericalWindow.make t₁
  have r : scale c.t 1000000 = log D := by
    rw [hc,scale,show 1000000*t=log (log D) by unfold t;ring,Real.exp_log d]
  rw [←hc] at t₀
  exact ⟨c,t₀,pay b r u (limit.trans t₀) l⟩
end Growth.ProjectionPrices
end
@[expose] public noncomputable section
namespace Growth.ProjectionPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
theorem dimension (p : Ratio.ExtendedParameters D m k e L j H)
    (s : scale c.t 1000000 = log D) (h : H ≤ (log D)^α)
    (v : α ≤ 40000001/10^7) : ((2*j+4:ℕ):ℝ) ≤ scale c.t 3000001 := by
  have high := p.high
  have low := p.low
  have g := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) j)
  have b : ((2*j+4:ℕ):ℝ)*log D ≤ 5*H := by
    push_cast
    linarith only [g,p.rank,p.lower,low,Real.log_natCast_nonneg D]
  rw [←s,power] at h
  rw [←s] at b
  have r := scale_mono (NumericalWindow.positive c.time).le
    (show 1000000*α+9/10 ≤ 3000001+1000000 by linarith only [v])
  rw [scale_add,scale_add] at r
  have d : 5 ≤ scale c.t (9/10) := by
    unfold scale
    linarith only [c.time,Real.add_one_le_exp (9/10*c.t)]
  exact le_of_mul_le_mul_right (b.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans
    ((by rw [mul_comm];exact mul_le_mul_of_nonneg_left d (scale_pos ..).le :
      5*scale c.t (1000000*α) ≤ scale c.t (1000000*α)*scale c.t (9/10)).trans r))) (scale_pos ..)
end Growth.ProjectionPrices
end
@[expose] public noncomputable section
namespace Growth.ProjectionPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
theorem Paid.large (h : Paid c D a b T κ) (s : Strong S D m k e L j a b T H α) :
    c.z^400 ≤ L := h.sized.room (h.real.trans_le s.params.high) s.params.lp

theorem Paid.marking (h : Paid c D a b T κ) (s : Strong S D m k e L j a b T H α) :
    Marking S L D c.t := by
  refine ⟨s.mark,s.full,s.rigid,?_,c.time,?_⟩
  · have p := s.params
    have y : log L ≤ log D := by linarith only [p.low,p.logp]
    exact_mod_cast (log_le_log_iff (Nat.cast_pos.mpr p.lp) (Nat.cast_pos.mpr p.rad)).mp y
  refine s.cap.trans ?_
  rw [←h.real,power]
  norm_num

theorem Paid.volume (h : Paid c D a b T κ) (s : Strong S D m k e L j a b T H α)
    (l₀ : Alphabet R) (l : R.image σ = S) (f : LocalSet c R σ F) :
    scale c.t 3999999 ≤ log (((F.image σ)^c.z).card) := by
  have u : F.image σ ⊆ S^L := by
    rw [←l,←image_pow]
    exact image_subset_image (f.size.trans (pow_subset_pow_right
      l₀.unit ((c.up (by decide)).trans (h.large s))))
  have y := alpha_image σ f.alpha
  have z : c.z ≤ L := (c.pads (by decide)).trans (h.large s)
  have w := s.projects (F.image σ) y f.live f.normal u c.z h.low
    (z.trans (Nat.le_self_pow (by decide : 940000000 ≠ 0) _))
  have b : (1:ℝ) ≤ (F.image σ).card := by exact_mod_cast (card_pos.mpr ⟨_,y.unit⟩)
  have p : (0:ℝ) < ((F.image σ)^c.z).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem_pow y.unit⟩)
  exact h.supply.trans (w.le.trans (log_le_log (div_pos p (by linarith only [b]))
    (div_le_self p.le b)))

theorem seed (s : Strong S D m k e L j a b T H α) (l : R.image σ = S) :
    ∃ g ∈ R, σ g ≠ 1 := by
  by_contra! bad
  have u : gen S ≤ ⊥ := by
    rw [←l]
    refine gen_le.mpr ?_
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact Subgroup.mem_bot.mpr (bad _ hg)
  obtain ⟨x,hx⟩ := s.miss
  have e := Subgroup.mem_bot.mp (u (s.full.ge (Subgroup.mem_top x)))
  exact hx (by rw [e];exact one_mem_pow s.mark.unit)
end Growth.ProjectionPrices
end
@[expose] public noncomputable section
namespace Growth.ProjectionPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
structure Testable (c : Window) (R : Finset Γ) (σ : Γ →* G) (V : Γ →* Rot F₀) : Prop where
  dim : (Module.finrank ℝ F₀:ℝ) ≤ (scale c.t 1000000)^200
  agree : ∀ x ∈ R^(c.z^220), ∀ y ∈ R^(c.z^220), σ x = σ y →
    ‖op (V x)-op (V y)‖ ≤ ((c.z:ℝ)^3)⁻¹

theorem Paid.probe (h : Paid c D a b T κ)
    (s : Strong S D m k e L j a b T H α) (l₀ : Alphabet R) (l : R.image σ = S)
    (av : ProjectionFailure.Available S D L a b κ) (test : Testable c R σ V)
    (f : LocalSet c R σ F) (u : c.p ≤ n) (v : n ≤ c.z)
    (p : x ≤ κ*(log n)^((b:ℝ)/a)) : QuietBrackets.Initial V σ F n x := by
  have y : F.image σ ⊆ S^(c.z^100) := by rw [←l,←image_pow];exact image_subset_image f.size
  have b₀ := (Nat.mul_le_mul_left (c.z^100) (Nat.pow_le_pow_left v 10)).trans
    (show c.z^100*c.z^10 ≤ L by rw [←pow_add];exact (c.up (by decide)).trans (h.large s))
  have m₀ : (Module.finrank ℝ F₀:ℝ) ≤ (log D)^200 := by rw [←h.real];exact test.dim
  have g := f.short l₀ (v.trans (c.pads (by decide)))
  have p₀ : 0 < n := by have := c.start;omega
  obtain ⟨z,hz,ne,w⟩ := av Γ F₀ σ F V (c.z^100) n f.alpha f.live f.normal y (pow_pos c.zp _)
    b₀ (h.real.symm.trans_le (h.sized.age u)) m₀ (fun _ hx _ hy e =>
      (test.agree _ (g hx) _ (g hy) e).trans
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr v) 3)))
  exact ⟨z,hz,ne,fun W d => w _ (d.trans p)⟩
end Growth.ProjectionPrices
end
@[expose] public noncomputable section
namespace Growth.ProjectionPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
structure Action (c : Window) (S : Finset G) (L : ℕ) (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E) :
    Prop where
  alpha : Alphabet R
  image : R.image σ = S
  dim : (Module.finrank ℝ E:ℝ) ≤ scale c.t 3000001
  see : ∀ x ∈ R^L, ‖op (U x)-1‖ ≤ 1/200 → σ x = 1
  same : ∀ x ∈ R^L, ∀ y ∈ R^L, σ x = σ y →
    ‖op (U x)-op (U y)‖ ≤ ((L:ℝ)^319997)⁻¹

def products {X : Type} [Group X] (d : DecidableEq X) (F : Finset X) (n : ℕ) :=
  let _ := d
  F^n

theorem fromSystem {A : Finset (Word G E)}
    (h : Paid c D a b T κ) (s : Strong S D m k e L j a b T H α)
    (v : α ≤ 40000001/10^7) (l : System S e L j E A) :
    Action c S L A (lab G E) (lin G E) :=
  by
  let d := (inferInstance : DecidableEq (Word G E))
  let d' : DecidableEq (Word G E) := fun i j => Classical.propDecidable (i = j)
  have eq : products d' A L = products d A L := by rw [Subsingleton.elim d' d]
  have back (x) (hx : x ∈ products d' A L) : x ∈ products d A L := eq ▸ hx
  refine ⟨l.letters,l.image,(Nat.cast_le.mpr l.dim).trans (dimension s.params h.real s.upper v),
    fun x hx => l.detect x (back _ hx),?_⟩
  intro x hx y hy
  exact l.linear x (back _ hx)
    y (back _ hy)

omit [FiniteDimensional ℝ E] in
theorem Action.agree (v : Action c S L R σ U) (w : c.z^400 ≤ L)
    (x) (p : x ∈ R^(c.z^220)) (y) (q : y ∈ R^(c.z^220)) (e : σ x = σ y) :
    ‖op (U x)-op (U y)‖ ≤ ((c.z:ℝ)^400)⁻¹ := by
  have b := (c.up (by decide : 220 ≤ 400)).trans w
  exact (v.same _ (v.alpha.pad p b) _ (v.alpha.pad q b) e).trans (inv_anti₀
    (pow_pos c.pos _) (by exact_mod_cast w.trans (Nat.le_self_pow (by decide : 319997 ≠ 0) L)))

omit [FiniteDimensional ℝ E] in
theorem Action.testable (v : Action c S L R σ U) (w : c.z^400 ≤ L) : Testable c R σ U := by
  refine ⟨v.dim.trans ?_,fun x p y q e => (v.agree w x p y q e).trans
    (inv_anti₀ (pow_pos c.pos _) (c.mono (by decide)))⟩
  rw [scale_mul]
  exact scale_mono (NumericalWindow.positive c.time).le (by norm_num)

theorem ground (h : Paid c D a b T κ) (s : Strong S D m k e L j a b T H α)
    (av : ProjectionFailure.Available S D L a b κ)
    (v : Action c S L R σ U) (f : Testable c R σ V) :
    Ground c S D L R σ U V := by
  have w := h.large s
  have g := v.testable w
  refine ⟨h.marking s,NumericalWindow.reserve c w,v.alpha,v.image,seed s v.image,v.dim,
    fun _ y => v.see _ (v.alpha.pad y ((c.up (by decide)).trans w)),?_,
    fun _ d => h.probe s v.alpha v.image av f d le_rfl (c.small.trans c.base) h.tensor,
    fun _ d => h.probe s v.alpha v.image av g d (c.small.trans c.lower) c.middle h.thin,
    fun _ d => h.probe s v.alpha v.image av g d (c.small.trans c.base) le_rfl h.high,
    fun _ d => h.volume s v.alpha v.image d⟩
  intro x p t
  have a := v.agree w x p _ (one_mem_pow v.alpha.unit) (t.trans σ.map_one.symm)
  rw [map_one,map_one] at a
  have l : stepCount c.t 999490 ≤ c.z :=
    (order c.time (by norm_num : (999490:ℝ) ≤ 999600)).trans (h.sized.medium ▸ c.base)
  exact a.trans (inv_anti₀ (Nat.cast_pos.mpr (pos ..)) (by exact_mod_cast l.trans (c.pads (by decide : 0 < 400))))
end Growth.ProjectionPrices
end


/- Growth project. A simultaneous sequence of orbits with transport between alphabets.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SuccessiveOrbits
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
def spanAt (c : Window) (i : ℕ) := (33*(c.C+1)+1-i)*c.z^60
def orbitAt (c : Window) (R₀ : Finset Γ) (ξ : ℕ → Γ) (i : ℕ) :=
  ball R₀ (ξ i) (spanAt c i)

theorem room (h : i ≤ 33*(c.C+1)) : c.z^60 ≤ spanAt c i ∧ spanAt c i ≤ c.z^80 := by
  unfold spanAt
  refine ⟨Nat.le_mul_of_pos_left _ (by omega),?_⟩
  exact (c.add (by have := c.room;have := c.base;omega)).trans (c.up (by decide))

theorem clearance (h : i < 33*(c.C+1)) :
    c.z^40+spanAt c (i+1)+moves c.t ≤ spanAt c i := by
  have u : c.z^40+moves c.t ≤ c.z^60 := by
    have s := c.active.trans (c.pads (by decide : 0 < 40))
    have f : 2*c.z^40 ≤ c.z^60 :=
      (c.add (by have := c.top;omega : 2 ≤ c.z)).trans (c.up (by decide))
    omega
  unfold spanAt
  rw [show 33*(c.C+1)+1-i=33*(c.C+1)+1-(i+1)+1 by omega,add_mul,one_mul]
  omega

theorem pay (h : a ∈ R₀^(c.B^(2*i+1)))
    (g : b ∈ (ball R₀ a (moves c.t))^(c.p^3)) (l : Alphabet R₀) :
    b ∈ R₀^(c.B^(2*(i+1)+1)) := by
  have s := inside (j:=moves c.t) l h (le_refl _)
  have x := pow_subset_pow_left s g
  rw [←pow_mul] at x
  apply l.pad x
  have y : moves c.t ≤ c.B^(2*i+1) :=
    (c.moves_le.trans c.small).trans (Nat.le_self_pow (by omega) _)
  have v := Nat.mul_le_mul (show c.B^(2*i+1)+2*moves c.t ≤ c.B^(2*i+1)*3 by omega) c.price
  refine v.trans ?_
  rw [mul_assoc,show 2*(i+1)+1=2*i+1+2 by omega,pow_add c.B (2*i+1) 2,sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := c.big;omega))

structure ListOn (c : Window) (R₀ : Finset Γ) (σ : Γ →* G)
    (V₀ : Γ →* Rot F₀) (ξ : ℕ → Γ) : Prop where
  seed : ∀ i ≤ 33*(c.C+1), ξ i ∈ R₀^c.z
  live : ∀ i ≤ 33*(c.C+1), σ (ξ i) ≠ 1
  build : ∀ i < 33*(c.C+1), ξ (i+1) ∈ (ball R₀ (ξ i) (moves c.t))^(c.p^3)
  hold : ∀ i < 33*(c.C+1), Handles V₀ (ball R₀ (ξ i) (moves c.t)) (ξ (i+1))
    (scale c.t 2500000) (cut c) (QuietBrackets.rate c.q) (c.p^3)

theorem choose (h : Ground c S D n R₀ σ U V₀) : ∃ ξ, ListOn c R₀ σ V₀ ξ := by
  have e (a : Γ) : ∃ b, σ a ≠ 1 → a ∈ R₀^c.z →
      b ∈ (ball R₀ a (moves c.t))^(c.p^3) ∧ σ b ≠ 1 ∧
      Handles V₀ (ball R₀ a (moves c.t)) b (scale c.t 2500000) (cut c)
        (QuietBrackets.rate c.q) (c.p^3) := by
    by_cases p : σ a = 1
    · exact ⟨1,fun q => (q p).elim⟩
    by_cases v : a ∈ R₀^c.z
    · obtain ⟨b,hb,nb,y⟩ := h.next p v
      exact ⟨b,fun _ _ => ⟨hb,nb,y⟩⟩
    exact ⟨1,fun _ q => (v q).elim⟩
  choose f s using e
  obtain ⟨a,v,y⟩ := h.seed
  let ξ (i : ℕ) := Nat.rec (motive:=fun _ => Γ) a (fun _ x => f x) i
  have low (i) (hi : i ≤ 33*(c.C+1)) : c.B^(2*i+1) ≤ c.z := c.tower (by omega)
  have m (i : ℕ) (hi : i ≤ 33*(c.C+1)) : σ (ξ i) ≠ 1 ∧ ξ i ∈ R₀^(c.B^(2*i+1)) := by
    induction i with
    | zero => exact ⟨y,in_power h.first.unit v (by simpa using (show 1 ≤ c.B from c.bp))⟩
    | succ i ih =>
      obtain ⟨ne,g⟩ := ih (by omega)
      obtain ⟨b,k,_⟩ := s _ ne (h.first.pad g (low _ (by omega)))
      exact ⟨k,pay g b h.first⟩
  have p (i) (hi : i ≤ 33*(c.C+1)) := h.first.pad (m i hi).2 (low _ hi)
  exact ⟨ξ,p,fun i u => (m i u).1,
    fun i u => (s _ (m i u.le).1 (p i u.le)).1,
    fun i u => (s _ (m i u.le).1 (p i u.le)).2.2⟩
end Growth.SuccessiveOrbits
end
@[expose] public noncomputable section
namespace Growth.SuccessiveOrbits
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
theorem ListOn.good (d : ListOn c R₀ σ V₀ ξ) (h : Ground c S D n R₀ σ U V₀)
    (u : i ≤ 33*(c.C+1)) : LocalSet c R₀ σ (orbitAt c R₀ ξ i) :=
  h.orbit (d.live _ u) (d.seed _ u)
    ((c.active.trans (c.pads (by decide))).trans (room u).1) (room u).2

theorem ListOn.shift (d : ListOn c R₀ σ V₀ ξ) (l : Alphabet R₀) (u : i < 33*(c.C+1)) :
    Slide R₀ (orbitAt c R₀ ξ (i+1)) (orbitAt c R₀ ξ i) (c.z^40) (c.p^3) :=
  QuietBrackets.slide l (d.build i u) (clearance u)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] in
theorem alpha (l : Alphabet R₀) : Alphabet (orbitAt c R₀ ξ i) := letters l

theorem ListOn.iterate (d : ListOn c R₀ σ V₀ ξ) (l : Alphabet R₀) (v : i ≤ j)
    (u : j ≤ 33*(c.C+1)) : orbitAt c R₀ ξ j ⊆ (orbitAt c R₀ ξ i)^((c.p^3)^(j-i)) := by
  induction j, v using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have f : orbitAt c R₀ ξ (j+1) ⊆ (orbitAt c R₀ ξ j)^(c.p^3) := by
      intro x hx
      simpa using d.shift l u _ (one_mem_pow l.unit) x hx
    rw [show j+1-i=j-i+1 by omega,pow_succ,pow_mul]
    exact f.trans (pow_subset_pow_left (ih (by omega)))

theorem price (c : Window) (v : i ≤ 32) : (c.p^3)^i ≤ c.B := by
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right (by have := c.start;omega)
    (show 3*i ≤ 1000 by omega)).trans c.ratio

theorem ListOn.sub (d : ListOn c R₀ σ V₀ ξ) (l : Alphabet R₀) (v : i ≤ j)
    (w : j ≤ i+32) (u : j ≤ 33*(c.C+1)) : orbitAt c R₀ ξ j ⊆ (orbitAt c R₀ ξ i)^c.B :=
  (d.iterate l v u).trans (pow_subset_pow_right (alpha l).unit (price c (by omega)))

theorem ListOn.slide (d : ListOn c R₀ σ V₀ ξ) (l : Alphabet R₀) (v : i < j)
    (w : j ≤ i+32) (u : j ≤ 33*(c.C+1)) :
    Slide R₀ (orbitAt c R₀ ξ j) (orbitAt c R₀ ξ i) (c.z^40) c.B := by
  intro g hg x hx
  have f := (d.shift l (v.trans_le u)).conjugate hg
    (d.iterate l (show i+1 ≤ j from v) u hx)
  refine (alpha l).pad f ?_
  rw [←pow_succ']
  exact price _ (by omega)
end Growth.SuccessiveOrbits
end
@[expose] public noncomputable section
namespace Growth.SuccessiveOrbits
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
theorem consumption (c : Window) : 12*((c.p^3:ℕ):ℝ) ≤ c.B := by
  have b : 12*c.p^3 ≤ c.B := by
    refine (Nat.mul_le_mul_right _ (show 12 ≤ c.p by have := c.start;omega)).trans ?_
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right (by have := c.start;omega) (by decide : 3+1 ≤ 1000)).trans c.ratio
  exact_mod_cast b

theorem ListOn.controls (d : ListOn c R₀ σ V₀ ξ)
    (l : Alphabet R₀) (v : i < 33*(c.C+1))
    (p : (finrank ℝ Q₀:ℝ) ≤ scale c.t 2500000) (t₁ : 0 ≤ δ) (t₂ : δ ≤ cut c)
    (h : Stays V₀ Q₀.starProjection (orbitAt c R₀ ξ i) δ)
    (g) (a : g ∈ orbitAt c R₀ ξ (i+1)) :
    ‖(op (V₀ g)-1)*Q₀.starProjection‖ ≤ gain c + c.B*δ := by
  have u : spanAt c (i+1)+moves c.t ≤ spanAt c i := by have := clearance v;omega
  have n : 0 ≤ QuietBrackets.rate c.q := by unfold QuietBrackets.rate;positivity
  have z := (d.hold i v).orbit l n u p t₁ t₂ h a
  rw [←mul_assoc] at z
  exact z.trans (add_le_add c.squeeze (mul_le_mul_of_nonneg_right (consumption c) t₁))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] in
theorem Stays.follow (s : Stays U P F δ) (u : W₀ ⊆ F^i) :
    Stays U P W₀ (i*δ) :=
  fun _ h => advance U P F s (u h)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] in
theorem Sees.follow (s : Sees U σ P F k) (l : Alphabet F) (u : W₀ ⊆ F^i) (q : i*j ≤ k) :
    Sees U σ P W₀ j := by
  have h : W₀^j ⊆ (F^i)^j := pow_subset_pow_left u
  rw [←pow_mul] at h
  exact fun _ hx => s _ (l.pad (h hx) q)

omit [FiniteDimensional ℝ E] in
theorem ListOn.transfer (d : ListOn c R₀ σ V₀ ξ)
    (l : Alphabet R₀) (v : i < j)
    (w : j ≤ i+32) (u : j ≤ 33*(c.C+1))
    (h : Stays U P (orbitAt c R₀ ξ i) δ) (y : g ∈ R₀^(c.z^40)) :
    Stays U (op (U g)*P*op (U g⁻¹)) (orbitAt c R₀ ξ j) (c.B*δ) := by
  intro a ha
  have s := advance U P _ h (d.slide l v w u g y a ha)
  simpa only [inv_inv] using (move U g⁻¹ a P).trans_le (by simpa only [inv_inv] using s)
end Growth.SuccessiveOrbits
end

/- Growth project. Budgets and the split of the detecting space.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SplittingTimes
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
open SuccessiveOrbits
open scoped InnerProductSpace
variable {I : ℕ}
def window (c : Window) (i : ℕ) := c.B^(10^9*(c.C-i))*c.z^50
def horizon (c : Window) (i : ℕ) := c.B*window c i
def tolerance (c : Window) (i : ℕ) := (c.B:ℝ)^100000000/(horizon c i:ℝ)

theorem lower (c : Window) (i) : c.z^50 ≤ window c i :=
  Nat.le_mul_of_pos_left _ (pow_pos c.bp _)
theorem medium (c : Window) (i) : window c i ≤ horizon c i :=
  Nat.le_mul_of_pos_left _ c.bp
theorem hp (c : Window) (i) : 0 < horizon c i :=
  (pow_pos c.zp _).trans_le ((lower c i).trans (medium c i))
theorem upper (c : Window) (i) : horizon c i ≤ c.z^51 := by
  rw [horizon,window,←mul_assoc,←pow_succ']
  exact c.add (c.tower (by omega))

theorem floor (c : Window) (i) :
    (c.B:ℝ)*(horizon c i:ℝ)⁻¹ ≤ tolerance c i := by
  rw [tolerance,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (Nat.le_self_pow (by decide : 100000000 ≠ 0) c.B)) (by positivity)

theorem next (h : i < c.C) :
    horizon c i = c.B^1000000000*horizon c (i+1) := by
  unfold horizon window
  rw [show c.C-i=c.C-(i+1)+1 by omega,Nat.mul_succ,pow_add,show (10:ℕ)^9=1000000000 by decide]
  ac_rfl

theorem spare (h : i < c.C) : 64*horizon c (i+1) ≤ window c i := by
  apply le_of_mul_le_mul_left _ c.bp
  rw [←show horizon c i = c.B*window c i by rfl,next h,←mul_assoc]
  have m : c.B*64 ≤ c.B*c.B := Nat.mul_le_mul_left _ (by have := c.big;omega)
  rw [←sq] at m
  exact Nat.mul_le_mul_right _ (m.trans (Nat.pow_le_pow_right c.bp (by decide)))

theorem paid (h : i < c.C) :
    ((64*horizon c (i+1):ℕ):ℝ) * (2*tolerance c i) ≤ (1:ℝ)/10^5 := by
  have p : (0:ℝ) < horizon c i := Nat.cast_pos.mpr (hp ..)
  rw [tolerance,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ p (by norm_num),one_mul,next h,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have m : (128*10^5:ℝ) ≤ c.B := by
    have s : (10:ℝ)^15 ≤ c.B := by exact_mod_cast c.big
    linarith only [s]
  have b : (1:ℝ) ≤ c.B := by linarith only [m]
  calc
    _ = (128*10^5)*(c.B:ℝ)^100000000*horizon c (i+1) := by ring
    _ ≤ (c.B:ℝ)*(c.B:ℝ)^100000000*horizon c (i+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [←pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) (by positivity)

theorem cheap (h : i < c.C) : 2*tolerance c i ≤ (horizon c (i+1):ℝ)⁻¹ := by
  have q := paid h
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at q
  have p : (0:ℝ) < horizon c (i+1) := Nat.cast_pos.mpr (hp ..)
  rw [←one_div,le_div_iff₀ p,mul_comm]
  linarith only [q]
end Growth.SplittingTimes
end
@[expose] public noncomputable section
namespace Growth.SplittingTimes
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
open SuccessiveOrbits
open scoped InnerProductSpace
variable {I : ℕ}
theorem together (p : W ≤ H₀) :
    W.starProjection+(Wᗮ ⊓ H₀ : Submodule ℝ E).starProjection = H₀.starProjection := by
  let T := Wᗮ ⊓ H₀
  have d : T ≤ H₀ := inf_le_right
  have m (Y : Submodule ℝ E) (a : Y ≤ H₀) (x : E) :
      Y.starProjection (H₀.starProjection x) = Y.starProjection x :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le a) x
  ext x
  change W.starProjection x + T.starProjection x = _
  rw [←m _ d x,←m _ p x,add_comm,←eq_sub_iff_add_eq]
  refine T.eq_starProjection_of_mem_orthogonal ⟨W.sub_starProjection_mem_orthogonal _,
    H₀.sub_mem (H₀.starProjection_apply_mem _) (p (W.starProjection_apply_mem _))⟩ ?_
  rw [sub_sub_cancel]
  exact (Submodule.orthogonal_le (show T ≤ Wᗮ from inf_le_left))
    (W.le_orthogonal_orthogonal (W.starProjection_apply_mem _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] in
theorem minus (h : P+T = H) (u : Stays U P F δ) (v : Stays U H F ε) :
    Stays U T F (ε+δ) := by
  intro g hg
  rw [commError,show T*op (U g)-op (U g)*T =
    (H*op (U g)-op (U g)*H)-(P*op (U g)-op (U g)*P) by rw [←h];noncomm_ring]
  exact (norm_sub_le _ _).trans (add_le_add (v _ hg) (u _ hg))

structure Stage (c : Window) (U : Γ →* Rot E) (σ : Γ →* G)
    (F : Finset Γ) (H₀ : Submodule ℝ E) (i : ℕ) : Prop where
  fixed : Stays U H₀.starProjection F (horizon c i:ℝ)⁻¹
  detect : Sees U σ H₀.starProjection F (horizon c i)

def Rigid (c : Window) (U : Γ →* Rot E) (F : Finset Γ)
    (H₀ : Submodule ℝ E) (i : ℕ) :=
  ∀ W : Submodule ℝ E, W ≤ H₀ → Stays U W.starProjection F (tolerance c i) →
    (finrank ℝ W:ℝ) < scale c.t 2999800 ∨
      (finrank ℝ H₀:ℝ) < finrank ℝ W + scale c.t 2999800

theorem Stage.strong (d : Stage c U σ F H₀ i) (l : Alphabet F) (v : W₀ ⊆ F^c.B) :
    Stays U H₀.starProjection W₀ (tolerance c i) ∧ Sees U σ H₀.starProjection W₀ (window c i) :=
  ⟨QuietBrackets.Stays.up (SuccessiveOrbits.Stays.follow d.fixed v) (floor ..),
    SuccessiveOrbits.Sees.follow d.detect l v le_rfl⟩
end Growth.SplittingTimes
end
@[expose] public noncomputable section
namespace Growth.SplittingTimes
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
open SuccessiveOrbits
open scoped InnerProductSpace
variable {I : ℕ}
theorem beginAt (h : Ground c S D n R₀ σ U V₀) (d : LocalSet c R₀ σ F) :
    Stage c U σ F ⊤ 0 := by
  have e : (⊤ : Submodule ℝ E).starProjection = 1 := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (by simp)
  refine ⟨?_,?_⟩
  · intro x _
    rw [e,commError,mul_one,one_mul,sub_self,norm_zero]
    positivity
  intro x hx b
  rw [e,mul_one] at b
  exact h.detect _ (d.short h.first ((upper ..).trans (c.up (by decide))) hx) (by linarith only [b])

theorem Stage.large (y : Stage c U σ F H₀ i) (h : Ground c S D n R₀ σ U V₀)
    (d : LocalSet c R₀ σ F) : 4*scale c.t 2999999 < (finrank ℝ H₀:ℝ) := by
  by_contra! low
  obtain ⟨g,hg,e,b⟩ := h.high F d
  have s := (lower c i).trans (medium c i)
  have v := d.alpha.pad hg ((c.up (by decide : 2 ≤ 50)).trans s)
  have p := c.pos
  have le : (horizon c i:ℝ)⁻¹ ≤ ((c.z:ℝ)^8)⁻¹ := by
    apply (inv_le_inv₀ (Nat.cast_pos.mpr (hp ..)) (by positivity)).mpr
    exact_mod_cast (c.up (by decide : 8 ≤ 50)).trans s
  exact e (y.detect _ v ((b H₀ low (QuietBrackets.Stays.up y.fixed le)).trans
    (by rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith only [c.cast]))))

theorem Stage.step (h : Ground c S D n R₀ σ U V₀)
    (y : Stage c U σ F H₀ i) (l : Alphabet F) (v : W₀ ⊆ F^c.B)
    (d : LocalSet c R₀ σ W₀) (u : i < c.C) (bad : ¬Rigid c U W₀ H₀ i) :
    ∃ W, Stage c U σ W₀ W (i+1) ∧
      (finrank ℝ W:ℝ)+scale c.t 2999800 ≤ (finrank ℝ H₀:ℝ) := by
  unfold Rigid at bad
  push Not at bad
  obtain ⟨W,w,f,a,b⟩ := bad
  obtain ⟨fixed,see⟩ := y.strong l v
  have eq := together w
  have z := minus eq f fixed
  rw [←two_mul] at z
  have p : Stays U W.starProjection W₀ (2*tolerance c i) :=
    QuietBrackets.Stays.up f (by linarith only [show 0 ≤ tolerance c i by unfold tolerance;positivity])
  have t : moves c.t ≤ horizon c (i+1) :=
    c.active.trans ((c.pads (by decide)).trans ((lower ..).trans (medium ..)))
  have r := spare u
  have m := h.bracket d (show 0 < 64*horizon c (i+1) by have := hp c (i+1);omega)
    ((r.trans (medium ..)).trans ((upper ..).trans (c.up (by decide))))
  rw [←eq] at see
  have det := SuccessiveOrbits.Sees.follow see d.alpha (show W₀ ⊆ W₀^1 by simp)
    (show 1*(64*horizon c (i+1)) ≤ window c i by simpa)
  rcases divide p z d.alpha (paid u) (screen _) (screen _) m det t le_rfl with good|good
  · exact ⟨W,⟨QuietBrackets.Stays.up p (cheap u),good⟩,b⟩
  refine ⟨_,⟨QuietBrackets.Stays.up z (cheap u),good⟩,?_⟩
  have mass : (finrank ℝ W:ℝ)+finrank ℝ (Wᗮ ⊓ H₀ : Submodule ℝ E) = (finrank ℝ H₀:ℝ) := by
    exact_mod_cast Submodule.finrank_add_inf_finrank_orthogonal w
  linarith only [mass,a]
end Growth.SplittingTimes
end
@[expose] public noncomputable section
namespace Growth.SplittingTimes
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
open SuccessiveOrbits
open scoped InnerProductSpace
variable {I : ℕ}
structure Stop (c : Window) (R₀ : Finset Γ) (U : Γ →* Rot E) (σ : Γ →* G)
    (V₀ : Γ →* Rot F₀) (H₀ : Submodule ℝ E) (ξ : ℕ → Γ) (i j : ℕ) : Prop where
  list : ListOn c R₀ σ V₀ ξ
  rounds : i ≤ c.C
  place : j ≤ 32*i
  stage : Stage c U σ (orbitAt c R₀ ξ j) H₀ i
  rigid : ∀ k, j ≤ k → k ≤ j+32 → Rigid c U (orbitAt c R₀ ξ k) H₀ i

theorem stop (h : Ground c S D n R₀ σ U V₀) :
    ∃ H₀ ξ i j, Stop c R₀ U σ V₀ H₀ ξ i j := by
  obtain ⟨ξ,l⟩ := SuccessiveOrbits.choose h
  by_contra! bad
  have steps (i : ℕ) (v : i ≤ c.C) :
      ∃ H₀ j, j ≤ 32*i ∧ Stage c U σ (orbitAt c R₀ ξ j) H₀ i ∧
        (finrank ℝ H₀:ℝ)+i*scale c.t 2999800 ≤ (finrank ℝ E:ℝ) := by
    induction i with
    | zero =>
      refine ⟨⊤,0,by simp,beginAt h (l.good h (by omega)),?_⟩
      simp
    | succ i ih =>
      obtain ⟨H₀,j,p,y,b⟩ := ih (by omega)
      have a : ¬∀ k, j ≤ k → k ≤ j+32 → Rigid c U (orbitAt c R₀ ξ k) H₀ i :=
        fun v₀ => bad H₀ ξ i j ⟨l,by omega,p,y,v₀⟩
      push Not at a
      obtain ⟨k,f,w,z⟩ := a
      have lim : k ≤ 33*(c.C+1) := by omega
      obtain ⟨W,g,d⟩ := y.step h (alpha h.first) (l.sub h.first f w lim)
        (l.good h lim) v z
      refine ⟨W,k,by omega,g,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [b,d]
  obtain ⟨W,_,_,_,f⟩ := steps c.C le_rfl
  linarith only [f,h.dim,c.many,Nat.cast_nonneg (α:=ℝ) (finrank ℝ W)]

theorem Stop.bound (d : Stop c R₀ U σ V₀ H₀ ξ i j) (l : k ≤ j+32) :
    k ≤ 33*(c.C+1) := by
  have := d.place
  have := d.rounds
  omega

theorem Stop.height (d : Stop c R₀ U σ V₀ H₀ ξ i j) (h : Ground c S D n R₀ σ U V₀) :
    4*scale c.t 2999999 < (finrank ℝ H₀:ℝ) :=
  d.stage.large h (d.list.good h (d.bound (by omega)))

theorem Stop.strong (d : Stop c R₀ U σ V₀ H₀ ξ i j) (l : Alphabet R₀)
    (v : j ≤ k) (u : k ≤ j+32) :
    Stays U H₀.starProjection (orbitAt c R₀ ξ k) (tolerance c i) ∧
    Sees U σ H₀.starProjection (orbitAt c R₀ ξ k) (window c i) :=
  d.stage.strong (alpha l) (d.list.sub l v u (d.bound u))

theorem Stop.fixed (d : Stop c R₀ U σ V₀ H₀ ξ i j) (l : Alphabet R₀)
    (v : j ≤ k) (u : k ≤ j+32) :
    Stays U H₀.starProjection (orbitAt c R₀ ξ k) (c.B*(horizon c i:ℝ)⁻¹) :=
  SuccessiveOrbits.Stays.follow d.stage.fixed (d.list.sub l v u (d.bound u))
end Growth.SplittingTimes
end

/- Growth project. Quiet products separated on every tracked subspace.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.QuietSupply
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
open SuccessiveOrbits
open scoped InnerProductSpace
variable {I : ℕ}
open SplittingTimes
variable {R₁' : Finset Γ} {F₁ : Submodule ℝ F₀} {X₁ X₂ : Rot F₀}
theorem growth (c : Window) :
    c.z*(QuietBrackets.rate c.q+12*(((c.m^3:ℕ):ℝ)*cut c)) ≤ ((c.z:ℝ)^20)⁻¹ := by
  have p := c.pos
  have s : (1:ℝ) ≤ c.z := by linarith only [c.cast]
  have h : QuietBrackets.rate c.q ≤ cut c := c.squeeze.trans
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr (c.mono (by decide)))
  have g : ((c.m^3:ℕ):ℝ) ≤ c.z := Nat.cast_le.mpr c.m3
  refine (mul_le_mul_of_nonneg_left
    (add_le_add h (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g
      (show 0 ≤ cut c by unfold OrbitWindow.cut;positivity)) (by norm_num : (0:ℝ) ≤ 12))) p.le).trans ?_
  rw [OrbitWindow.cut,show (c.z:ℝ)*(((c.z:ℝ)^30)⁻¹+12*(c.z*((c.z:ℝ)^30)⁻¹)) =
    ((c.z:ℝ)+12*(c.z:ℝ)^2)/((c.z:ℝ)^30) by rw [div_eq_mul_inv];ring,
    ←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₁ : (c.z:ℝ)+12*(c.z:ℝ)^2 ≤ (c.z:ℝ)^3 := by
    have x : (13:ℝ) ≤ c.z := by linarith only [c.cast]
    nlinarith only [s,mul_le_mul_of_nonneg_right x (sq_nonneg (c.z:ℝ)),sq_nonneg ((c.z:ℝ)-1)]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ (c.z:ℝ)^20)).trans ?_
  rw [←pow_add]
  exact c.mono (by decide)

theorem enough (c : Window) : c.z+2*moves c.t ≤ c.z^2 ∧ c.z^3+2*moves c.t ≤ c.z^100 := by
  have x := c.active
  have y := c.top
  have z := c.pads (by decide : 0 < 3)
  have a : 3*c.z ≤ c.z^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  have b : 3*c.z^3 ≤ c.z^100 := (c.add (show 3 ≤ c.z by omega)).trans (c.up (by decide))
  omega

theorem localFamily (h : Ground c S D n R₀ σ U V₀)
    (s : a ∈ R₀^c.z) (z : b ∈ (ball R₀ a (moves c.t))^(c.m^3)) (ne : σ b ≠ 1) :
    LocalSet c R₀ σ (ball R₀ b (moves c.t)) := by
  have b₀ := pow_subset_pow_left (inside h.first s (enough c).1) z
  rw [←pow_mul] at b₀
  have p : b ∈ R₀^(c.z^3) := h.first.pad b₀ (by
    rw [show c.z^3=c.z^2*c.z by ring];exact Nat.mul_le_mul_left _ c.m3)
  have m := QuietBrackets.normal h.marking h.reserve h.first h.image
    (pow_pos c.zp _) ne (h.first.pad p (c.up (by decide))) le_rfl
  exact ⟨letters h.first,inside h.first p (enough c).2,m.normal,m.active⟩
end Growth.QuietSupply
end
@[expose] public noncomputable section
namespace Growth.QuietSupply
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
open SuccessiveOrbits
open scoped InnerProductSpace
variable {I : ℕ}
open SplittingTimes
variable {R₁' : Finset Γ} {F₁ : Submodule ℝ F₀} {X₁ X₂ : Rot F₀}
def Supply (c : Window) (U : Γ →* Rot E) (σ : Γ →* G) (F : Finset Γ) : Prop :=
  ∃ P : Finset Γ, P ⊆ F^(c.z^2) ∧ scale c.t 3999999 ≤ Real.log (P.image σ).card ∧
    ∀ W : Submodule ℝ E, (finrank ℝ W:ℝ) ≤ scale c.t 2999900 →
      Stays U W.starProjection F (cut c) →
      ∀ g ∈ P, ‖(op (U g)-1)*W.starProjection‖ ≤ ((c.z:ℝ)^20)⁻¹

theorem supply (h : Ground c S D n R₀ σ U V₀)
    (s : a ∈ R₀^c.z) (ne : σ a ≠ 1) (u : 2*moves c.t ≤ i) :
    Supply c U σ (ball R₀ a i) := by
  obtain ⟨b,hb,nb,r⟩ := h.quiet ne s
  have q := localFamily h s hb nb
  let Y := ball R₀ b (moves c.t)
  have sub : Y ⊆ (ball R₀ a i)^(c.m^3) := by
    have v := QuietBrackets.slide (j:=0) (p:=moves c.t) (k:=i) h.first hb (by omega)
    intro y hy
    simpa using v _ (one_mem_pow h.first.unit) y hy
  refine ⟨Y^c.z,?_,?_,?_⟩
  · have k : Y^c.z ⊆ ((ball R₀ a i)^(c.m^3))^c.z := pow_subset_pow_left sub
    rw [←pow_mul] at k
    exact k.trans (pow_subset_pow_right (letters h.first).unit
      (by rw [sq];exact Nat.mul_le_mul_right _ c.m3))
  · rw [image_pow];exact h.supply _ q
  intro W x v g hg
  have m : moves c.t+moves c.t ≤ i := by omega
  exact (accum U W.starProjection (F:=Y) (fun y hy => r.orbit h.first
    (by unfold QuietBrackets.rate;positivity) m x (by unfold OrbitWindow.cut;positivity) le_rfl v hy) hg).trans
    (growth c)

theorem full (d : Stop c R₀ U σ V₀ H₀ ξ i j) (h : Ground c S D n R₀ σ U V₀)
    (l : k ≤ j+32) : Supply c U σ (orbitAt c R₀ ξ k) := by
  have w := d.bound l
  exact supply h (d.list.seed k w) (d.list.live k w) (by
    have p := (c.add (show 2 ≤ c.z by have := c.top;omega) (j:=1)).trans
      ((c.up (by decide)).trans (room w).1)
    rw [pow_one] at p
    exact (Nat.mul_le_mul_left 2 c.active).trans p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] in
theorem diff (U : Γ →* Rot E) (P : E →L[ℝ] E) (a b : Γ) :
    ‖(op (U (a⁻¹*b))-1)*P‖ = ‖(op (U b)-op (U a))*P‖ := by
  rw [←op_left (U a),←mul_assoc,mul_sub,←map_mul,←map_mul,mul_inv_cancel_left,mul_one]
end Growth.QuietSupply
end
@[expose] public noncomputable section
namespace Growth.QuietSupply
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
open SuccessiveOrbits
open scoped InnerProductSpace
variable {I : ℕ}
open SplittingTimes
variable {R₁' : Finset Γ} {F₁ : Submodule ℝ F₀} {X₁ X₂ : Rot F₀}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] in
theorem long (z : Correspond U f F B₁ J K ε) (u : a ∈ F^m) :
    ∃ X ∈ B₁^m, Track f (U a) X (m*ε) := by
  have x : a ∈ ((joint U f F B₁ ε)^m).image (word Γ F₀) := by rw [image_pow,z.word_eq];exact u
  obtain ⟨b,l,rfl⟩ := mem_image.mp x
  refine ⟨_,?_,tracked m l⟩
  rw [←z.rot_eq,←image_pow]
  exact mem_image_of_mem _ l

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] in
theorem diff' (X₁ X₂ : Rot F₀) :
    ‖op (X₁⁻¹*X₂)-1‖ = ‖op X₁-op X₂‖ := by
  rw [←op_left X₁,mul_sub,←map_mul,mul_inv_cancel_left,mul_one,norm_sub_rev]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] in
theorem dist (l : Alphabet F) (d : Sees U σ (P+T) F k) (z : Projects f P)
    (v : a ∈ F^m) (w : b ∈ F^m) (s : m+m ≤ k)
    (ha : ‖(op (U a)-1)*T‖ ≤ 1/10^6) (hb : ‖(op (U b)-1)*T‖ ≤ 1/10^6)
    (wa : Track f (U a) X₁ (1/10^6)) (wb : Track f (U b) X₂ (1/10^6))
    (ne : σ a ≠ σ b) : 1/20000 < ‖op X₁-op X₂‖ := by
  by_contra! g
  rw [←diff'] at g
  apply ne
  have r := (wa.inv.mul wb).back z g (by norm_num)
  rw [←map_inv,←map_mul] at r
  have u : ‖(op (U (a⁻¹*b))-1)*T‖ ≤ 1/10^6+1/10^6 := by
    rw [diff,show (op (U b)-op (U a))*T =
        (op (U b)-1)*T-(op (U a)-1)*T by noncomm_ring]
    exact (norm_sub_le _ _).trans (add_le_add hb ha)
  have y := d _ (l.pad (mem_power ((l.power _).inv _ v) w) s) (by
    rw [mul_add]
    exact (norm_add_le _ _).trans ((add_le_add r u).trans (by norm_num)))
  rw [map_mul,map_inv,inv_mul_eq_one] at y
  exact y

theorem away (z : Correspond U f F B₁ J K ε)
    (p : Stays U (F₁.map f.toLinearMap).starProjection F (cut c))
    (x : ∀ W : Submodule ℝ E, (finrank ℝ W:ℝ) ≤ scale c.t 2999900 →
      Stays U W.starProjection F (cut c) →
      ‖(op (U a)-1)*W.starProjection‖ ≤ ((c.z:ℝ)^20)⁻¹)
    (h : Track f (U a) X₁ (m*ε))
    (d : (finrank ℝ F₁:ℝ) ≤ scale c.t 2999900) :
    ‖(op X₁-1)*F₁.starProjection‖ ≤ m*ε+((c.z:ℝ)^20)⁻¹ := by
  have u := x _ ((Nat.cast_le.mpr (Submodule.finrank_map_le ..)).trans d) p
  have e := add_nonneg (mul_nonneg (Nat.cast_nonneg m) z.pos) ((norm_nonneg _).trans u)
  refine ContinuousLinearMap.opNorm_le_bound _ e fun v => ?_
  exact (h.on_part u (Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_map.mpr
    ⟨_,F₁.starProjection_apply_mem v,rfl⟩))).trans
      (mul_le_mul_of_nonneg_left (F₁.norm_starProjection_apply_le _) e)
end Growth.QuietSupply
end
@[expose] public noncomputable section
namespace Growth.QuietSupply
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests
open BGT.Gap.Power.Rotations.Front.Moving
variable {Γ : Type} [Group Γ] {U : Γ →* Rot E} {σ : Γ →* G}
  {P P' H M T N : E →L[ℝ] E} {Y Z : Rot E} {a b g : Γ}
  {F Y₀ Y₁ : Finset Γ} {W : Submodule ℝ E} {ε δ : ℝ}

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
open OrbitWindow
variable {c : Window} {ξ : ℕ → Γ} {H₀ : Submodule ℝ E} {η : ℝ}
open SuccessiveOrbits
open scoped InnerProductSpace
variable {I : ℕ}
open SplittingTimes
variable {R₁' : Finset Γ} {F₁ : Submodule ℝ F₀} {X₁ X₂ : Rot F₀}
def Spread (c : Window) (B : Finset (Rot F₀)) (η : ℝ) : Prop :=
  ∃ X ⊆ B^(c.z^2), scale c.t 3999999 ≤ Real.log X.card ∧
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1/20000 < ‖op x-op y‖) ∧
    ∀ Q : Submodule ℝ F₀, (finrank ℝ Q:ℝ) ≤ scale c.t 2999800 →
      (∀ y ∈ B, commError Q.starProjection y ≤ η) →
      ∀ y ∈ X, ‖(op y-1)*Q.starProjection‖ ≤ 2*((c.z:ℝ)^20)⁻¹

theorem small (c : Window) : ((c.z:ℝ)^20)⁻¹ ≤ 1/10^6 := by
  have a := (c.mono (by decide : 1 ≤ 20))
  rw [pow_one] at a
  rw [←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [a,c.cast])

theorem spread (s : Supply c U σ F) (l : Alphabet F)
    (h : Sees U σ (P+W.starProjection) F k) (w : c.z^2+c.z^2 ≤ k)
    (p : Projects f P) (d : (finrank ℝ W:ℝ) ≤ scale c.t 2999900)
    (g : Stays U W.starProjection F (cut c))
    (z : Correspond U f F B₁ J K ε)
    (e : ((c.z^2:ℕ):ℝ)*ε ≤ ((c.z:ℝ)^20)⁻¹)
    (v : 2*(2*(ε+η)) ≤ cut c) : Spread c B₁ η := by
  obtain ⟨Y,m,b,o⟩ := s
  let A := Y.image σ
  have one (x : ↥A) : ∃ a ∈ Y, σ a = x.val := mem_image.mp x.prop
  choose a u eq using one
  choose X sub tr using fun x => long z (m (u x))
  have two (x y : ↥A) (t : x ≠ y) : 1/20000 < ‖op (X x)-op (X y)‖ := by
    refine dist l h p (m (u x)) (m (u y)) w ((o _ d g _ (u x)).trans (small c))
      ((o _ d g _ (u y)).trans (small c)) ((tr x).relax (e.trans (small c)))
      ((tr y).relax (e.trans (small c))) ?_
    rw [eq,eq]
    exact fun a => t (Subtype.ext a)
  have inj : Function.Injective X := by
    intro x y he
    by_contra t
    have hy := two x y t
    rw [he,sub_self,norm_zero] at hy
    norm_num at hy
  refine ⟨univ.image X,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact sub _
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact b
  · intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact two _ _ (fun e => ne (congrArg X e))
  intro Q x t y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  have le := x.trans (scale_mono (positive c.time).le (by norm_num : (2999800:ℝ) ≤ 2999900))
  exact (away z (transfer z t v) (fun W hd hf => o W hd hf _ (u i)) (tr _) le).trans
    (by rw [two_mul];exact add_le_add e le_rfl)
end Growth.QuietSupply
end

/- Growth project. Obtaining separated packing without extra hypotheses.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.EarlierEstimate
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Sketch
open Growth.Uniform PackingDecrease
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 110000
variable {u v : ℕ}
theorem lift (pos : 50000 ≤ u) (ratio : 8*u ≤ v)
    (given : Covers (E v) (nextDim u v)) :
    ∃ T, 100 ≤ T ∧ Pack (E v) (nextDim u v) T := by
  obtain ⟨T₀,h⟩ := given
  let T := max (max 100 T₀) (2*nextDim u v+1)
  refine ⟨T,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro t ht
  have size : 2*nextDim u v+1 ≤ T := le_max_right _ _
  have ok : T₀ ≤ T := (le_max_right 100 T₀).trans (le_max_left _ _)
  have z : RotationPacking (2^(t^(E v))) (t^nextDim u v) (2^(t^(nextDim u v+E v))) :=
    one_rotation (u:=u) (v:=v) (t:=t) (h t (ok.trans ht))
      pos ratio (size.trans ht)
  exact @z
end Growth.EarlierEstimate
end
@[expose] public noncomputable section
namespace Growth.EarlierEstimate
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Sketch
open Growth.Uniform PackingDecrease
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 110000
variable {u v : ℕ}
theorem inputs (pos : 50000 ≤ u) (h : 8*u ≤ v) :
    0 < E v ∧ 0 < nextDim u v := by
  unfold E nextDim
  omega

theorem one (starting_cover : Covers 27188000 74767000) (cover_step : Uniform.Step)
    (m : ℕ) :
    ∃ a b T, 0 < a ∧ 0 < b ∧ 100 ≤ T ∧ Pack a b T ∧
      PackingIndex.power a b = 4-1/(8*2^m:ℝ) := by
  let a := 8*2^m
  let u := 6797*(a+50000)
  let v := 8*(2^m*u)
  have big : 50000 ≤ u := by unfold u;omega
  have dv : 6797 ∣ u := ⟨_,rfl⟩
  have eq : v = a*u := (Nat.mul_assoc 8 (2^m) u).symm
  have h : 8*u ≤ v := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have room : v ≤ u*u := eq.le.trans (Nat.mul_le_mul_right _ (by unfold u;omega))
  have r := iterate (P:=Covers) (fun _ hn => starting_cover.inflate hn)
    (fun _ _ p q w => move cover_step p q w) m big dv (rfl : v=8*(2^m*u)) room
  obtain ⟨T,t,p⟩ := lift big h r
  have hp := inputs big h
  exact ⟨E v,nextDim u v,T,hp.1,hp.2,t,p,
    explicit_ratio m big (rfl : v=8*(2^m*u))⟩
end Growth.EarlierEstimate
end
@[expose] public noncomputable section
namespace Growth.EarlierEstimate
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Sketch
open Growth.Uniform PackingDecrease
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 110000
variable {u v : ℕ}
theorem near (starting_cover : Covers 27188000 74767000) (cover_step : Uniform.Step) :
    ∃ a b T, SmallRate.Estimate a b T ∧ 39999999/10^7 ≤ PackingIndex.power a b ∧
      PackingIndex.power a b < 4 := by
  obtain ⟨a,b,T,pa,pb,pt,p,e⟩ := one starting_cover cover_step 21
  refine ⟨a,b,T,⟨pa,pb,pt,p,?_,?_⟩,?_,?_⟩ <;> rw [e] <;> norm_num
end Growth.EarlierEstimate
end

/- Growth project. An affine action with simultaneous detection and quiet supply.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MarkedWindows
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
open ProjectionPrices QuietSupply SuccessiveOrbits SplittingTimes MinimalVolume
open scoped LabelledMotion
variable {A : Finset (Word G E)} {i r : ℕ} {ξ : ℕ → Γ} {W : Submodule ℝ E}
structure Model (c : Window) (S : Finset G) (D e L j : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Finset (Word G E)) : Prop where
  sized : Sized c
  real : scale c.t 1000000 = log D
  ready : ResistantSet.Ready c.t
  room : c.z^400 ≤ L
  affine : System S e L j E A
  action : ProjectionPrices.Action c S L A (lab G E) (lin G E)
  live : ∀ (F₀ : Type) [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    [FiniteDimensional ℝ F₀] (V : Word G E →* Rot F₀),
      Testable c A (lab G E) V → Ground c S D L A (lab G E) (lin G E) V

def Example (x : ℝ) :=
  ∃ (c : Window) (G : Type) (_ : Group G) (S : Finset G) (D e L j : ℕ)
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (A : Finset (Word G E)), x ≤ c.t ∧ Model c S D e L j E A

theorem examples
    (base : Growth.Uniform.Covers 27188000 74767000)
    (step : Growth.Uniform.Step) {w₀ : ℕ} (pilot : Growth.Uniform.Pilot w₀)
    (lo : 4 ≤ α) (hi : α ≤ 40000001/10^7)
    (bad : ¬∃ v, Good v α) (x : ℝ) : Example x := by
  obtain ⟨a,b,T,est,v,_⟩ := EarlierEstimate.near base step
  obtain ⟨κ,kp,ob⟩ := ProjectionFailure.examples pilot est lo hi bad
  obtain ⟨y,ry⟩ := ResistantSet.eventually base step
  let z := max (max x y) (ProjectionPrices.threshold κ a b T)
  obtain ⟨G,g,S,D,m,k,e,L,j,H,d,u,⟨E,w,i,f,A,s⟩,av⟩ := ob (scale z 1000000)
  obtain ⟨c,big,p⟩ := ProjectionPrices.choose kp v (le_max_right ..) d
  obtain ⟨x₀,y₀⟩ := max_le_iff.mp ((le_max_left ..).trans big)
  have h := fromSystem p u hi s
  exact ⟨c,G,g,S,D,e,L,j,E,w,i,f,A,x₀,p.sized,p.real,ry _ y₀,p.large u,s,h,
    fun _ _ _ _ _ test => ground p u av h test⟩

theorem Model.original (h : Model c S D e L j E A) :
    Ground c S D L A (lab G E) (lin G E) (lin G E) :=
  h.live _ _ (h.action.testable h.room)
end Growth.MarkedWindows
end
@[expose] public noncomputable section
namespace Growth.MarkedWindows
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
open ProjectionPrices QuietSupply SuccessiveOrbits SplittingTimes MinimalVolume
open scoped LabelledMotion
variable {A : Finset (Word G E)} {i r : ℕ} {ξ : ℕ → Γ} {W : Submodule ℝ E}
structure Common (c : Window) (S : Finset G) (D L : ℕ) (R : Finset Γ)
    (σ : Γ →* G) (U : Γ →* Rot E) (V : Γ →* Rot F₀)
    (W : Submodule ℝ E) (ξ : ℕ → Γ) (i r : ℕ) : Prop where
  input : Ground c S D L R σ U V
  endAt : Stop c R U σ V W ξ i r
  height : 4*scale c.t 2999999 < (Module.finrank ℝ W:ℝ)
  supply : ∀ k, r ≤ k → k ≤ r+32 → Supply c U σ (orbitAt c R ξ k)

theorem common (h : Ground c S D L R σ U V) :
    ∃ W ξ i r, Common c S D L R σ U V W ξ i r := by
  obtain ⟨W,ξ,i,r,d⟩ := stop h
  exact ⟨W,ξ,i,r,h,d,d.height h,fun _ _ l => QuietSupply.full d h l⟩

theorem Model.common (h : Model c S D e L j E A)
    (V : Word G E →* Rot F₀) (v : Testable c A (lab G E) V) :
    ∃ W ξ i r, Common c S D L A (lab G E) (lin G E) V W ξ i r :=
  MarkedWindows.common (h.live _ V v)

theorem Common.at_letter (g : Common c S D L R σ U V W ξ i r) (v : r ≤ k) (u : k ≤ r+32) :
    LocalSet c R σ (orbitAt c R ξ k) ∧ Rigid c U (orbitAt c R ξ k) W i ∧
    CornerBounds.Stays U W.starProjection (orbitAt c R ξ k) (c.B*(horizon c i:ℝ)⁻¹) ∧
    MatrixDetection.Sees U σ W.starProjection (orbitAt c R ξ k) (window c i) :=
  ⟨g.endAt.list.good g.input (g.endAt.bound u),g.endAt.rigid k v u,
    g.endAt.fixed g.input.first v u,(g.endAt.strong g.input.first v u).2⟩

theorem Common.transport (g : Common c S D L R σ U V W ξ i r)
    (v : r ≤ k) (w : k < j) (u : j ≤ r+32) :
    MovingLetters.Slide R (orbitAt c R ξ j) (orbitAt c R ξ k) (c.z^40) c.B :=
  g.endAt.list.slide g.input.first w (by omega) (g.endAt.bound u)

theorem Common.small_images (g : Common c S D L R σ U V W ξ i r)
    (_v : r ≤ k) (u : k < r+32) (Q : Submodule ℝ F₀) (δ : ℝ)
    (p : (Module.finrank ℝ Q:ℝ) ≤ scale c.t 2500000) (t₁ : 0 ≤ δ) (t₂ : δ ≤ OrbitWindow.cut c)
    (h : CornerBounds.Stays V Q.starProjection (orbitAt c R ξ k) δ)
    (x) (a : x ∈ orbitAt c R ξ (k+1)) :
    ‖(op (V x)-1)*Q.starProjection‖ ≤ OrbitWindow.gain c + c.B*δ :=
  g.endAt.list.controls g.input.first (g.endAt.bound u) p t₁ t₂ h x a
end Growth.MarkedWindows
end
