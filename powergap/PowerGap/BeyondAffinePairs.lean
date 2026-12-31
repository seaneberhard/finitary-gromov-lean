/- Growth project. Quantitative control of an orbit of affine
   isometries from the convex hull of the displacements. Apache-2.0. -/
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import PowerGap.VolumeCost
public import PowerGap.RealTrace
public import PowerGap.BeyondPolarization
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.Basis
public import PowerGap.BeyondPhases

@[expose] public noncomputable section
namespace Growth.Steering
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}

/-- The group can be free on the letters. The action at this stage is exact. -/
structure Walk (A : ℕ → Set Γ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MulAction Γ E] : Prop where
  one : ∀ n, (1 : Γ) ∈ A n
  inverse : ∀ {n g}, g ∈ A n → g⁻¹ ∈ A n
  product : ∀ {n m g h}, g ∈ A n → h ∈ A m → g*h ∈ A (n+m)
  iso : ∀ (g : Γ) (x y : E), dist (g • x) (g • y) = dist x y

/-- One-sided support in every direction, supplied by a centered jump law. -/
def Spans (A : ℕ → Set Γ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MulAction Γ E] (η B : ℝ) :=
  ∀ x : E, ∃ g ∈ A 1, ‖g • (0 : E)‖ ≤ B ∧ η*‖x‖ ≤ ⟪x, g • (0 : E)⟫

structure Bounds (η B r : ℝ) : Prop where
  pos : 0 < η
  le : η ≤ r
  large : B^2 ≤ η*r

theorem drop (v : Bounds η B r) {x y : E} (a : r ≤ ‖x‖)
    (b : ‖y‖ ≤ B) (c : η*‖x‖ ≤ ⟪x,y⟫) : dist x y + η/2 ≤ ‖x‖ := by
  have h := v.le.trans a
  have h₀ := v.pos
  have m := v.large.trans (mul_le_mul_of_nonneg_left a h₀.le)
  have h₂ : ‖y‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg y) b _
  have q : ‖x-y‖^2 ≤ (‖x‖-η/2)^2 := by
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg η]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x-y)]

end Growth.Steering
end
@[expose] public noncomputable section
namespace Growth.Steering
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}

theorem advance (h : Walk A E) (p : Spans A E η B) (v : Bounds η B r)
    {x : E} (a : r ≤ ‖x‖) : ∃ g ∈ A 1, ‖g • x‖ + η/2 ≤ ‖x‖ := by
  obtain ⟨g,hg,b,c⟩ := p x
  refine ⟨g⁻¹,h.inverse hg,?_⟩
  have d := h.iso g (g⁻¹ • x) 0
  rw [smul_inv_smul,dist_zero_right] at d
  rw [← d]
  exact drop v a b c

theorem reach (h : Walk A E) (p : Spans A E η B) (v : Bounds η B r)
    (n : ℕ) {x : E} (a : ‖x‖ ≤ r+(n:ℝ)*(η/2)) : ∃ g ∈ A n, ‖g • x‖ ≤ r := by
  induction n generalizing x with
  | zero =>
    refine ⟨1,h.one _,?_⟩
    simpa using a
  | succ n ih =>
    rcases le_total ‖x‖ r with b|b
    · exact ⟨1,h.one _,by simpa using b⟩
    obtain ⟨g,hg,u⟩ := advance h p v b
    rw [Nat.cast_succ] at a
    obtain ⟨k,hk,m⟩ := ih (x := g • x) (by linarith)
    exact ⟨k*g,h.product hk hg,by rw [mul_smul]; exact m⟩

theorem move (h : Walk A E) (p : Spans A E η B) (v : Bounds η B r)
    (a : R ≤ r+(n:ℝ)*(η/2)) {x y : E} (b : ‖x‖ ≤ R) (c : ‖y‖ ≤ R) :
    ∃ g ∈ A (n+n), dist (g • x) y ≤ 2*r := by
  obtain ⟨u,hu,U⟩ := reach h p v n (b.trans a)
  obtain ⟨z,hz,Z⟩ := reach h p v n (c.trans a)
  refine ⟨z⁻¹*u,h.product (h.inverse hz) hu,?_⟩
  rw [mul_smul,← h.iso z,smul_inv_smul]
  have m := dist_triangle (u • x) 0 (z • y)
  rw [dist_zero_right, dist_zero_left] at m
  linarith

end Growth.Steering
end
@[expose] public noncomputable section
namespace Growth.Steering
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}

theorem support {I : Type*} (s : Finset I) (p t : I → ℝ) (L d : ℝ)
    (lp : 0 < L) (dp : 0 < d) (w : ∀ i ∈ s, 0 ≤ p i) (total : ∑ i ∈ s, p i = 1)
    (b : ∀ i ∈ s, |t i| ≤ L) (mean : -d ≤ ∑ i ∈ s, p i*t i)
    (second : 4*L*d ≤ ∑ i ∈ s, p i*t i^2) :
    ∃ i ∈ s, d ≤ t i := by
  by_contra! bad
  have z : ∑ i ∈ s, p i*t i^2 + L*(∑ i ∈ s, p i*t i) ≤
      2*L*d*∑ i ∈ s, p i := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨lo,up⟩ := abs_le.mp (b i hi)
    have a : t i^2 + L*t i ≤ 2*L*d := by
      nlinarith [mul_le_mul_of_nonneg_right (bad i hi).le (show 0 ≤ t i+L by linarith),
        mul_nonneg dp.le (sub_nonneg.mpr up)]
    nlinarith [mul_le_mul_of_nonneg_left a (w i hi)]
  rw [total] at z
  nlinarith [mul_le_mul_of_nonneg_left mean lp.le, mul_pos lp dp]

theorem via_law (h : Walk A E) {I : Type*} (s : Finset I) (p : I → ℝ) (f : I → Γ)
    (hp : 0 < η) (bp : 0 < B) (w : ∀ i ∈ s, 0 ≤ p i) (total : ∑ i ∈ s, p i = 1)
    (word : ∀ i ∈ s, f i ∈ A 1) (b : ∀ i ∈ s, ‖f i • (0:E)‖ ≤ B)
    (mean : ∀ x : E, -(η*‖x‖) ≤ ∑ i ∈ s, p i*⟪x,f i • (0:E)⟫)
    (second : ∀ x : E, 4*B*η*‖x‖^2 ≤ ∑ i ∈ s, p i*⟪x,f i • (0:E)⟫^2) :
    Spans A E η B := by
  intro x
  by_cases e : x = 0
  · refine ⟨1,h.one _,?_⟩
    simp [e,bp.le]
  have xx := norm_pos_iff.mpr e
  obtain ⟨i,hi,a⟩ := support s p (fun i => ⟪x,f i • (0:E)⟫) (‖x‖*B) (η*‖x‖)
    (mul_pos xx bp) (mul_pos hp xx) w total
    (fun i hi => (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left
      (b i hi) xx.le)) (mean x) (by nlinarith only [second x])
  exact ⟨f i,word i hi,b i hi,a⟩

end Growth.Steering
end


/- Growth project. Counting near fixed centers in an approximate
   affine model by moving them through a separated orbit. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.OrbitCount
open Steering
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}

/-- A finite window. Words in the same fibre of the homomorphism give
    nearby values on the ball. No exact action by G is needed. -/
structure Window (A : ℕ → Set Γ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MulAction Γ E] (π : Γ →* G) (S : Finset Γ) (T : Finset G)
    (n m : ℕ) (R r : ℝ) : Prop where
  short : ∀ g ∈ S, g ∈ A m
  unique : Set.InjOn π (S : Set Γ)
  long : ∀ g ∈ A (n+n+m), π g ∈ T
  agree : ∀ g ∈ A (n+n+m), ∀ h ∈ A (n+n+m), π g = π h →
    ∀ x : E, ‖x‖ ≤ R → dist (g • x) (h • x) ≤ r

structure Net (Y : Finset E) (R r : ℝ) : Prop where
  small : ∀ y ∈ Y, ‖y‖ ≤ R
  apart : ∀ y ∈ Y, ∀ z ∈ Y, dist y z ≤ 11*r → y = z

theorem translate (h : Walk A E) {g s : Γ} {x y : E}
    (a : dist (s • x) x ≤ 3*r) (b : dist (g • x) y ≤ 2*r) :
    dist ((g*s) • x) y ≤ 5*r := by
  rw [mul_smul]
  have c := dist_triangle (g • s • x) (g • x) y
  rw [h.iso] at c
  linarith

def near (S : Finset Γ) (x : E) (r : ℝ) : Finset Γ :=
  S.filter fun g => dist (g • x) x ≤ 3*r

theorem at_point (h : Walk A E) (p : Spans A E η B) (v : Bounds η B r)
    (a : R ≤ r+(n:ℝ)*(η/2)) (w : Window A E π S T n m R r) (e : Net Y R r)
    {x : E} (b : ‖x‖ ≤ R) : Y.card * (near S x r).card ≤ T.card := by
  have sel : ∀ y ∈ Y, ∃ g ∈ A (n+n), dist (g • x) y ≤ 2*r :=
    fun _ hy => move h p v a b (e.small _ hy)
  choose! f hf hmov using sel
  rw [← card_product]
  apply card_le_card_of_injOn (fun u => π (f u.1 * u.2))
  · intro u hu
    obtain ⟨u1,u2⟩ := mem_product.mp hu
    exact w.long _ (h.product (hf _ u1) (w.short _ (mem_filter.mp u2).1))
  · rintro ⟨y,g⟩ yy ⟨z,k⟩ zz eq
    change π (f y*g) = π (f z*k) at eq
    obtain ⟨hy,hg⟩ := mem_product.mp yy
    obtain ⟨hz,hk⟩ := mem_product.mp zz
    change y ∈ Y at hy
    change z ∈ Y at hz
    obtain ⟨gg,dg⟩ := mem_filter.mp hg
    obtain ⟨kk,dk⟩ := mem_filter.mp hk
    have qa := w.agree _ (h.product (hf y hy) (w.short g gg))
      _ (h.product (hf z hz) (w.short k kk)) eq x b
    have qb := translate h (s := g) dg (hmov y hy)
    have qc := translate h (s := k) dk (hmov z hz)
    have yz := e.apart y hy z hz (by
      have d := dist_triangle y ((f y*g) • x) z
      rw [dist_comm y ((f y*g) • x)] at d
      linarith [dist_triangle ((f y*g) • x) ((f z*k) • x) z])
    subst z
    rw [map_mul,map_mul] at eq
    exact Prod.ext rfl (w.unique gg kk (mul_left_cancel eq))

end Growth.OrbitCount
end
@[expose] public noncomputable section
namespace Growth.OrbitCount
open Steering
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

variable {E Γ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}

def visits (Z : Finset E) (g : Γ) (r : ℝ) : Finset E :=
  Z.filter fun x => dist (g • x) x ≤ 3*r

omit [InnerProductSpace ℝ E] in
theorem exchange (S : Finset Γ) (Z : Finset E) (r : ℝ) :
    ∑ g ∈ S, (visits Z g r).card = ∑ x ∈ Z, (near S x r).card := by
  simp only [visits,near,card_filter]
  exact sum_comm

theorem count (h : Walk A E) (p : Spans A E η B) (v : Bounds η B r)
    (a : R ≤ r+(n:ℝ)*(η/2)) (w : Window A E π S T n m R r) (e : Net Y R r)
    (c : ∀ x ∈ Z, ‖x‖ ≤ R) {D : Finset Γ} (i : D ⊆ S) {K : ℕ}
    (many : ∀ g ∈ D, K ≤ (visits Z g r).card) :
    Y.card * (D.card * K) ≤ Z.card * T.card := by
  calc
    _ ≤ Y.card * (∑ g ∈ S, (visits Z g r).card) := by
      apply Nat.mul_le_mul_left
      have l := sum_le_sum many
      simp only [sum_const, smul_eq_mul] at l
      exact l.trans (sum_le_sum_of_subset i)
    _ ≤ _ := by
      rw [exchange,mul_sum]
      have t := sum_le_sum (s := Z) fun x hx => at_point h p v a w e (c x hx)
      simpa only [sum_const,smul_eq_mul] using t

end Growth.OrbitCount
end

/- Growth project. Euclidean nets for the fixed-centre count.
   Apache-2.0. Uses VolumeCost of the growth proof. -/

@[expose] public noncomputable section
namespace Growth.SteeringVolume
open Steering OrbitCount BGT.Gap.Power.Rotations
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

open Metric MeasureTheory Module
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

theorem grid (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : ℝ) {b : ℝ} (bp : 0 < b) :
    ∃ t : Finset E, (∀ x ∈ t, ‖x‖ ≤ R) ∧
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → b < dist x y) ∧
      ∀ x : E, ‖x‖ ≤ R → ∃ y ∈ t, dist x y < 2*b := by
  obtain ⟨s,sub,fin,cov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0:E) R) bp
  obtain ⟨t,ts,sep,cover⟩ := net_exists fin.toFinset id bp.le
  refine ⟨t,fun x hx => ?_, ?_, ?_⟩
  · simpa using mem_closedBall.mp (sub (fin.mem_toFinset.mp (ts hx)))
  · intro x hx y hy ne
    rw [dist_eq_norm]
    exact sep x hx y hy ne
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (cov (show x ∈ closedBall 0 R by simpa using hx))
  obtain ⟨z,hz,c⟩ := cover y (fin.mem_toFinset.mpr hy)
  refine ⟨z,hz,?_⟩
  change ‖y-z‖ ≤ b at c
  rw [← dist_eq_norm] at c
  linarith [mem_ball.mp hxy, dist_triangle x y z]

theorem enough {b : ℝ} (bp : 0 < b) (range : 2^a*b ≤ R)
    (cov : ∀ x : E, ‖x‖ ≤ R → ∃ y ∈ Y, dist x y < b) :
    2^(a*finrank ℝ E) ≤ Y.card := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have sub : ball (0:E) (2^a*b) ⊆ ⋃ i ∈ Y, ball i b := by
    intro x hx
    have g := mem_ball.mp hx
    rw [dist_zero_right] at g
    obtain ⟨i,hi,h⟩ := cov x (g.le.trans range)
    exact Set.mem_iUnion₂.mpr ⟨i,hi,mem_ball.mpr h⟩
  have t := (measure_mono (μ := μ) sub).trans
    (measure_biUnion_finset_le Y (fun i => ball i b))
  rw [μ.addHaar_ball_mul_of_pos 0 (by positivity : (0:ℝ) < 2^a)] at t
  simp only [μ.addHaar_ball_center,Finset.sum_const,nsmul_eq_mul] at t
  have c := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ bp).ne'
    measure_ball_lt_top.ne).mp t
  rw [pow_mul]
  exact_mod_cast c

end Growth.SteeringVolume
end
@[expose] public noncomputable section
namespace Growth.SteeringVolume
open Steering OrbitCount BGT.Gap.Power.Rotations
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

open Metric MeasureTheory Module
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

theorem lower (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (rp : 0 < r) (low : 2^a*(22*r) ≤ R) :
    ∃ Y : Finset E, Net Y R r ∧ 2^(a*finrank ℝ E) ≤ Y.card := by
  obtain ⟨t,sm,sep,c⟩ := grid E R (show 0 < 11*r by positivity)
  exact ⟨t,⟨sm,fun x i y j u => by_contra fun ne => (sep _ i _ j ne).not_ge u⟩,
    enough (by positivity : 0 < 2*(11*r)) (by linarith) c⟩

theorem upper (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (rp : 0 < r) (high : R ≤ 2^a*(48*r)) :
    ∃ Z : Finset E, (∀ x ∈ Z, ‖x‖ ≤ R) ∧ Z.card ≤ 2^((a+8)*finrank ℝ E) ∧
      ∀ x : E, ‖x‖ ≤ R → ∃ y ∈ Z, dist x y ≤ r := by
  obtain ⟨t,sm,sep,c⟩ := grid E R (show 0 < r/2 by positivity)
  refine ⟨t,sm,ball_count t id (by positivity : 0 < r/4) ?_ sm ?_,?_⟩
  · rw [pow_add]
    have t₁ : 1 ≤ (2:ℝ)^a := one_le_pow₀ (by norm_num)
    nlinarith
  · intro x i y j ne
    have h := sep _ i _ j ne
    rw [dist_eq_norm] at h
    change r/4+r/4 ≤ ‖x-y‖
    linarith
  · intro x hx
    obtain ⟨y,i,h⟩ := c x hx
    exact ⟨y,i,by linarith⟩

end Growth.SteeringVolume
end

/- Growth project. A count of approximately fixed affine balls.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.AffinePatch
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

open Metric MeasureTheory Module
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

/-- An f-dimensional affine ball of points moved at most r. -/
def Patch (g : Γ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MulAction Γ E] (R r : ℝ) (f : ℕ) : Prop :=
  ∃ (F : Submodule ℝ E) (u : E), f ≤ finrank ℝ F ∧ ‖u‖ ≤ R/2 ∧
    ∀ y : F, ‖y‖ ≤ R/2 → dist (g • (u+y.val)) (u+y.val) ≤ r

theorem record (h : Walk A E) (rp : 0 < r) (low : 2^a*(22*r) ≤ R/2)
    (cover : ∀ x : E, ‖x‖ ≤ R → ∃ y ∈ Z, dist x y ≤ r)
    {g : Γ} {f : ℕ} (q : Patch g E R r f) : 2^(a*f) ≤ (visits Z g r).card := by
  obtain ⟨F,u,d,b,p⟩ := q
  obtain ⟨Y,e,s⟩ := lower F rp low
  have sel : ∀ y ∈ Y, ∃ z ∈ Z, dist (u+y.val) z ≤ r := by
    intro y i
    refine cover _ ((norm_add_le _ _).trans ?_)
    have le : ‖y.val‖ ≤ R/2 := e.small y i
    linarith
  choose! k z close using sel
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left a d)).trans
    (s.trans (card_le_card_of_injOn k ?_ ?_))
  · intro y i
    refine mem_filter.mpr ⟨z _ i,?_⟩
    have c := close y i
    have x := p y (e.small _ i)
    have H := dist_triangle (g • k y) (g • (u+y.val)) (k y)
    rw [h.iso,dist_comm (k y)] at H
    linarith [dist_triangle (g • (u+y.val)) (u+y.val) (k y)]
  · intro y i v j eq
    have c := dist_triangle_right (u+y.val) (u+v.val) (k y)
    rw [dist_add_left,eq] at c
    have a' := close y i
    rw [eq] at a'
    apply e.apart y i v j
    change dist y.val v.val ≤ 11*r
    linarith [close v j]

end Growth.AffinePatch
end
@[expose] public noncomputable section
namespace Growth.AffinePatch
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

open Metric MeasureTheory Module
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

theorem bound (h : Walk A E) (p : Spans A E η B) (v : Bounds η B r)
    (range : R ≤ r+(n:ℝ)*(η/2)) (w : Window A E π S T n m R r)
    (low : 2^a*(22*r) ≤ R/2) (high : R ≤ 2^a*(48*r))
    {D : Finset Γ} (i : D ⊆ S) {f : ℕ}
    (patches : ∀ g ∈ D, Patch g E R r f) :
    D.card * 2^(a*f) ≤ 2^(8*finrank ℝ E) * T.card := by
  have rp := v.pos.trans_le v.le
  have lp : 2^a*(22*r) ≤ R := by
    linarith [show 0 < (2:ℝ)^a*(22*r) by positivity]
  obtain ⟨Y,e,ly⟩ := lower E rp lp
  obtain ⟨Z,c,uz,cov⟩ := upper E rp high
  have b := count h p v range w e c i
    (fun g hg => record h rp low cov (patches g hg))
  have q := (Nat.mul_le_mul_right _ ly).trans (b.trans (Nat.mul_le_mul_right _ uz))
  rw [add_mul,pow_add,mul_assoc] at q
  exact le_of_mul_le_mul_left q (by positivity)

theorem rare (h : Walk A E) (p : Spans A E η B) (v : Bounds η B r)
    (range : R ≤ r+(n:ℝ)*(η/2)) (w : Window A E π S T n m R r)
    (low : 2^a*(22*r) ≤ R/2) (high : R ≤ 2^a*(48*r))
    {D : Finset Γ} (i : D ⊆ S) {f : ℕ}
    (patches : ∀ g ∈ D, Patch g E R r f)
    {b k : ℕ} (cost : T.card ≤ 2^b*S.card) (slack : k + (8*finrank ℝ E+b) ≤ a*f) :
    2^k * D.card ≤ S.card := by
  have q := (bound h p v range w low high i patches).trans (Nat.mul_le_mul_left _ cost)
  rw [← mul_assoc, ← pow_add] at q
  apply le_of_mul_le_mul_left (a := 2^(8*finrank ℝ E+b)) _ (by positivity)
  calc
    _ = D.card * 2^(k+(8*finrank ℝ E+b)) := by rw [pow_add]; ring
    _ ≤ D.card * 2^(a*f) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) slack)
    _ ≤ _ := q

end Growth.AffinePatch
end

/- Growth project. A large almost fixed space from a returning
   power whose earlier real traces have small sum. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FixedSlice
open Finset Module Submodule ContinuousLinearMap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 350000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X M S : E →L[ℝ] E} {q f : ℕ} {ε : ℝ}
    {b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E}
    {a : Fin (finrank ℝ E) → ℝ} {Y : Finset (Fin (finrank ℝ E))}
omit [FiniteDimensional ℝ E] in
theorem big_rank (dg : Diagonal b S a) (sz : ‖S‖ ≤ 2*(q:ℝ))
    (tr : dR E ≤ realTr S) (out : ∀ i ∉ Y, a i ≤ 1/2) :
    finrank ℝ E ≤ 4*q*Y.card := by
  have u : ∀ i, a i ≤ 2*(q:ℝ) := by
    intro i
    have e := (S.le_opNorm (b i)).trans
      (mul_le_mul_of_nonneg_right sz (norm_nonneg _))
    rw [dg.eval,norm_smul,b.orthonormal.norm_eq_one,Real.norm_eq_abs,mul_one,mul_one] at e
    exact (le_abs_self _).trans e
  rw [realTr_basis b] at tr
  simp only [dg.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
    one_pow,mul_one] at tr
  have l : ∑ i, a i ≤ (∑ _i : Fin (finrank ℝ E), (1:ℝ)/2) + ∑ _i ∈ Y, 2*(q:ℝ) := by
    rw [← sum_add_sum_compl Y a,← sum_add_sum_compl Y (fun _ => (1:ℝ)/2)]
    have r := sum_le_sum (s := Yᶜ) fun i hi => out i (mem_compl.mp hi)
    have s := sum_le_sum (s := Y) fun i _ => u i
    linarith only [r,s,sum_nonneg (s := Y) (fun _ _ => by norm_num : ∀ _ ∈ Y, (0:ℝ) ≤ 1/2)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  unfold dR at tr
  have d : (finrank ℝ E:ℝ) ≤ 4*q*Y.card := by linarith only [tr,l]
  exact_mod_cast d

end Growth.FixedSlice
end
@[expose] public noncomputable section
namespace Growth.FixedSlice
open Finset Module Submodule ContinuousLinearMap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 350000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X M S : E →L[ℝ] E} {q f : ℕ} {ε : ℝ}
    {b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E}
    {a : Fin (finrank ℝ E) → ℝ} {Y : Finset (Fin (finrank ℝ E))}

omit [FiniteDimensional ℝ E] in
theorem one_axis (dg : Diagonal b S a) (eps : 0 ≤ ε) (small : ‖X*S‖ ≤ 2*ε)
    {i} (hi : 1/2 ≤ a i) : ‖X (b i)‖ ≤ 4*ε := by
  have u := ((X*S).le_opNorm (b i)).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  change ‖X (S (b i))‖ ≤ 2*ε*‖b i‖ at u
  rw [dg.eval,map_smul,norm_smul,b.orthonormal.norm_eq_one,mul_one,
    Real.norm_eq_abs,abs_of_pos (by linarith : 0 < a i)] at u
  nlinarith [norm_nonneg (X (b i))]

theorem all_axes (dg : Diagonal b S a) (eps : 0 ≤ ε) (small : ‖X*S‖ ≤ 2*ε)
    (inside : ∀ i ∈ Y, 1/2 ≤ a i) {x : E} (hx : x ∈ axis b Y) :
    ‖X x‖ ≤ (finrank ℝ E:ℝ)*(4*ε)*‖x‖ := by
  have term : ∀ i, ‖⟪b i,x⟫ • X (b i)‖ ≤ 4*ε*‖x‖ := by
    intro i
    rw [norm_smul,Real.norm_eq_abs]
    by_cases hi : i ∈ Y
    · have h := abs_real_inner_le_norm (b i) x
      rw [b.orthonormal.norm_eq_one,one_mul] at h
      rw [mul_comm]
      exact mul_le_mul (one_axis dg eps small (inside _ hi)) h (abs_nonneg _) (by positivity)
    have g := inner_starProjection_left_eq_right (axis b Y) (b i) x
    rw [axis_proj,ite_eq_right hi,zero_smul,inner_zero_left,starProjection_eq_self_iff.mpr hx] at g
    rw [← g,abs_zero,zero_mul]
    positivity
  calc
    _ = ‖X (∑ i, ⟪b i,x⟫ • b i)‖ := by rw [b.sum_repr']
    _ ≤ ∑ _i : Fin (finrank ℝ E), 4*ε*‖x‖ := by
      simp only [map_sum,map_smul]
      exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => term i)
    _ = _ := by simp [mul_assoc]

theorem axes (symm : S.toLinearMap.IsSymmetric) (sz : ‖S‖ ≤ 2*(q:ℝ))
    (tr : dR E ≤ realTr S) (eps : 0 ≤ ε) (small : ‖X*S‖ ≤ 2*ε) :
    ∃ F : Submodule ℝ E, finrank ℝ E ≤ 4*q*finrank ℝ F ∧
      ∀ x ∈ F, ‖X x‖ ≤ (finrank ℝ E:ℝ)*(4*ε)*‖x‖ := by
  obtain ⟨b,a,dg⟩ := exists_diagonal symm
  let Y : Finset (Fin (finrank ℝ E)) := {i | 1/2 ≤ a i}
  refine ⟨axis b Y,?_,fun x hx => all_axes dg eps small
    (fun i hi => (mem_filter.mp hi).2) hx⟩
  rw [axis_rank]
  exact big_rank dg sz tr fun i hi => le_of_not_gt fun u =>
    hi (mem_filter.mpr ⟨mem_univ _,u.le⟩)

end Growth.FixedSlice
end
@[expose] public noncomputable section
namespace Growth.FixedSlice
open Finset Module Submodule ContinuousLinearMap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 350000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X M S : E →L[ℝ] E} {q f : ℕ} {ε : ℝ}
    {b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E}
    {a : Fin (finrank ℝ E) → ℝ} {Y : Finset (Fin (finrank ℝ E))}

theorem flipped {U : Rot E} (small : ‖M*(op U-1)‖ ≤ ε) :
    ‖(op U-1) * adjoint M‖ ≤ ε := by
  have z : op U * adjoint (op U-1) = 1-op U := by
    rw [map_sub,adjoint_one,mul_sub,mul_one,counit]
    change op U * op U⁻¹ - op U = _
    rw [← map_mul,mul_inv_cancel,map_one]
  have e : (op U-1)*adjoint M = -(op U * adjoint (M*(op U-1))) := by
    rw [transpose_mul,← mul_assoc,z,← neg_mul,neg_sub]
  rw [e,norm_neg]
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_op U)).trans small

theorem self_sum (M : E →L[ℝ] E) : (M+adjoint M).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪(M+adjoint M) x,y⟫ = ⟪x,(M+adjoint M) y⟫
  rw [← adjoint_inner_left,map_add,adjoint_adjoint,add_comm]

theorem fixed (U : Rot E) (tr : dR E ≤ 2*∑ i ∈ range q, realTr (op (U^i)))
    (small : ‖op (U^q) - 1‖ ≤ ε) :
    ∃ F : Submodule ℝ E, finrank ℝ E ≤ 4*q*finrank ℝ F ∧
      ∀ x ∈ F, ‖U x - x‖ ≤ (finrank ℝ E:ℝ)*(4*ε)*‖x‖ := by
  let M := ∑ i ∈ range q, op U^i
  have b : ‖M‖ ≤ (q:ℝ) := by
    have y := sum_le_sum (s := range q) fun i _ => norm_op (U^i)
    simp only [map_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at y
    exact (norm_sum_le _ _).trans y
  have c : ‖M+adjoint M‖ ≤ 2*(q:ℝ) := by
    refine (norm_add_le _ _).trans ?_
    rw [adjoint.norm_map]
    linarith
  have t : dR E ≤ realTr (M+adjoint M) := by
    rw [map_add,realTr_adj,← two_mul]
    simp only [M,map_sum,map_pow] at tr ⊢
    exact tr
  have ep := (norm_nonneg _).trans small
  rw [map_pow] at small
  have y : ‖(op U-1)*(M+adjoint M)‖ ≤ 2*ε := by
    rw [mul_add,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (flipped (by rwa [show M = ∑ i ∈ range q, op U^i from rfl,geom_sum_mul])))
    rwa [show M = ∑ i ∈ range q, op U^i from rfl,mul_geom_sum]
  exact axes (self_sum M) c t ep y

end Growth.FixedSlice
end

/- Growth project. Affine returns, including the translation.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.AffineReturn
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

open AffinePatch FixedSlice Module
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}
variable {g : Γ} {U : Rot E} {q f : ℕ} {ε : ℝ}

/-- The linear part of a particular word. -/
def LinearPart (g : Γ) (U : Rot E) : Prop :=
  ∀ x : E, g • x = U x + g • (0:E)

omit [FiniteDimensional ℝ E] in
theorem linear (p : LinearPart g U) (i : ℕ) (x : E) :
    g^i • x = (U^i) x + g^i • (0:E) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',pow_succ',mul_smul,mul_smul,p,ih,map_add]
    change _ = U ((U^i) x) + g • (g^i • (0:E))
    rw [p (g^i • (0:E))]
    abel

omit [FiniteDimensional ℝ E] in
theorem center (p : LinearPart g U) (pq : 0 < q)
    (size : ∀ i < q, ‖g^i • (0:E)‖ ≤ R/2)
    (last : ‖g^q • (0:E)‖ ≤ (q:ℝ)*(r/2)) :
    ∃ u : E, ‖u‖ ≤ R/2 ∧ ‖g • u-u‖ ≤ r/2 := by
  let x (i : ℕ) := g^i • (0:E)
  let v := ∑ i ∈ range q, x i
  let u := (q:ℝ)⁻¹ • v
  have qq : 0 < (q:ℝ) := by exact_mod_cast pq
  have e : (q:ℝ) • u = v := smul_inv_smul₀ qq.ne' v
  refine ⟨u,?_⟩
  constructor
  · apply le_of_mul_le_mul_left _ qq
    rw [← Real.norm_of_nonneg qq.le,← norm_smul,e,Real.norm_of_nonneg qq.le]
    refine (norm_sum_le _ _).trans ?_
    have y := sum_le_sum (s := range q) fun i hi => size i (mem_range.mp hi)
    simpa only [sum_const,card_range,nsmul_eq_mul] using y
  · have a : (q:ℝ) • (g • u-u) = x q := by
      rw [p,smul_sub,smul_add,← map_smul,e]
      calc
        _ = ∑ i ∈ range q, (x (i+1)-x i) := by
          have hi (i : ℕ) : x (i+1) = U (x i) + g • (0:E) := by
            dsimp [x]
            rw [pow_succ',mul_smul,p]
          simp only [hi,sum_sub_distrib,sum_add_distrib,sum_const,card_range,
            ← Nat.cast_smul_eq_nsmul ℝ, v,map_sum]
        _ = _ := by rw [sum_range_sub];simp [x]
    apply le_of_mul_le_mul_left _ qq
    rw [← Real.norm_of_nonneg qq.le,← norm_smul,a,Real.norm_of_nonneg qq.le]
    exact last

end Growth.AffineReturn
end
@[expose] public noncomputable section
namespace Growth.AffineReturn
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

open AffinePatch FixedSlice Module
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}
variable {g : Γ} {U : Rot E} {q f : ℕ} {ε : ℝ}

structure Turn (g : Γ) (U : Rot E) (q : ℕ) (R r ε : ℝ) : Prop where
  pos : 0 < q
  part : LinearPart g U
  trace : dR E ≤ 2*∑ i ∈ range q, realTr (op (U^i))
  small : ‖op (U^q) - 1‖ ≤ ε
  size : ∀ i < q, ‖g^i • (0:E)‖ ≤ R/2
  last : ‖g^q • (0:E)‖ ≤ (q:ℝ)*(r/2)
  error : (finrank ℝ E:ℝ)*(4*ε)*(R/2) ≤ r/2

theorem patch (x : Turn g U q R r ε) (d : 4*q*f ≤ finrank ℝ E) :
    Patch g E R r f := by
  obtain ⟨F,rank,e⟩ := fixed U x.trace x.small
  obtain ⟨u,b,h⟩ := center x.part x.pos x.size x.last
  have ep := (norm_nonneg _).trans x.small
  have pp := x.pos
  refine ⟨F,u,le_of_mul_le_mul_left (d.trans rank) (by positivity),b,?_⟩
  intro y hy
  have a := (e y y.prop).trans ((mul_le_mul_of_nonneg_left hy (by positivity :
    0 ≤ (finrank ℝ E:ℝ)*(4*ε))).trans x.error)
  have t : g • (u+y.val) - (u+y.val) = (g • u-u) + (U y-y.val) := by
    rw [x.part,x.part u,map_add]
    abel
  rw [dist_eq_norm,t]
  exact (norm_add_le _ _).trans ((add_le_add h a).trans (by linarith))

theorem count_turns (h : Walk A E) (p : Spans A E η B) (v : Bounds η B r)
    (fit : R ≤ r+(n:ℝ)*(η/2)) (w : Window A E π S T n m R r)
    (low : 2^a*(22*r) ≤ R/2) (high : R ≤ 2^a*(48*r))
    {D : Finset Γ} (i : D ⊆ S) {J b k : ℕ}
    (ts : ∀ g ∈ D, ∃ (U : Rot E) (q : ℕ) (ε : ℝ), q ≤ J ∧ Turn g U q R r ε)
    (rank : 4*J*f ≤ finrank ℝ E)
    (cost : T.card ≤ 2^b*S.card) (slack : k + (8*finrank ℝ E+b) ≤ a*f) :
    2^k * D.card ≤ S.card := by
  refine rare h p v fit w low high i (f := f) ?_ cost slack
  intro g hg
  obtain ⟨U,q,ε,qj,t⟩ := ts g hg
  exact patch t ((Nat.mul_le_mul_right f (Nat.mul_le_mul_left 4 qj)).trans rank)

end Growth.AffineReturn
end
@[expose] public noncomputable section
namespace Growth.AffineReturn
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 210000

open AffinePatch FixedSlice Module
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}
variable {g : Γ} {U : Rot E} {q f : ℕ} {ε : ℝ}

omit [FiniteDimensional ℝ E] in
theorem test_matrix {δ : ℝ} (p : LinearPart g U) (rp : 0 < R)
    (e : 0 ≤ ε) (fee : 2*δ ≤ R*ε)
    (ag : ∀ x : E, ‖x‖ ≤ R → dist (g^q • x) x ≤ δ) :
    ‖op (U^q) - 1‖ ≤ ε := by
  have a : ‖g^q • (0:E)‖ ≤ δ := by
    simpa using ag 0 (by simpa using rp.le)
  let Z := op (U^q) - 1
  apply ContinuousLinearMap.opNorm_le_bound _ e
  intro x
  by_cases z : x = 0
  · simp [z]
  have xp := norm_pos_iff.mpr z
  let t := R/‖x‖
  have tp : 0 < t := by dsimp [t]; positivity
  have f : t*‖x‖ = R := div_mul_cancel₀ R xp.ne'
  have b := ag (t • x) (by rw [norm_smul,Real.norm_of_nonneg tp.le,f])
  rw [dist_eq_norm, linear p] at b
  have d : Z (t • x) = ((U^q) (t • x) + g^q • (0:E)-t • x) - g^q • (0:E) := by
    change (U^q) (t • x) - t • x = _
    abel
  have u : ‖Z (t • x)‖ ≤ δ+δ := by rw [d];exact (norm_sub_le _ _).trans (add_le_add b a)
  rw [map_smul,norm_smul,Real.norm_of_nonneg tp.le] at u
  change ‖Z x‖ ≤ ε*‖x‖
  apply le_of_mul_le_mul_left _ tp
  rw [mul_left_comm,f,mul_comm ε]
  linarith

omit [FiniteDimensional ℝ E] in
theorem actual {δ : ℝ} (p : LinearPart g U) (qp : 0 < q) (rp : 0 < R) (e : 0 ≤ ε)
    (tr : dR E ≤ 2*∑ i ∈ range q, realTr (op (U^i)))
    (size : ∀ i < q, ‖g^i • (0:E)‖ ≤ R/2)
    (fee : 2*δ ≤ R*ε) (one : δ ≤ (q:ℝ)*(r/2))
    (error : (finrank ℝ E:ℝ)*(4*ε)*(R/2) ≤ r/2)
    (rel : ∀ x : E, ‖x‖ ≤ R → dist (g^q • x) x ≤ δ) :
    Turn g U q R r ε := by
  refine ⟨qp,p,tr,test_matrix p rp e fee rel,size,?_,error⟩
  refine le_trans ?_ one
  simpa using rel 0 (by simpa using rp.le)

end Growth.AffineReturn
end

/- Growth project. Counting fixed points by their endpoints.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.StopCount
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 320000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}

/-- The price of rounding a centre in the ambient space. -/
theorem density (rp : 0 < r)
    (sep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → r/2 < dist x y) (y : E) :
    (Z.filter (fun z => dist z y ≤ 6*r)).card ≤ 2^(5*finrank ℝ E) := by
  refine ball_count _ (fun z => z-y) (by positivity : 0 < r/4) (R := 6*r)
    (by norm_num;linarith) ?_ ?_
  · intro z hz
    rw [← dist_eq_norm]
    exact (mem_filter.mp hz).2
  · intro x hx u hu ne
    have e := sep x (mem_filter.mp hx).1 u (mem_filter.mp hu).1 ne
    rw [sub_sub_sub_cancel_right,← dist_eq_norm]
    linarith

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem count_rows (Z : Finset E) (W : Finset I) (decode : I → E) :
    ∑ z ∈ Z, (W.filter (fun i => dist z (decode i) ≤ 6*r)).card =
      ∑ i ∈ W, (Z.filter (fun z => dist z (decode i) ≤ 6*r)).card := by
  simp only [card_filter]
  exact sum_comm
end Growth.StopCount
end
@[expose] public noncomputable section
namespace Growth.StopCount
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 320000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}

/-- A choice of distinct codes for each fixed starting point suffices.
    The decoder is the same for all rows. -/
def Codes (S : Finset Γ) (W : Finset I) (decode : I → E) (R r : ℝ) :=
  ∀ z : E, ‖z‖ ≤ R → ∃ c : Γ → I, Set.InjOn c ((near S z r : Finset Γ) : Set Γ) ∧
    ∀ g ∈ near S z r, c g ∈ W ∧ dist z (decode (c g)) ≤ 6*r

theorem weighted (rp : 0 < r) (codes : Codes S W decode R r)
    (small : ∀ z ∈ Z, ‖z‖ ≤ R)
    (sep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → r/2 < dist x y) :
    ∑ g ∈ S, (visits Z g r).card ≤ 2^(5*finrank ℝ E) * W.card := by
  rw [exchange]
  calc
    _ ≤ ∑ z ∈ Z, (W.filter (fun i => dist z (decode i) ≤ 6*r)).card := by
      refine sum_le_sum ?_
      intro z hz
      obtain ⟨c,inj,p⟩ := codes z (small z hz)
      exact card_le_card_of_injOn c (fun g hg => mem_filter.mpr (p g hg)) inj
    _ = _ := count_rows Z W decode
    _ ≤ ∑ _i ∈ W, 2^(5*finrank ℝ E) :=
      sum_le_sum (fun i _ => density rp sep (decode i))
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
end Growth.StopCount
end
@[expose] public noncomputable section
namespace Growth.StopCount
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 320000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}

theorem bound (h : Walk A E) (rp : 0 < r) (low : 2^a*(22*r) ≤ R/2)
    (codes : Codes S W decode R r)
    {D : Finset Γ} (i : D ⊆ S) {f : ℕ}
    (patches : ∀ g ∈ D, Patch g E R r f) :
    D.card * 2^(a*f) ≤ 2^(5*finrank ℝ E) * W.card := by
  obtain ⟨Z,small,sep,c⟩ := grid E R (show 0 < r/2 by positivity)
  have cov : ∀ x : E, ‖x‖ ≤ R → ∃ y ∈ Z, dist x y ≤ r := by
    intro x hx
    obtain ⟨y,hy,z⟩ := c x hx
    exact ⟨y,hy,by linarith⟩
  have d := sum_le_sum (s := D) fun g hg => record h rp low cov (patches g hg)
  rw [sum_const,smul_eq_mul] at d
  exact d.trans ((sum_le_sum_of_subset i).trans (weighted rp codes small sep))
end Growth.StopCount
end

/- Growth project. Steering modulo an exceptional subspace.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.PartialSteer
open StopCount
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 320000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}
variable {M : Submodule ℝ E} {u : ℝ}

/-- Stopping in a tube is enough. No invariance of M is assumed. -/
def Tube (M : Submodule ℝ E) (R r : ℝ) (x : E) :=
  ∃ y : M, ‖y‖ ≤ R ∧ dist x y.val ≤ r

/-- A decrease in squared norm whenever the point is outside the tube. -/
def Descent (A : ℕ → Set Γ) (M : Submodule ℝ E) (R r u : ℝ) :=
  ∀ x : E, ‖x‖ ≤ R → ¬ Tube M R r x →
     ∃ h ∈ A 1, ‖h • x‖^2 + u ≤ ‖x‖^2

omit [FiniteDimensional ℝ E] in
theorem from_support (h : Walk A E)
    (p : ∀ x : E, ‖x‖ ≤ R → ¬ Tube M R r x →
      ∃ g ∈ A 1, ‖g • (0:E)‖ ≤ B ∧ (B^2+u)/2 ≤ ⟪x,g • (0:E)⟫) :
    Descent A M R r u := by
  intro x hx far
  obtain ⟨g,hg,d,e⟩ := p x hx far
  refine ⟨g⁻¹,h.inverse hg,?_⟩
  have t := h.iso g (g⁻¹ • x) 0
  rw [smul_inv_smul,dist_zero_right] at t
  rw [← t,dist_eq_norm,norm_sub_sq_real]
  linarith [pow_le_pow_left₀ (norm_nonneg _) d 2]

omit [FiniteDimensional ℝ E] in
theorem go (h : Walk A E) (p : Descent A M R r u) (up : 0 < u)
    (n : ℕ) {x : E} (hx : ‖x‖ ≤ R) (t : ‖x‖^2 < n*u) :
    ∃ k ∈ A n, Tube M R r (k • x) := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at t
    exact (not_lt.mpr (sq_nonneg _) t).elim
  | succ n ih =>
    by_cases c : Tube M R r x
    · exact ⟨1,h.one _,by simpa using c⟩
    obtain ⟨g,hg,b⟩ := p x hx c
    have gx : ‖g • x‖ ≤ R := by
      refine le_trans ?_ hx
      nlinarith [norm_nonneg x]
    rw [Nat.cast_succ] at t
    obtain ⟨k,hk,v⟩ := ih gx (by linarith)
    exact ⟨k*g,h.product hk hg,by rw [mul_smul]; exact v⟩
end Growth.PartialSteer
end
@[expose] public noncomputable section
namespace Growth.PartialSteer
open StopCount
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 320000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}
variable {M : Submodule ℝ E} {u : ℝ}

/-- A set of allowed multipliers, with a representative approximating
    the inverse of each product at the stopping centres. -/
structure DecodeOn (A : ℕ → Set Γ) (M : Submodule ℝ E)
    (π : Γ →* G) (S : Finset Γ) (T : Finset G) (n : ℕ) (R r : ℝ)
    (e : G → E → E) : Prop where
  unique : Set.InjOn π (S : Set Γ)
  stop : ∀ k ∈ A n, ∀ z : E, ‖z‖ ≤ R → Tube M R r (k • z) →
    ∀ g ∈ S, π (k*g) ∈ T ∧
      ∀ x : E, ‖x‖ ≤ R → ∀ y : M, ‖y‖ ≤ R → dist ((k*g) • x) y.val ≤ 5*r →
        dist x (e (π (k*g)) y.val) ≤ 6*r

omit [FiniteDimensional ℝ E] in
theorem reach_codes (h : Walk A E) (p : Descent A M R r u) (up : 0 < u)
    (fit : R^2 < n*u) {e : G → E → E} (w : DecodeOn A M π S T n R r e)
    {U : Finset M} (sm : ∀ y ∈ U, ‖y‖ ≤ R)
    (cov : ∀ x : M, ‖x‖ ≤ R → ∃ y ∈ U, dist x y ≤ r) :
    Codes S (U ×ˢ T) (fun j => e j.2 j.1.val) R r := by
  intro z hz
  obtain ⟨k,hk,c⟩ := go h p up n hz ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_lt fit)
  have l := w.stop k hk z hz c
  obtain ⟨x,hx,b⟩ := c
  obtain ⟨y,hy,d⟩ := cov x hx
  have a : dist (k • z) y.val ≤ 2*r := by
    change dist x.val y.val ≤ r at d
    linarith [dist_triangle (k • z) x.val y.val]
  refine ⟨fun g => (y,π (k*g)),?_,?_⟩
  · intro g hg t ht eq
    have same : π (k*g) = π (k*t) := congrArg Prod.snd eq
    rw [map_mul,map_mul] at same
    exact w.unique (mem_filter.mp hg).1 (mem_filter.mp ht).1 (mul_left_cancel same)
  · intro g hg
    obtain ⟨gs,v⟩ := mem_filter.mp hg
    obtain ⟨kt,q⟩ := l g gs
    exact ⟨mem_product.mpr ⟨hy,kt⟩,q z hz y (sm y hy) (translate h v a)⟩
end Growth.PartialSteer
end
@[expose] public noncomputable section
namespace Growth.PartialSteer
open StopCount
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 320000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}
variable {M : Submodule ℝ E} {u : ℝ}

theorem count (h : Walk A E) (p : Descent A M R r u) (up : 0 < u)
    (fit : R^2 < n*u) {e : G → E → E} (w : DecodeOn A M π S T n R r e)
    (rp : 0 < r) (low : 2^a*(22*r) ≤ R/2) (high : R ≤ 2^a*(48*r))
    {D : Finset Γ} (i : D ⊆ S) {f : ℕ} (patches : ∀ g ∈ D, Patch g E R r f) :
    D.card * 2^(a*f) ≤ 2^(5*finrank ℝ E + (a+8)*finrank ℝ M) * T.card := by
  obtain ⟨U,sm,y,cov⟩ := upper M rp high
  have t := StopCount.bound h rp low (reach_codes h p up fit w sm cov) i patches
  rw [card_product] at t
  rw [pow_add,mul_assoc]
  exact t.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ y))
end Growth.PartialSteer
end

/- Growth project. From a directional second moment to the stopping rule.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TubeLaw
open PartialSteer
open StopCount
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 320000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}
variable {M : Submodule ℝ E} {u : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [FiniteDimensional ℝ E] in
theorem via_law (h : Walk A E)
    (s : Finset I) (p : I → ℝ) (a : I → Γ)
    (rp : 0 < r) (up : 0 < u) (bp : 0 < B)
    (w : ∀ i ∈ s, 0 ≤ p i) (total : ∑ i ∈ s, p i = 1)
    (word : ∀ i ∈ s, a i ∈ A 1) (b : ∀ i ∈ s, ‖a i • (0:E)‖ ≤ B)
    (mean : ∀ x : E, ‖x‖ ≤ R → -(B^2+u)/2 ≤ ∑ i ∈ s, p i*⟪x,a i • (0:E)⟫)
    (second : ∀ x : E, ‖x‖ ≤ R → ¬ Tube M R r x →
      2*R*B*(B^2+u) ≤ ∑ i ∈ s, p i*⟪x,a i • (0:E)⟫^2) :
    Descent A M R r u := by
  by_cases hp : 0 < R
  · apply from_support h (B := B)
    intro x hx far
    have lim (i) (hi : i ∈ s) : |⟪x,a i • (0:E)⟫| ≤ R*B :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hx (b i hi) (norm_nonneg _) hp.le)
    obtain ⟨i,hi,y⟩ := support s p (fun i => ⟪x,a i • (0:E)⟫) (R*B) ((B^2+u)/2)
      (by positivity) (by positivity) w total lim (by rw [← neg_div]; exact mean x hx)
      (by convert second x hx far using 1; ring)
    exact ⟨a i,word i hi,b i hi,y⟩
  · intro x hx far
    have lx := norm_nonneg x
    refine (far ⟨0,?_,?_⟩).elim
    · simpa using (lx.trans hx)
    · simp
      linarith
end Growth.TubeLaw
end
@[expose] public noncomputable section
namespace Growth.TubeLaw
open PartialSteer
open StopCount
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 320000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}
variable {M : Submodule ℝ E} {u : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ V] in
theorem by_projection {P : E → V}
    (proj : ∀ x : E, ‖x‖ ≤ R → ∃ y : M, ‖y‖ ≤ R ∧ dist x y.val ≤ ‖P x‖)
    {L : ℝ} (lp : 0 ≤ L) (rp : 0 < r) (fee : 2*R*B*(B^2+u) ≤ L*r^2)
    (s : Finset I) (p : I → ℝ) (a : I → Γ)
    (second : ∀ x : E, L*‖P x‖^2 ≤ ∑ i ∈ s, p i*⟪x,a i • (0:E)⟫^2)
    (x : E) (hx : ‖x‖ ≤ R) (far : ¬ Tube M R r x) :
    2*R*B*(B^2+u) ≤ ∑ i ∈ s, p i*⟪x,a i • (0:E)⟫^2 := by
  obtain ⟨y,hy,d⟩ := proj x hx
  have a : r ≤ ‖P x‖ := by
    by_contra! bad
    exact far ⟨y,hy,d.trans bad.le⟩
  exact fee.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le a 2) lp).trans (second x))
end Growth.TubeLaw
end
@[expose] public noncomputable section
namespace Growth.TubeLaw
open PartialSteer
open StopCount
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 320000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}
variable {M : Submodule ℝ E} {u : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Only products used at the stopping time must lie in T. In
particular one can intersect the large word ball with a displacement bound. -/
structure Local (A : ℕ → Set Γ) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MulAction Γ E] (π : Γ →* G) (S : Finset Γ)
    (T : Finset G) (n m : ℕ) (R r : ℝ) : Prop where
  short : ∀ g ∈ S, g ∈ A m ∧ ‖g • (0:E)‖ ≤ R
  unique : Set.InjOn π (S : Set Γ)
  long : ∀ g ∈ A (n+m), ‖g • (0:E)‖ ≤ 3*R+r → π g ∈ T
  agree : ∀ g ∈ A (n+m), ∀ h ∈ A (n+m), π g = π h →
    ∀ x : E, ‖x‖ ≤ R → dist (g • x) (h • x) ≤ r

omit [FiniteDimensional ℝ E] in
theorem decoder (h : Walk A E) (w : Local A E π S T n m R r) (M : Submodule ℝ E) :
    ∃ e, DecodeOn A M π S T n R r e := by
  have choose (t : G) : ∃ g : Γ, (∃ v ∈ A (n+m), π v = t) → g ∈ A (n+m) ∧ π g = t := by
    by_cases c : ∃ v ∈ A (n+m), π v = t
    · obtain ⟨v,hv,a⟩ := c
      exact ⟨v,fun _ => ⟨hv,a⟩⟩
    · exact ⟨1,fun p => (c p).elim⟩
  choose rep e using choose
  refine ⟨fun t y => (rep t)⁻¹ • y,w.unique,?_⟩
  intro k hk z hz c g hg
  obtain ⟨gs,sz⟩ := w.short g hg
  have x := h.product hk gs
  refine ⟨w.long _ x ?_,?_⟩
  · obtain ⟨y,hy,d⟩ := c
    have j := dist_triangle ((k*g) • (0:E)) (k • z) y.val
    rw [mul_smul,h.iso] at j
    have i := dist_triangle ((k*g) • (0:E)) y.val 0
    rw [mul_smul,dist_zero_right,dist_zero_right] at i
    have q := dist_triangle (g • (0:E)) 0 z
    rw [dist_zero_right,dist_zero_left] at q
    change ‖y.val‖ ≤ R at hy
    rw [mul_smul]
    linarith
  · intro v hv y _ t
    obtain ⟨r1,r2⟩ := e (π (k*g)) ⟨_,x,rfl⟩
    have j := w.agree _ r1 _ x r2 v hv
    rw [← h.iso (rep (π (k*g))),smul_inv_smul]
    exact (dist_triangle _ _ _).trans ((add_le_add j t).trans (by linarith))
end Growth.TubeLaw
end

/- Growth project. Counting signed affine pairs and using a unitary basis.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SteeredCount
open StopCount PartialSteer TubeLaw
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 620000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}
variable {M : Submodule ℝ E} {u : ℝ}
open AffineReturn FixedSlice BGT.Gap.Power.Rotations.Sketch
variable {ι : Type*} [Fintype ι] {f J : ℕ}

def Steer (A : ℕ → Set Γ) (M : Submodule ℝ E) (n : ℕ) (R r : ℝ) :=
  ∀ z : E, ‖z‖ ≤ R → ∃ k ∈ A n, Tube M R r (k • z)

theorem interval (rp : 0 < r) (low : 44*r ≤ R) :
    ∃ a : ℕ, 2^a*(22*r) ≤ R/2 ∧ R ≤ 2^(a+1)*(48*r) := by
  have s : 0 < 44*r := by positivity
  have y : 1 ≤ R/(44*r) := (le_div_iff₀ s).mpr (by simpa)
  obtain ⟨k,hk,t⟩ := exists_nat_pow_near y (by norm_num : (1:ℝ) < 2)
  refine ⟨k,?_,?_⟩
  · linarith [(le_div_iff₀ s).mp hk]
  · exact ((div_lt_iff₀ s).mp t).le.trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem codes (h : Walk A E) (p : Steer A M n R r) {e : G → E → E} (w : DecodeOn A M π S T n R r e)
    {U : Finset M} (sm : ∀ y ∈ U, ‖y‖ ≤ R)
    (cov : ∀ x : M, ‖x‖ ≤ R → ∃ y ∈ U, dist x y ≤ r) :
    Codes S (U ×ˢ T) (fun j => e j.2 j.1.val) R r := by
  intro z hz
  obtain ⟨k,hk,c⟩ := p z hz
  have l := w.stop k hk z hz c
  obtain ⟨x,hx,b⟩ := c
  obtain ⟨y,hy,d⟩ := cov x hx
  have a : dist (k • z) y.val ≤ 2*r := by
    change dist x.val y.val ≤ r at d
    linarith [dist_triangle (k • z) x.val y.val]
  refine ⟨fun g => (y,π (k*g)),?_,?_⟩
  · intro g hg t ht eq
    have same : π (k*g) = π (k*t) := congrArg Prod.snd eq
    rw [map_mul,map_mul] at same
    exact w.unique (mem_filter.mp hg).1 (mem_filter.mp ht).1 (mul_left_cancel same)
  · intro g hg
    obtain ⟨gs,v⟩ := mem_filter.mp hg
    obtain ⟨kt,q⟩ := l g gs
    exact ⟨mem_product.mpr ⟨hy,kt⟩,q z hz y (sm y hy) (translate h v a)⟩

end Growth.SteeredCount
end
@[expose] public noncomputable section
namespace Growth.SteeredCount
open StopCount PartialSteer TubeLaw
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 620000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}
variable {M : Submodule ℝ E} {u : ℝ}
open AffineReturn FixedSlice BGT.Gap.Power.Rotations.Sketch
variable {ι : Type*} [Fintype ι] {f J : ℕ}

theorem count (h : Walk A E) (p : Steer A M n R r)
    (w : TubeLaw.Local A E π S T n m R r)
    (rp : 0 < r) (low : 2^a*(22*r) ≤ R/2) (high : R ≤ 2^(a+1)*(48*r))
    {D : Finset Γ} (i : D ⊆ S) {f : ℕ} (patches : ∀ g ∈ D, Patch g E R r f) :
    D.card * 2^(a*f) ≤ 2^(5*finrank ℝ E + (a+1+8)*finrank ℝ M) * T.card := by
  obtain ⟨U,sm,y,cov⟩ := upper M rp high
  obtain ⟨e,key⟩ := TubeLaw.decoder h w M
  have t := StopCount.bound h rp low (codes h p key sm cov) i patches
  rw [card_product] at t
  rw [pow_add,mul_assoc]
  exact t.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ y))

theorem row (h : Walk A E) (p : Steer A M n R r) (v : ι ↪ Γ)
    (w : TubeLaw.Local A E π (univ.map v) T n m R r)
    (rp : 0 < r) (low : 2^a*(22*r) ≤ R/2) (high : R ≤ 2^(a+1)*(48*r))
    (D : Finset ι) (patches : ∀ i ∈ D, Patch (v i) E R r f) :
    D.card * 2^(a*f) ≤ 2^(5*finrank ℝ E + (a+1+8)*finrank ℝ M) * T.card := by
  have i : D.map v ⊆ univ.map v := map_subset_map.mpr (subset_univ D)
  have b (g) (hg : g ∈ D.map v) : Patch g E R r f := by
    obtain ⟨j,mem,rfl⟩ := mem_map.mp hg
    exact patches j mem
  simpa only [Finset.card_map] using count h p w rp low high i b
end Growth.SteeredCount
end
@[expose] public noncomputable section
namespace Growth.SteeredCount
open StopCount PartialSteer TubeLaw
open Steering OrbitCount SteeringVolume
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 620000

open AffinePatch Module
open BGT.Gap.Power.Rotations
open scoped ENNReal
variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ} {η B r R : ℝ} {n : ℕ}
variable {G : Type*} [Group G] {π : Γ →* G} {S : Finset Γ} {T : Finset G}
    {Z Y : Finset E} {m : ℕ}
variable {a : ℕ}

variable {I : Type*} {W : Finset I} {decode : I → E}
variable {M : Submodule ℝ E} {u : ℝ}
open AffineReturn FixedSlice BGT.Gap.Power.Rotations.Sketch
variable {ι : Type*} [Fintype ι] {f J : ℕ}

variable {q : ℕ} {g : Γ} {U : Rot E} {δ ε : ℝ}

omit [FiniteDimensional ℝ E] in
theorem displacement (w : Walk A E) (g : Γ) (k : ℕ) :
    ‖g^k • (0:E)‖ ≤ k*‖g • (0:E)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_smul,Nat.cast_succ,add_mul,one_mul]
    have a := dist_triangle (g^k • g • (0:E)) (g^k • (0:E)) (0:E)
    rw [w.iso,dist_zero_right,dist_zero_right,dist_zero_right] at a
    linarith

theorem from_trace (w : Walk A E) (hq : 0 < q) (jq : q ≤ J) (rp : 0 < R)
    (part : LinearPart g U) (jump : (J:ℝ)*‖g • (0:E)‖ ≤ R/2)
    (tr : dR E ≤ 2*∑ i ∈ range q, realTr (op (U^i)))
    (e : 0 ≤ ε) (fee : 2*δ ≤ R*ε) (one : δ ≤ r/2)
    (error : (finrank ℝ E:ℝ)*(4*ε)*(R/2) ≤ r/2)
    (rel : ∀ x : E, ‖x‖ ≤ R → dist (g^q • x) x ≤ δ)
    (d : 4*J*f ≤ finrank ℝ E) : Patch g E R r f := by
  have size (i : ℕ) (hi : i < q) : ‖g^i • (0:E)‖ ≤ R/2 := by
    have j : (i:ℝ) ≤ J := by exact_mod_cast hi.le.trans jq
    exact (displacement w g i).trans
      ((mul_le_mul_of_nonneg_right j (norm_nonneg _)).trans jump)
  have dp := (dist_nonneg (x := g^q • (0:E)) (y := (0:E))).trans
    (rel 0 (by simpa using rp.le))
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have last := one.trans (le_mul_of_one_le_left (dp.trans one) qp)
  exact patch (actual part hq rp e tr size fee last error rel)
    ((Nat.mul_le_mul_right f (Nat.mul_le_mul_left 4 jq)).trans d)
end Growth.SteeredCount
end
@[expose] public noncomputable section
namespace Growth.SignedPairs
open Finset Interpolation DoubleTrace LabelCaps LogCosts TerminalIncidence Real
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 700000
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b c t C H : ℝ} {p : ℕ} {x : ι → E} {K : Matrix ι ι ℝ}

theorem sum (x : ι → E) (even : Even p) (ps : K.PosSemidef) :
    mixed x x p ≤ 𝔼 i, 𝔼 j, (1 + K i j) * |⟪x i,x j⟫|^p := by
  simp only [mixed,Fintype.expect_eq_sum_div_card,← Finset.sum_div,even.pow_abs]
  have n : (0:ℝ) ≤ Fintype.card ι := by positivity
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Signed.signed_sum K (gram x p) ps
      (Interpolation.positive x p)) n) n

def exceptional (K : Matrix ι ι ℝ) (A : ι → ι → Prop) (i : ι) : Finset ι :=
  univ.filter fun j => ¬ A i j ∧ 0 < 1 + K i j

omit [Fintype ι] in
theorem one (x : ι → E) (ux : ∀ i, ‖x i‖ ≤ 1) (A : ι → ι → Prop)
    (p : ℕ) (C0 : 0 ≤ C) (top : ∀ i j, 1 + K i j ≤ C)
    (a0 : 0 ≤ a) (cap : ∀ i j, A i j → |⟪x i,x j⟫| ≤ a) (i j : ι) :
    (1 + K i j) * |⟪x i,x j⟫|^p ≤ C * (a^p +
      (if ¬ A i j ∧ 0 < 1 + K i j then 1 else 0)) := by
  have u : |⟪x i,x j⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (ux i) (ux j) (norm_nonneg _) zero_le_one).trans (by norm_num))
  by_cases h : ¬ A i j ∧ 0 < 1 + K i j
  · simp only [h]
    exact mul_le_mul (top i j) ((pow_le_one₀ (abs_nonneg _) u).trans
      (le_add_of_nonneg_left (by positivity))) (by positivity) C0
  simp only [h,ite_false,add_zero]
  by_cases good : A i j
  · exact mul_le_mul (top i j) (pow_le_pow_left₀ (abs_nonneg _) (cap i j good) _)
      (by positivity) C0
  have neg : 1 + K i j ≤ 0 := le_of_not_gt fun z => h ⟨good,z⟩
  exact (mul_nonpos_of_nonpos_of_nonneg neg (by positivity)).trans (by positivity)
end Growth.SignedPairs
end
@[expose] public noncomputable section
namespace Growth.SignedPairs
open Finset Interpolation DoubleTrace LabelCaps LogCosts TerminalIncidence Real
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 700000
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b c t C H : ℝ} {p : ℕ} {x : ι → E} {K : Matrix ι ι ℝ}

variable [Nonempty ι]

theorem row (x : ι → E) (ux : ∀ i, ‖x i‖ ≤ 1) (A : ι → ι → Prop)
    (p : ℕ) (C0 : 0 ≤ C) (top : ∀ i j, 1 + K i j ≤ C)
    (a0 : 0 ≤ a) (cap : ∀ i j, A i j → |⟪x i,x j⟫| ≤ a)
    (i : ι) (bd : fraction (exceptional K A i) ≤ b) :
    (𝔼 j, (1 + K i j) * |⟪x i,x j⟫|^p) ≤ C * (a^p + b) := by
  have u := expect_le_expect (s := univ)
    (fun j _ => one x ux A p C0 top a0 cap i j)
  refine u.trans ?_
  rw [← mul_expect,expect_add_distrib,expect_const univ_nonempty,rate]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl bd) C0

theorem bound (x : ι → E) (ux : ∀ i, ‖x i‖ ≤ 1) (A : ι → ι → Prop)
    (even : Even p) (ps : K.PosSemidef)
    (C0 : 0 ≤ C) (top : ∀ i j, 1 + K i j ≤ C)
    (a0 : 0 ≤ a) (cap : ∀ i j, A i j → |⟪x i,x j⟫| ≤ a)
    (bd : ∀ i, fraction (exceptional K A i) ≤ b) :
    mixed x x p ≤ C * (a^p + b) := by
  apply (sum x even ps).trans
  have e := expect_le_expect (s := univ)
    (fun i _ => row x ux A p C0 top a0 cap i (bd i))
  rwa [expect_const univ_nonempty] at e

theorem count (x : ι → E) (ux : ∀ i, ‖x i‖ ≤ 1) (A : ι → ι → Prop)
    (ps : K.PosSemidef)
    (top : ∀ i j, 1 + K i j ≤ exp (scale t 3460000))
    (bd : ∀ i, fraction (exceptional K A i) ≤ exp (-scale t 3510000)) :
    PairCount x A t := by
  intro a ha _ cap
  exact bound x ux A (even_two_mul _) ps (exp_pos _).le top ha.le cap bd
end Growth.SignedPairs
end
@[expose] public noncomputable section
namespace Growth.AffinePairs
open Finset Module
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open AffineReturn SteeredCount AffinePatch Steering
open PhasePair (rel)
open LabelCaps SignedPairs TerminalIncidence
open Real (exp)
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 850000

variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ}
  {M : Submodule ℝ E} {G : Type*} [Group G] {π : Γ →* G} {T : Finset G}
  {ι d F V : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ t r R δ ε : ℝ} {q J L a f n m : ℕ}

def beyond (π : Γ →* G) (σ : ι → ι ↪ Γ) (J : ℕ) (i j : ι) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ J → (π (σ i j))^q ≠ 1

def signal (v : ι → d → F) (L J : ℕ) (ρ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ResidueKernel.kernel J L ρ (rel v i j)

def Matches (U : Rot E) (C : Matrix d d ℂ) (q : ℕ) (ρ : ℝ) : Prop :=
  (∑ i ∈ range q, realTr (op (U^i))) = ReturnSign.time q C ∧
  ∃ (f : d → ℂ) (P Q : Matrix d d ℂ), (∀ i, ‖f i‖ = 1) ∧ Q*P = 1 ∧
    C = P*Matrix.diagonal f*Q ∧ ∀ i, ‖1-(f i)^q‖ ≤ 1-ρ

omit [FiniteDimensional ℝ E] in
theorem trace [Nonempty d] (g : ReturnSign.Ready J L (Fintype.card d) ρ)
    (dime : finrank ℝ E = Fintype.card d) {U : Rot E} {C : Matrix d d ℂ}
    (mat : Matches U C q ρ) (hq : 0 < q) (jq : q ≤ J)
    (positive : 0 < 1 + ResidueKernel.kernel J L ρ C) :
    dR E ≤ 2 * ∑ i ∈ range q, realTr (op (U^i)) := by
  obtain ⟨e,f,P,Q,unit,inv,eq,h⟩ := mat
  rw [dR,dime,e,eq]
  rw [eq] at positive
  exact ReturnSign.detects g f unit P Q inv hq jq h positive

def Returns (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MulAction Γ E]
    (π : Γ →* G) (σ : ι → ι ↪ Γ) (v : ι → d → F)
    (J : ℕ) (ρ R δ : ℝ) : Prop :=
  ∀ i j q, 0 < q → q ≤ J → (π (σ i j))^q = 1 →
    ∃ U : Rot E, LinearPart (σ i j) U ∧ Matches U (rel v i j) q ρ ∧
      (J:ℝ)*‖(σ i j) • (0:E)‖ ≤ R/2 ∧
      ∀ z : E, ‖z‖ ≤ R → dist ((σ i j)^q • z) z ≤ δ

theorem patches [Nonempty d] (σ : ι → ι ↪ Γ) (v : ι → d → F)
    (w : Walk A E) (g : ReturnSign.Ready J L (Fintype.card d) ρ)
    (dime : finrank ℝ E = Fintype.card d)
    (relate : Returns E π σ v J ρ R δ) (rp : 0 < R)
    (e : 0 ≤ ε) (fee : 2*δ ≤ R*ε) (one : δ ≤ r/2)
    (error : (finrank ℝ E:ℝ)*(4*ε)*(R/2) ≤ r/2) (rank : 4*J*f ≤ finrank ℝ E)
    (i j : ι) (mem : j ∈ exceptional (signal v L J ρ) (beyond π σ J) i) :
    Patch (σ i j) E R r f := by
  obtain ⟨ne,p⟩ := (mem_filter.mp mem).2
  unfold beyond at ne
  push Not at ne
  obtain ⟨q,hq,jq,ret⟩ := ne
  obtain ⟨U,part,fit,jump,hold⟩ := relate i j q hq jq ret
  exact from_trace w hq jq rp part jump (trace g dime fit hq jq p) e fee one error hold rank
end Growth.AffinePairs
end
@[expose] public noncomputable section
namespace Growth.AffinePairs
open Finset Module
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open AffineReturn SteeredCount AffinePatch Steering
open PhasePair (rel)
open LabelCaps SignedPairs TerminalIncidence
open Real (exp)
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 850000

variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ}
  {M : Submodule ℝ E} {G : Type*} [Group G] {π : Γ →* G} {T : Finset G}
  {ι d F V : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ t r R δ ε : ℝ} {q J L a f n m : ℕ}

variable [Nonempty ι] [Nonempty d]

def Sparse (t : ℝ) (D W a f B S : ℕ) : Prop :=
  (2:ℝ)^(5*D+(a+1+8)*W)*B ≤ exp (-scale t 3510000)*S*2^(a*f)

theorem few (D : Finset ι) {b l s : ℕ}
    (cost : D.card*2^l ≤ 2^b*s)
    (fit : (2:ℝ)^b*s ≤ exp (-scale t 3510000)*Fintype.card ι*2^l) :
    fraction D ≤ exp (-scale t 3510000) := by
  have e : (D.card:ℝ)*2^l ≤ (2:ℝ)^b*s := by exact_mod_cast cost
  exact (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card ι)).mpr
    (le_of_mul_le_mul_right (e.trans fit) (by positivity))

theorem count (σ : ι → ι ↪ Γ) (v : ι → d → F) (on : ∀ i, Orthonormal ℂ (v i))
    (w : Walk A E) (g : ReturnSign.Ready J L (Fintype.card d) ρ)
    (dime : finrank ℝ E = Fintype.card d)
    (relate : Returns E π σ v J ρ R δ) (rp : 0 < r)
    (low : 2^a*(22*r) ≤ R/2) (high : R ≤ 2^(a+1)*(48*r))
    (steer : Steer A M n R r)
    (window : ∀ i, TubeLaw.Local A E π (univ.map (σ i)) T n m R r)
    (e : 0 ≤ ε) (fee : 2*δ ≤ R*ε) (one : δ ≤ r/2)
    (error : (finrank ℝ E:ℝ)*(4*ε)*(R/2) ≤ r/2) (rank : 4*J*f ≤ finrank ℝ E)
    (small : Sparse t (finrank ℝ E) (finrank ℝ M) a f T.card (Fintype.card ι))
    (cost : ResidueKernel.price J L (Fintype.card d) ≤ exp (scale t 3460000))
    (x : ι → V) (ux : ∀ i, ‖x i‖ ≤ 1) :
    PairCount x (beyond π σ J) t := by
  have W : 0 < R := by
    have l : 0 < (2:ℝ)^a*(22*r) := by positivity
    linarith
  have r0 := g.approx.1
  have r1 := g.approx.2.1.le
  apply SignedPairs.count x ux (beyond π σ J) (K := signal v L J ρ)
    (ResidueKernel.positive v r0 J L)
  · exact fun i j => (ResidueKernel.cap v on r0 r1 L J i j).trans cost
  intro i
  have p := patches σ v w g dime relate W e fee one error rank i
  have b := SteeredCount.row w steer (σ i) (window i) rp low high _ p
  exact few _ b small
end Growth.AffinePairs
end
@[expose] public noncomputable section
namespace Growth.UnitaryBasis
open Finset Module Matrix
open scoped InnerProductSpace ComplexConjugate Matrix Classical
set_option maxHeartbeats 750000

variable {E d : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype d] [DecidableEq d] {U : E →ₗ[ℂ] E}

theorem semisimple (iso : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) :
    Module.End.IsSemisimple U := by
  have inj : Function.Injective U := (U.isometryOfInner iso).injective
  rw [Module.End.isSemisimple_iff]
  intro p hp
  refine ⟨pᗮ,?_,p.isCompl_orthogonal⟩
  let L : p →ₗ[ℂ] p := U.restrict hp
  have onto : Function.Surjective L := LinearMap.surjective_of_injective
    (fun x y e => Subtype.ext (inj (congrArg Subtype.val e)))
  change pᗮ ≤ pᗮ.comap U
  intro x hx
  change U x ∈ pᗮ
  rw [Submodule.mem_orthogonal]
  intro y hy
  obtain ⟨z,hz⟩ := onto ⟨y,hy⟩
  have e : U z.val = y := congrArg Subtype.val hz
  rw [← e,iso]
  exact (p.mem_orthogonal x).mp hx _ z.property

omit [Fintype d] [DecidableEq d] in
theorem eigenbasis (v : Basis d ℂ E)
    (iso : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) :
    ∃ (b : Basis d ℂ E) (f : d → ℂ), (∀ i, ‖f i‖ = 1) ∧
      ∀ i, U (b i) = f i • b i := by
  let s : Set E := {x | ∃ z : ℂ, U x = z • x}
  have total : (⊤ : Submodule ℂ E) ≤ Submodule.span ℂ s := by
    rw [← (semisimple iso).iSup_eigenspace_eq_top]
    refine iSup_le fun z => ?_
    intro x hx
    exact Submodule.subset_span ⟨z,Module.End.mem_eigenspace_iff.mp hx⟩
  let c := Basis.ofSpan total
  let e := c.indexEquiv v
  let b := c.reindex e
  have values (i : d) : ∃ z : ℂ, U (b i) = z • b i := by
    change b i ∈ s
    apply Basis.ofSpan_subset total
    exact ⟨e.symm i,by simp [b,c]⟩
  choose f hf using values
  refine ⟨b,f,?_,hf⟩
  intro i
  have n : ‖U (b i)‖ = ‖b i‖ := (U.isometryOfInner iso).norm_map _
  rw [hf,norm_smul] at n
  have hp := (norm_pos_iff.mpr (b.ne_zero i)).ne'
  exact (mul_right_cancel₀ hp (n.trans (one_mul _).symm))
end Growth.UnitaryBasis
end
@[expose] public noncomputable section
namespace Growth.UnitaryBasis
open Finset Module Matrix
open scoped InnerProductSpace ComplexConjugate Matrix Classical
set_option maxHeartbeats 750000

variable {E d : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype d] [DecidableEq d] {U : E →ₗ[ℂ] E}

theorem coordinates (v : Basis d ℂ E)
    (iso : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) :
    ∃ (f : d → ℂ) (P Q : Matrix d d ℂ), (∀ i, ‖f i‖ = 1) ∧ Q*P = 1 ∧
      LinearMap.toMatrix v v U = P*diagonal f*Q := by
  obtain ⟨b,f,unit,eq⟩ := eigenbasis v iso
  have diag : LinearMap.toMatrix b b U = diagonal f := by
    ext i j
    rw [LinearMap.toMatrix_apply,eq,map_smul,Basis.repr_self,Finsupp.smul_apply]
    by_cases e : i = j
    · subst i; simp
    · simp [e]
  refine ⟨f,v.toMatrix b,b.toMatrix v,unit,Basis.toMatrix_mul_toMatrix_flip ..,?_⟩
  rw [← diag,basis_toMatrix_mul_linearMap_toMatrix,linearMap_toMatrix_mul_basis_toMatrix]

theorem isometry (M : Matrix d d ℂ) (unit : Mᴴ*M = 1) (x y : EuclideanSpace ℂ d) :
    inner ℂ (M.toEuclideanLin x) (M.toEuclideanLin y) = inner ℂ x y := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  let b := (EuclideanSpace.basisFun d ℂ).toBasis
  change inner ℂ x (((Mᴴ).toLin b b).comp (M.toLin b b) y) = _
  rw [← Matrix.toLin_mul b b b,unit,Matrix.toLin_one,LinearMap.id_apply]

theorem diagonalize (M : Matrix d d ℂ) (unit : Mᴴ*M = 1) :
    ∃ (f : d → ℂ) (P Q : Matrix d d ℂ), (∀ i, ‖f i‖ = 1) ∧ Q*P = 1 ∧
      M = P*diagonal f*Q := by
  let b := (EuclideanSpace.basisFun d ℂ).toBasis
  have h := coordinates b (isometry M unit)
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal] at h
  simpa only [b,LinearMap.toMatrix_toLin] using h
end Growth.UnitaryBasis
end
@[expose] public noncomputable section
namespace Growth.UnitaryBasis
open Finset Module Matrix
open scoped InnerProductSpace ComplexConjugate Matrix Classical
set_option maxHeartbeats 750000

variable {E d : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype d] [DecidableEq d] {U : E →ₗ[ℂ] E}

theorem column {P Q : Matrix d d ℂ} (inv : Q*P = 1) (i : d) :
    ∃ a : d, 0 < ‖P a i‖ ∧ ∀ j, ‖P j i‖ ≤ ‖P a i‖ := by
  have h : (univ : Finset d).Nonempty := ⟨i,mem_univ _⟩
  obtain ⟨a,_,m⟩ := univ.exists_max_image (fun j => ‖P j i‖) h
  refine ⟨a,?_,fun j => m j (mem_univ j)⟩
  by_contra! small
  have z (j : d) : P j i = 0 :=
    norm_le_zero_iff.mp ((m j (mem_univ j)).trans small)
  have e := congrArg (fun A : Matrix d d ℂ => A i i) inv
  simp [Matrix.mul_apply,z] at e

theorem intertwine {P Q M : Matrix d d ℂ} {f : d → ℂ}
    (inv : Q*P = 1) (eq : M = P*diagonal f*Q) (q : ℕ) :
    M^q*P = P * diagonal (f^q) := by
  have h : M*P = P*diagonal f := by rw [eq,mul_assoc,inv,mul_one]
  rw [← diagonal_pow]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,mul_assoc,h,← mul_assoc,ih,mul_assoc,← pow_succ]

theorem power_error {P Q M : Matrix d d ℂ} {f : d → ℂ}
    (inv : Q*P = 1) (eq : M = P*diagonal f*Q) {q : ℕ} {ε : ℝ}
    (err : ∀ i j, ‖(1-M^q) i j‖ ≤ ε) (i : d) :
    ‖1-(f i)^q‖ ≤ Fintype.card d * ε := by
  obtain ⟨a,pos,high⟩ := column inv i
  have ep := (norm_nonneg _).trans (err a i)
  have e : ((1-M^q)*P) a i = (1-(f i)^q)*P a i := by
    rw [sub_mul,one_mul,intertwine inv eq,Matrix.sub_apply,Matrix.mul_diagonal,Pi.pow_apply]
    ring
  apply le_of_mul_le_mul_right _ pos
  rw [← norm_mul,← e,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : d, ε * ‖P a i‖ := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul (err a j) (high j) (norm_nonneg _) ep
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
end Growth.UnitaryBasis
end
@[expose] public noncomputable section
namespace Growth.FrameMatrix
open Finset Module Matrix
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open AffineReturn AffinePairs PhasePair
open scoped InnerProductSpace Matrix Classical
set_option maxHeartbeats 580000

variable {E Γ ι d : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Group Γ] [MulAction Γ E] {G : Type*} [Group G] {π : Γ →* G} [Fintype d] [DecidableEq d]
  (b : OrthonormalBasis d ℝ E) {J q : ℕ} {ρ R ε δ : ℝ}
def mat (U : Rot E) : Matrix d d ℂ :=
  Matrix.of fun i j => ↑(inner ℝ (b i) (U (b j)))

def frame (U : Rot E) (i : d) : EuclideanSpace ℂ d :=
  WithLp.toLp 2 ((mat b U)ᵀ i)

theorem at_one : mat b 1 = 1 := by
  ext i j
  change (↑(inner ℝ (b i) (b j)) : ℂ) = _
  rw [orthonormal_iff_ite.mp b.orthonormal,Matrix.one_apply]
  split <;> simp

omit [DecidableEq d] in
theorem product (U V : Rot E) : mat b (U*V) = mat b U * mat b V := by
  ext i j
  change (↑(inner ℝ (b i) (U (V (b j)))) : ℂ) = _
  rw [← b.sum_repr' (V (b j)),map_sum,inner_sum,Complex.ofReal_sum,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,real_inner_smul_right,Complex.ofReal_mul,mul_comm]
  rfl

theorem power (U : Rot E) (k : ℕ) : mat b (U^k) = (mat b U)^k := by
  induction k with
  | zero => rw [pow_zero,at_one,pow_zero]
  | succ k ih => rw [pow_succ,product,ih,pow_succ]

omit [DecidableEq d] in
theorem adjoint (U : Rot E) : (mat b U)ᴴ = mat b U⁻¹ := by
  ext i j
  rw [conjTranspose_apply]
  change star (↑(inner ℝ (b j) (U (b i))) : ℂ) = ↑(inner ℝ (b i) (U.symm (b j)))
  rw [← U.inner_map_map (b i) (U.symm (b j)),U.apply_symm_apply,real_inner_comm]
  simp

theorem unitary (U : Rot E) : (mat b U)ᴴ * (mat b U) = 1 := by
  rw [adjoint,← product,inv_mul_cancel,at_one]
end Growth.FrameMatrix
end
@[expose] public noncomputable section
namespace Growth.FrameMatrix
open Finset Module Matrix
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open AffineReturn AffinePairs PhasePair
open scoped InnerProductSpace Matrix Classical
set_option maxHeartbeats 580000

variable {E Γ ι d : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Group Γ] [MulAction Γ E] {G : Type*} [Group G] {π : Γ →* G} [Fintype d] [DecidableEq d]
  (b : OrthonormalBasis d ℝ E) {J q : ℕ} {ρ R ε δ : ℝ}
omit [DecidableEq d] in
theorem relative (U : ι → Rot E) (i j : ι) :
    rel (fun k => frame b (U k)) i j = mat b ((U i)⁻¹ * U j) := by
  rw [product,← adjoint]
  ext a c
  exact inner_matrix_col_col _ _ a c

theorem full (U : Rot E) : Orthonormal ℂ (frame b U) := by
  rw [orthonormal_iff_ite]
  intro i j
  have p := inner_matrix_col_col (mat b U) (mat b U) i j
  rw [unitary,Matrix.one_apply] at p
  exact p

theorem exact_time [FiniteDimensional ℝ E] (U : Rot E) (q : ℕ) :
    (∑ i ∈ range q, realTr (op (U^i))) = ReturnSign.time q (mat b U) := by
  unfold ReturnSign.time
  refine sum_congr rfl fun i _ => ?_
  rw [← power,realTr_basis b,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  change inner ℝ ((U^i) (b j)) (b j) = inner ℝ (b j) ((U^i) (b j))
  exact real_inner_comm _ _

theorem pointwise (U : Rot E) (test : ‖op (U^q)-1‖ ≤ ε) (i j : d) :
    ‖(1-(mat b U)^q) i j‖ ≤ ε := by
  rw [← power,Matrix.sub_apply,← at_one b]
  change ‖(↑(inner ℝ (b i) (b j)) : ℂ) - ↑(inner ℝ (b i) ((U^q) (b j)))‖ ≤ _
  rw [norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,← inner_sub_right]
  let X := op (U^q) - 1
  change ‖inner ℝ (b i) (X (b j))‖ ≤ ε
  refine (norm_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.1 i,one_mul]
  refine (X.le_opNorm _).trans ?_
  rw [b.orthonormal.1 j,mul_one]
  exact test
end Growth.FrameMatrix
end
@[expose] public noncomputable section
namespace Growth.FrameMatrix
open Finset Module Matrix
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open AffineReturn AffinePairs PhasePair
open scoped InnerProductSpace Matrix Classical
set_option maxHeartbeats 580000

variable {E Γ ι d : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Group Γ] [MulAction Γ E] {G : Type*} [Group G] {π : Γ →* G} [Fintype d] [DecidableEq d]
  (b : OrthonormalBasis d ℝ E) {J q : ℕ} {ρ R ε δ : ℝ}
variable [FiniteDimensional ℝ E]

theorem match_trace (U : Rot E) (test : ‖op (U^q)-1‖ ≤ ε)
    (tight : (Fintype.card d:ℝ)*ε ≤ 1-ρ) : Matches U (mat b U) q ρ := by
  obtain ⟨f,P,Q,unit,inv,eq⟩ := UnitaryBasis.diagonalize _ (unitary b U)
  exact ⟨exact_time b U q,f,P,Q,unit,inv,eq,fun i =>
    (UnitaryBasis.power_error inv eq (pointwise b U test) i).trans tight⟩

theorem returns (σ : ι → ι ↪ Γ) (U : ι → Rot E)
    (part : ∀ i j, LinearPart (σ i j) ((U i)⁻¹ * U j))
    (jump : ∀ i j, (J:ℝ)*‖(σ i j) • (0:E)‖ ≤ R/2)
    (hold : ∀ i j q, 0 < q → q ≤ J → (π (σ i j))^q = 1 →
      ∀ z : E, ‖z‖ ≤ R → dist ((σ i j)^q • z) z ≤ δ)
    (pos : 0 < R) (e : 0 ≤ ε) (fee : 2*δ ≤ R*ε)
    (tight : (Fintype.card d:ℝ)*ε ≤ 1-ρ) :
    Returns E π σ (fun i => frame b (U i)) J ρ R δ := by
  intro i j q pq jq ret
  have hk := hold i j q pq jq ret
  refine ⟨_,part i j,?_,jump i j,hk⟩
  rw [relative]
  exact match_trace b _ (test_matrix (part i j) pos e fee hk) tight
end Growth.FrameMatrix
end

/- Growth project. The cost and the returns of the word kernel.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.KernelPlan
open Real LabelCaps LogCosts
set_option maxHeartbeats 620000
variable {t H x y b : ℝ} {D J L : ℕ}
def gap (t : ℝ) : ℝ := exp (-scale t 450000)
def radius (t : ℝ) : ℝ := 1-gap t
def steps (t : ℝ) := ⌈exp (scale t 454000)⌉₊

theorem gap_pos (t : ℝ) : 0 < gap t := exp_pos _

theorem gap_eq (t : ℝ) : 1-radius t = gap t := by unfold radius; ring

theorem gap_le (h : Range t H) (m : b ≤ 450000) (x0 : x ≤ 1000000000) :
    x * scale t b ≤ exp (scale t 450000) := by
  apply le_trans (enlarge h.clock (b := 450001) (by linarith) (by linarith)).le
  rw [scale,exp_le_exp]
  linarith [charge h.clock,scale_mono h.ht.le (by norm_num : (2:ℝ) ≤ 450000),h.ht]

theorem big (h : Range t H) (a : 1 ≤ b) :
    1000000000000 ≤ scale t b :=
  (scale_one h.clock).le.trans (scale_mono h.ht.le a)

theorem margin (h : Range t H) (cap : (J:ℝ) ≤ scale t 444000) :
    64*(J:ℝ)*(1-radius t) ≤ 1 ∧
      (1-radius t)*(8*(J:ℝ))^(16*J) ≤ 1 := by
  rw [gap_eq,gap,exp_neg]
  constructor
  · rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    exact (mul_le_mul_of_nonneg_left cap (by norm_num)).trans
      (gap_le h (by norm_num) (by norm_num))
  · rw [inv_mul_le_iff₀ (exp_pos _),mul_one]
    have b : 8*(J:ℝ) ≤ exp (444001*t) :=
      (mul_le_mul_of_nonneg_left cap (by norm_num)).trans
        (enlarge h.clock (b := 444001) (by norm_num) (by norm_num)).le
    apply (pow_le_pow_left₀ (by positivity) b (16*J)).trans
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    have p := mul_le_mul cap (charge h.clock)
      (by have := h.ht; positivity) (scale_pos ..).le
    rw [← scale_add] at p
    have j : 0 ≤ (J:ℝ)*t := mul_nonneg (by positivity) h.ht.le
    linarith only [p,j,scale_mono h.ht.le (by norm_num : (444000:ℝ)+2 ≤ 450000)]
end Growth.KernelPlan
end
@[expose] public noncomputable section
namespace Growth.KernelPlan
open Real LabelCaps LogCosts
set_option maxHeartbeats 620000
variable {t H x y b : ℝ} {D J L : ℕ}
theorem length_low (t : ℝ) :
    exp (scale t 454000) ≤ (steps t:ℝ) := Nat.le_ceil _

theorem length_high (h : Range t H) :
    (steps t:ℝ)+1 ≤ exp (2*scale t 454000) := by
  let z := scale t 454000
  have a : (steps t:ℝ) < exp z + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  rw [two_mul,exp_add]
  have p : 3 ≤ exp z := by linarith [add_one_le_exp z,big h (by norm_num : (1:ℝ) ≤ 454000)]
  change _ ≤ exp z * exp z
  nlinarith

theorem tail (h : Range t H) :
    radius t ^ (steps t + 1) ≤ exp (-scale t 3461000) := by
  have r : 0 ≤ radius t := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [scale_pos t 450000]))
  have u : radius t ≤ exp (-(gap t)) := by
    unfold radius
    linarith [add_one_le_exp (-gap t)]
  refine (pow_le_pow_left₀ r u _).trans ?_
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff]
  have f : scale t 3461000 ≤ exp (scale t 454000) * gap t := by
    rw [gap,← exp_add,scale,exp_le_exp]
    have c := scale_mono h.ht.le (by norm_num : (2:ℝ) ≤ 450000)
    have m := enlarge h.clock (by norm_num : (2:ℝ) ≤ 1000000000000)
      (by norm_num : (450000:ℝ)+1 ≤ 454000)
    linarith only [c,m,h.ht,charge h.clock]
  exact f.trans (mul_le_mul_of_nonneg_right
    ((length_low t).trans (by push_cast; linarith)) (gap_pos t).le)

theorem two_exp (h : Range t H) (b1 : 1 ≤ b) : 3 ≤ exp (scale t b) := by
  linarith only [big h b1,add_one_le_exp (scale t b)]

theorem power_pay (h : Range t H) (cap : (D:ℝ) ≤ scale t 3001000)
    (xp : 0 ≤ x) (xc : x ≤ exp (3*scale t 454000)) :
    x^D ≤ exp (scale t 3456000) := by
  refine (pow_le_pow_left₀ xp xc _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  refine (mul_le_mul_of_nonneg_right cap
    (by have := scale_pos t 454000; positivity : 0 ≤ 3*scale t 454000)).trans ?_
  rw [mul_left_comm,← scale_add]
  exact (enlarge h.clock (by norm_num) (by norm_num)).le
end Growth.KernelPlan
end
@[expose] public noncomputable section
namespace Growth.KernelPlan
open Real LabelCaps LogCosts
set_option maxHeartbeats 620000
variable {t H x y b : ℝ} {D J L : ℕ}
theorem plan (h : Range t H) (dc : (D:ℝ) ≤ scale t 3001000)
    (jc : (J:ℝ) ≤ scale t 444000) :
    ReturnSign.Ready J (steps t) D (radius t) := by
  have ready := margin h jc
  refine ⟨⟨?_,sub_lt_self 1 (gap_pos t),?_⟩,ready.1,ready.2⟩
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [scale_pos t 450000]))
  have a := two_exp h (by norm_num : (1:ℝ) ≤ 454000)
  have s := scale_pos t 454000
  have c : (3:ℝ)^D ≤ exp (scale t 3456000) :=
    power_pay h dc (by norm_num) (a.trans (exp_le_exp.mpr (by linarith)))
  have b : ((steps t:ℝ)+1)^D*2^D ≤ exp (scale t 3456000) := by
    rw [← mul_pow]
    refine power_pay h dc (by positivity) ?_
    have z := mul_le_mul (length_high h) (show 2 ≤ exp (scale t 454000) by linarith)
      (by norm_num) (exp_pos _).le
    rw [← exp_add] at z
    exact z.trans (exp_le_exp.mpr (by linarith))
  have r : 0 ≤ radius t := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [scale_pos t 450000]))
  refine (mul_le_mul (add_le_add c b) (tail h) (by positivity) (by positivity)).trans ?_
  rw [← two_mul,mul_assoc,← exp_add]
  have low : scale t 3456000 + -scale t 3461000 ≤ -4 := by
    linarith only [enlarge h.clock (by norm_num : (2:ℝ) ≤ 1000000000000)
      (by norm_num : (3456000:ℝ)+1 ≤ 3461000),big h (by norm_num : (1:ℝ) ≤ 3456000)]
  have p := exp_le_exp.mpr low
  rw [exp_neg (4:ℝ),← one_div,le_div_iff₀ (exp_pos _)] at p
  linarith only [p,mul_le_mul_of_nonneg_left (add_one_le_exp 4)
    (exp_pos (scale t 3456000 + -scale t 3461000)).le,exp_pos (scale t 3456000 + -scale t 3461000)]
end Growth.KernelPlan
end
@[expose] public noncomputable section
namespace Growth.KernelPlan
open Real LabelCaps LogCosts
set_option maxHeartbeats 620000
variable {t H x y b : ℝ} {D J L : ℕ}
theorem cost (h : Range t H) (dc : (D:ℝ) ≤ scale t 3001000)
    (jc : (J:ℝ) ≤ scale t 444000) :
    ResidueKernel.price J (steps t) D ≤ exp (scale t 3460000) := by
  let z := scale t 3456000
  have zp : 0 < z := scale_pos ..
  have sc : 2*scale t 454000 ≤ z := (enlarge h.clock (by norm_num) (by norm_num)).le
  have l : (steps t:ℝ)+1 ≤ exp z := (length_high h).trans (exp_le_exp.mpr sc)
  have k : ((steps t:ℝ)+1)^D ≤ exp z :=
    power_pay h dc (by positivity) ((length_high h).trans
      (exp_le_exp.mpr (by linarith [scale_pos t 454000])))
  have j : (J:ℝ) ≤ exp z :=
    jc.trans ((scale_mono h.ht.le (show (444000:ℝ) ≤ 3456000 by norm_num)).trans
      (by change z ≤ exp z; linarith [add_one_le_exp z]))
  have p := mul_le_mul j (pow_le_pow_left₀ (by positivity)
    (mul_le_mul l k (by positivity) (exp_pos _).le) 2) (by positivity) (exp_pos _).le
  rw [← exp_add,← exp_nat_mul,← exp_add] at p
  unfold ResidueKernel.price
  have v : z + (2:ℕ)*(z+z) = 5*z := by norm_num; ring
  rw [v] at p
  have b : 1 ≤ exp (5*z) := one_le_exp (by positivity)
  have m : 1 + exp (5*z) ≤ exp (5*z)*exp z :=
    calc
      _ ≤ exp (5*z)*2 := by linarith only [b]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        change 2 ≤ exp (scale t 3456000)
        linarith [two_exp h (by norm_num : (1:ℝ) ≤ 3456000)]) (exp_pos _).le
  rw [← exp_add] at m
  refine (add_le_add le_rfl p).trans (m.trans (exp_le_exp.mpr ?_))
  rw [show 5*z+z = 6*scale t 3456000 by unfold z; ring]
  exact (enlarge h.clock (by norm_num) (by norm_num)).le
end Growth.KernelPlan
end
@[expose] public noncomputable section
namespace Growth.SlicePlan
open Real LabelCaps LogCosts KernelPlan AffinePairs
set_option maxHeartbeats 770000
variable {t H r R : ℝ} {a D J W S B : ℕ}
def rank (t : ℝ) := ⌈scale t 2535900⌉₊

theorem rank_lower (t : ℝ) : scale t 2535900 ≤ (rank t:ℝ) := Nat.le_ceil _

theorem rank_upper (h : Range t H) (j : (J:ℝ) ≤ scale t 444000)
    (d : scale t 2980000 ≤ (D:ℝ)) : 4*J*rank t ≤ D := by
  have u : (rank t:ℝ) ≤ 2*scale t 2535900 := by
    unfold rank
    linarith [big h (by norm_num : (1:ℝ) ≤ 2535900),
      Nat.ceil_lt_add_one (scale_pos t 2535900).le]
  have e : 4*(J:ℝ)*(rank t:ℝ) ≤ D := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left j (by norm_num)) u (by positivity)
      (by have := scale_pos t 444000; positivity)).trans ?_
    rw [show 4*scale t 444000*(2*scale t 2535900) =
      8*scale t (444000+2535900) by rw [scale_add]; ring]
    exact (enlarge h.clock (by norm_num) (by norm_num)).le.trans d
  exact_mod_cast e

theorem two_power (a : ℕ) : (2:ℝ)^a = exp (a*log 2) := by
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]

theorem radii (h : Range t H) (rp : 0 < r)
    (l : exp (20*scale t 976000)*r ≤ R) (u : R ≤ exp (22*scale t 976000)*r) :
    ∃ a : ℕ, (2:ℝ)^a*(22*r) ≤ R/2 ∧ R ≤ 2^(a+1)*(48*r) ∧
      scale t 976000 ≤ a*log 2 ∧ (a:ℝ) ≤ 50*scale t 976000 := by
  let z := scale t 976000
  have bigz : 1000000000000 ≤ z := big h (by norm_num)
  have h44 : (44:ℝ) ≤ exp z := by linarith only [bigz,add_one_le_exp z]
  have a44 : 44*r ≤ R :=
    (mul_le_mul_of_nonneg_right (h44.trans (exp_le_exp.mpr
      (show z ≤ 20*z by linarith))) rp.le).trans l
  obtain ⟨a,alo,ahi⟩ := exists_nat_pow_near
    ((one_le_div (by positivity : 0 < 44*r)).mpr a44) (by norm_num : (1:ℝ) < 2)
  have p := (le_div_iff₀ (by positivity : 0 < 44*r)).mp alo
  have q := (div_lt_iff₀ (by positivity : 0 < 44*r)).mp ahi
  have w : R < (2:ℝ)^(a+1)*(48*r) :=
    q.trans (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  refine ⟨a,by linarith only [p],w.le,?_,?_⟩
  · have e : exp (20*z) ≤ (2:ℝ)^(a+1)*44 := by
      apply le_of_mul_le_mul_right _ rp
      rw [mul_assoc]
      exact l.trans q.le
    refine le_trans (b := z) le_rfl ?_
    have v := e.trans (mul_le_mul_of_nonneg_left h44 (by positivity))
    rw [two_power,← exp_add,exp_le_exp,Nat.cast_succ] at v
    linarith only [v,unit_log_two,bigz]
  · have e : (2:ℝ)^a ≤ exp (22*z) := by
      apply le_of_mul_le_mul_right _ rp
      refine le_trans ?_ (p.trans u)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [two_power,exp_le_exp] at e
    change _ ≤ 50*z
    linarith only [e,mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α := ℝ) a),bigz,
      Nat.cast_nonneg (α := ℝ) a]
end Growth.SlicePlan
end
@[expose] public noncomputable section
namespace Growth.SlicePlan
open Real LabelCaps LogCosts KernelPlan AffinePairs
set_option maxHeartbeats 770000
variable {t H r R : ℝ} {a D J W S B : ℕ}
theorem rows (h : Range t H) (up : (a:ℝ) ≤ 50*scale t 976000)
    (dc : (D:ℝ) ≤ scale t 3001000) (wc : (W:ℝ) ≤ scale t 2500000) :
    ((5*D+(a+1+8)*W:ℕ):ℝ)*log 2 ≤ scale t 3501000 := by
  refine (mul_le_of_le_one_right (by positivity)
    (by linarith [unit_log_two] : log 2 ≤ 1)).trans ?_
  push_cast
  have aa : (a:ℝ)+1+8 ≤ 51*scale t 976000 :=
    by linarith only [up,big h (by norm_num : (1:ℝ) ≤ 976000)]
  have j := mul_le_mul aa wc (by positivity)
    (by have := scale_pos t 976000; positivity)
  rw [mul_assoc 51,← scale_add] at j
  have d := dc.trans (scale_mono h.ht.le
    (show (3001000:ℝ) ≤ 976000+2500000 by norm_num))
  linarith only [d,j,enlarge h.clock (by norm_num : (56:ℝ) ≤ 1000000000000)
    (by norm_num : (976000:ℝ)+2500000+1 ≤ 3501000)]

theorem saved (h : Range t H) (low : scale t 976000 ≤ (a:ℝ)*log 2) :
    4*scale t 3510000 ≤ ((a*rank t:ℕ):ℝ)*log 2 := by
  have v := mul_le_mul low (rank_lower t) (scale_pos ..).le
    ((scale_pos ..).le.trans low)
  rw [← scale_add] at v
  refine (enlarge h.clock (b := 976000+2535900) (by norm_num) (by norm_num)).le.trans ?_
  push_cast
  rw [mul_right_comm]
  exact v

theorem sparse (h : Range t H) (low : scale t 976000 ≤ (a:ℝ)*log 2)
    (up : (a:ℝ) ≤ 50*scale t 976000)
    (dc : (D:ℝ) ≤ scale t 3001000) (wc : (W:ℝ) ≤ scale t 2500000)
    (ratio : (B:ℝ) ≤ exp (scale t 3500500)*S) :
    Sparse t D W a (rank t) B S := by
  unfold Sparse
  refine (mul_le_mul_of_nonneg_left ratio (by positivity)).trans ?_
  rw [← mul_assoc,mul_right_comm (exp _),two_power,two_power,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [saved h low,rows h up dc wc,scale_pos t 3510000,
    scale_mono h.ht.le (by norm_num : (3501000:ℝ) ≤ 3510000),
    scale_mono h.ht.le (by norm_num : (3500500:ℝ) ≤ 3510000)]
end Growth.SlicePlan
end
@[expose] public noncomputable section
namespace Growth.SlicePlan
open Real LabelCaps LogCosts KernelPlan AffinePairs
set_option maxHeartbeats 770000
variable {t H r R : ℝ} {a D J W S B : ℕ}
def tol (t : ℝ) := exp (-(100*scale t 976000))

theorem small (h : Range t H) (dc : (D:ℝ) ≤ scale t 3001000) :
    (D:ℝ)*tol t ≤ 1-radius t ∧
    4*(D:ℝ)*tol t*exp (22*scale t 976000) ≤ 1 := by
  have t0 := h.ht
  have q := charge h.clock
  have z := scale_mono h.ht.le (show (2:ℝ) ≤ 976000 by norm_num)
  have g := scale_mono h.ht.le (show (450000:ℝ) ≤ 976000 by norm_num)
  have e := enlarge h.clock (by norm_num : (4:ℝ) ≤ 1000000000000)
    (by norm_num : (3001000:ℝ)+1 ≤ 3001001)
  constructor
  · refine (mul_le_mul_of_nonneg_right dc (exp_pos _).le).trans ?_
    rw [gap_eq,gap,scale,← exp_add,exp_le_exp]
    linarith
  · have c := (mul_le_mul_of_nonneg_left dc (by norm_num : (0:ℝ) ≤ 4)).trans e.le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (exp_pos _).le)
      (exp_pos _).le).trans ?_
    rw [scale,← exp_add,← exp_add,exp_le_one_iff]
    linarith

theorem affine (h : Range t H) (dc : (D:ℝ) ≤ scale t 3001000)
    (rp : 0 < r) (up : R ≤ exp (22*scale t 976000)*r) :
    (D:ℝ)*(4*tol t)*(R/2) ≤ r/2 := by
  have p := mul_le_mul_of_nonneg_left up
    (by have w : 0 < tol t := exp_pos _; positivity : 0 ≤ 4*(D:ℝ)*tol t)
  rw [← mul_assoc] at p
  linarith only [p,mul_le_mul_of_nonneg_right (small h dc).2 rp.le,one_mul r]
end Growth.SlicePlan
end
@[expose] public noncomputable section
namespace Growth.WordPairs
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module AffineReturn SteeredCount Steering
open AffinePairs LabelCaps LogCosts TerminalIncidence
open Real (exp exp_pos exp_le_exp)
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 980000

variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ}
  {M : Submodule ℝ E} {G : Type*} [Group G] {π : Γ →* G} {T : Finset G}
  {ι : Type} {κ V : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {t H r R δ : ℝ} {J n m k : ℕ} {s : ι → Γ}
def late (π : Γ →* G) (s : ι → Γ) (J : ℕ) (i j : ι) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ J → ((π (s i))⁻¹*π (s j))^q ≠ 1

def diff (u : Function.Injective (π ∘ s)) (i : ι) : ι ↪ Γ where
  toFun j := (s i)⁻¹ * s j
  inj' := fun _ _ e => u (congrArg π (mul_left_cancel e))

omit [Fintype ι] in
theorem orders (u : Function.Injective (π ∘ s)) :
    late π s J = beyond π (diff u) J := by
  funext i j
  unfold late beyond
  change _ = (∀ q : ℕ, 0 < q → q ≤ J → π ((s i)⁻¹*s j)^q ≠ 1)
  rw [map_mul,map_inv]

theorem extends_to (w : Walk A E) {a : Γ} (z : a ∈ A n) (nm : n ≤ m) :
    a ∈ A m := by
  have e := w.product z (w.one (m-n))
  rwa [mul_one,Nat.add_sub_of_le nm] at e

theorem power_len (w : Walk A E) {a : Γ} (z : a ∈ A m) (q : ℕ) :
    a^q ∈ A (q*m) := by
  induction q with
  | zero => simpa using w.one 0
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    exact w.product ih z

omit [Fintype ι] in
theorem jump (w : Walk A E) (s : ι → Γ)
    (dn : ∀ i, 4*(J:ℝ)*‖s i • (0:E)‖ ≤ R) (i j : ι) :
    (J:ℝ)*‖((s i)⁻¹*s j) • (0:E)‖ ≤ R/2 := by
  have a : ‖((s i)⁻¹*s j) • (0:E)‖ ≤ ‖s j • (0:E)‖ + ‖s i • (0:E)‖ := by
    rw [mul_smul,← dist_zero_right,← w.iso (s i),smul_inv_smul]
    simpa [dist_comm (0:E)] using dist_triangle (s j • (0:E)) 0 (s i • (0:E))
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) J),dn i,dn j]
end Growth.WordPairs
end
@[expose] public noncomputable section
namespace Growth.WordPairs
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module AffineReturn SteeredCount Steering
open AffinePairs LabelCaps LogCosts TerminalIncidence
open Real (exp exp_pos exp_le_exp)
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 980000

variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ}
  {M : Submodule ℝ E} {G : Type*} [Group G] {π : Γ →* G} {T : Finset G}
  {ι : Type} {κ V : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {t H r R δ : ℝ} {J n m k : ℕ} {s : ι → Γ}
structure Window (A : ℕ → Set Γ) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MulAction Γ E] (π : Γ →* G) (s : ι → Γ)
    (T : Finset G) (J n m k : ℕ) (R r δ : ℝ) : Prop where
  pos : 0 < J
  len : ∀ i, s i ∈ A m
  distinct : Function.Injective (π ∘ s)
  near : ∀ i, 4*(J:ℝ)*‖s i • (0:E)‖ ≤ R
  cover : ∀ g ∈ A (n+(m+m)), ‖g • (0:E)‖ ≤ 3*R+r → π g ∈ T
  long : n+(m+m) ≤ k
  power : J*(m+m) ≤ k
  error : δ ≤ r/2
  agree : ∀ g ∈ A k, ∀ h ∈ A k, π g = π h →
    ∀ x : E, ‖x‖ ≤ R → dist (g • x) (h • x) ≤ δ

theorem localize (w : Walk A E) (rp : 0 < r)
    (z : Window A E π s T J n m k R r δ) (i : ι) :
    TubeLaw.Local A E π (univ.map (diff z.distinct i)) T n (m+m) R r := by
  have p : 1 ≤ (J:ℝ) := by exact_mod_cast z.pos
  refine ⟨?_,?_,z.cover,?_⟩
  · intro g hg
    obtain ⟨j,_,rfl⟩ := mem_map.mp hg
    refine ⟨w.product (w.inverse (z.len i)) (z.len j),?_⟩
    have b := jump w s z.near i j
    have x : 0 ≤ R := by linarith [z.near i,
      show 0 ≤ 4*(J:ℝ)*‖s i • (0:E)‖ by positivity]
    exact (le_mul_of_one_le_left (norm_nonneg _) p).trans
      (b.trans (by linarith))
  · intro a ha b hb eq
    obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    obtain ⟨l,_,rfl⟩ := mem_map.mp hb
    change π ((s i)⁻¹*s j) = π ((s i)⁻¹*s l) at eq
    rw [map_mul,map_mul] at eq
    rw [z.distinct (show (π ∘ s) j = (π ∘ s) l from mul_left_cancel eq)]
  · intro a ha b hb eq x hx
    exact (z.agree a (extends_to w ha z.long) b (extends_to w hb z.long)
      eq x hx).trans (by linarith [z.error])

omit [Fintype ι] in
theorem returns (w : Walk A E) (z : Window A E π s T J n m k R r δ)
    (i j : ι) (q : ℕ) (_ : 0 < q) (jq : q ≤ J)
    (ret : (π (diff z.distinct i j))^q = 1) (x : E) (rx : ‖x‖ ≤ R) :
    dist ((diff z.distinct i j)^q • x) x ≤ δ := by
  have p := w.product (w.inverse (z.len i)) (z.len j)
  have l := extends_to w (power_len w p q) ((Nat.mul_le_mul_right _ jq).trans z.power)
  have e : π ((diff z.distinct i j)^q) = π 1 := by rw [map_pow,ret,map_one]
  have j' := z.agree _ l 1 (w.one k) e x rx
  rw [one_smul] at j'
  exact j'
end Growth.WordPairs
end
@[expose] public noncomputable section
namespace Growth.WordPairs
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module AffineReturn SteeredCount Steering
open AffinePairs LabelCaps LogCosts TerminalIncidence
open Real (exp exp_pos exp_le_exp)
open scoped RealInnerProductSpace BigOperators Classical
set_option maxHeartbeats 980000

variable {E Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Group Γ] [MulAction Γ E] {A : ℕ → Set Γ}
  {M : Submodule ℝ E} {G : Type*} [Group G] {π : Γ →* G} {T : Finset G}
  {ι : Type} {κ V : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {t H r R δ : ℝ} {J n m k : ℕ} {s : ι → Γ}
variable [FiniteDimensional ℝ E]

structure Data (A : ℕ → Set Γ) (U : Γ →* Rot E) (M : Submodule ℝ E)
    (π : Γ →* G) (s : ι → Γ) (T : Finset G) (J n m k : ℕ) (t R r δ : ℝ) : Prop where
  walk : Walk A E
  part : ∀ g, LinearPart g (U g)
  near : Window A E π s T J n m k R r δ
  move : Steer A M n R r
  pos : 0 < r
  inner : exp (20*scale t 976000)*r ≤ R
  outer : R ≤ exp (22*scale t 976000)*r
  err : 2*δ ≤ R*SlicePlan.tol t
  lower : scale t 2980000 ≤ (finrank ℝ E:ℝ)
  upper : (finrank ℝ E:ℝ) ≤ scale t 3001000
  tube : (finrank ℝ M:ℝ) ≤ scale t 2500000
  order : (J:ℝ) ≤ scale t 444000
  size : (T.card:ℝ) ≤ exp (scale t 3500500)*Fintype.card ι

variable {U : Γ →* Rot E}

theorem count [Nonempty ι] (h : Range t H)
    (z : Data A U M π s T J n m k t R r δ)
    (x : ι → V) (ux : ∀ i, ‖x i‖ ≤ 1) : PairCount x (late π s J) t := by
  let d := Fin (finrank ℝ E)
  let b : OrthonormalBasis d ℝ E := stdOrthonormalBasis ℝ E
  have dim : finrank ℝ E = Fintype.card d := (Fintype.card_fin _).symm
  let : Nonempty d := Fintype.card_pos_iff.mp (by
    rw [← dim]
    exact_mod_cast (scale_pos ..).trans_le z.lower)
  let y (i : ι) := U (s i)
  let v (i : ι) := FrameMatrix.frame b (y i)
  have dc := z.upper
  rw [dim] at dc
  have rp : 0 < R := (mul_pos (exp_pos _) z.pos).trans_le z.inner
  have rel : Returns E π (diff z.near.distinct) v J (KernelPlan.radius t) R δ := by
    refine FrameMatrix.returns (π := π) (J := J) (ε := SlicePlan.tol t) b (diff z.near.distinct) y ?_ (jump z.walk s z.near.near)
      (returns z.walk z.near) rp (exp_pos _).le z.err (SlicePlan.small h dc).1
    intro i j
    have p := z.part ((s i)⁻¹*s j)
    rw [map_mul,map_inv] at p
    exact p
  obtain ⟨a,low,high,al,au⟩ := SlicePlan.radii h z.pos z.inner z.outer
  rw [orders z.near.distinct]
  exact AffinePairs.count _ v (fun i => FrameMatrix.full b (y i)) z.walk
    (KernelPlan.plan h dc z.order) dim rel z.pos low high z.move
    (localize z.walk z.pos z.near) (exp_pos _).le z.err z.near.error
    (SlicePlan.affine h z.upper z.pos z.outer) (SlicePlan.rank_upper h z.order z.lower)
    (SlicePlan.sparse h al au z.upper z.tube z.size) (KernelPlan.cost h dc z.order) x ux

theorem impossible [Nonempty ι] [Nonempty κ] (h : Range t H)
    (z : Data A U M π s T J n m k t R r δ)
    (x : ι → V) (y : κ → V) (ux : ∀ i, ‖x i‖ ≤ 1) (uy : ∀ i, ‖y i‖ ≤ 1)
    (hm : LargeMeans y t H)
    (weak : Translates x y (scale t (-1001000)) (firstD t H))
    (strong : ∀ i j, late π s J i j → scale t (-772000) ≤ |⟪x i,x j⟫| →
      Translates x y |⟪x i,x j⟫| (secondD t H)) : False :=
  TerminalIncidence.impossible h x y _ ux uy (count h z x ux) hm weak strong
end Growth.WordPairs
end
