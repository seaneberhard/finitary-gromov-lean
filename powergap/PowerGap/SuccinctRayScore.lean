/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctConjugateMoments
public import PowerGap.SuccinctFibreScore
public import PowerGap.SuccinctGramMean
public import PowerGap.SuccinctJetSeparation
public import PowerGap.SuccinctKernelFlip
public import PowerGap.SuccinctScoreOdds
public import PowerGap.Tilt

/-! A local drift and a local mean-square bound suffice for a linear approximation to a product of independent rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {G : Type} [Monoid G] {f : G → V} {u : A → G} {x : V} {r : ℝ}

def product (u : A → G) : (n : ℕ) → Batch A n → G
  | 0, _ => 1
  | n+1, z => product u n z.1 * u z.2

def increment (f : G → V) (u : A → G) (D : A → V →L[ℝ] V) (x : V) (g : G) (a : A) :=
  f (g*u a) - f g - D a x

structure LocalError (p : Pool A) (D : A → V →L[ℝ] V) (x : V)
    (f : G → V) (u : A → G) (r : ℝ) : Prop where
  start : f 1 = 0
  size : ‖x‖^2 ≤ 4*r
  drift : ∀ g, ‖p.avg (increment f u D x g)‖^2 ≤ 16*r^2
  noise : ∀ g, p.avg (fun a => ‖increment f u D x g a‖^2) ≤ 8*r*‖f g‖^2 + 64*r^2

def discrepancy (f : G → V) (u : A → G) (D : A → V →L[ℝ] V) (x : V)
    (n : ℕ) (z : Batch A n) := f (product u n z) - acc D n z x

omit [FiniteDimensional ℝ V] in
theorem discrepancy_step (f : G → V) (u : A → G) (D : A → V →L[ℝ] V) (x : V)
    (n : ℕ) (z : Batch A n) (a : A) :
    discrepancy f u D x (n+1) (z,a) =
      discrepancy f u D x n z + increment f u D x (product u n z) a := by
  simp only [discrepancy,product,acc,add_apply,increment]
  abel

omit [FiniteDimensional ℝ V] in
theorem expand_error (p : Pool A) (v : V) (e : A → V) {m : ℝ} (mp : 0 ≤ m) :
    m*p.avg (fun a => ‖v+e a‖^2) ≤
      (m+1)*‖v‖^2 + m^2*‖p.avg e‖^2 + m*p.avg (fun a => ‖e a‖^2) := by
  have t := twice_dot v (m • p.avg e)
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg mp,mul_pow] at t
  simp only [norm_add_sq_real,p.add,p.const,p.mul,p.right]
  linarith only [t]

omit [FiniteDimensional ℝ V] in
theorem LocalError.step (h : LocalError p D x f u r) (hr : 0 ≤ r)
    (n : ℕ) (z : Batch A n) {m : ℝ} (mp : 0 ≤ m) :
    m*p.avg (fun a => ‖discrepancy f u D x (n+1) (z,a)‖^2) ≤
      (m+1+16*m*r)*‖discrepancy f u D x n z‖^2 +
      (m^2*16*r^2 + m*64*r^2) + 16*m*r*‖acc D n z x‖^2 := by
  simp only [discrepancy_step]
  have e : ‖f (product u n z)‖^2 ≤
      2*‖discrepancy f u D x n z‖^2 + 2*‖acc D n z x‖^2 := by
    let y := discrepancy f u D x n z
    have a := twice_dot y (acc D n z x)
    have b := norm_add_sq_real y (acc D n z x)
    rw [show y + acc D n z x = f (product u n z) by simp [y,discrepancy]] at b
    linarith only [a,b]
  refine (expand_error p _ _ mp).trans ?_
  have z₁ := mul_le_mul_of_nonneg_left (h.drift (product u n z)) (sq_nonneg m)
  have z₂ := mul_le_mul_of_nonneg_left (h.noise (product u n z)) mp
  have z₃ := mul_le_mul_of_nonneg_left e (show 0 ≤ 8*m*r by positivity)
  linarith only [z₁,z₂,z₃]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The expected squared difference between a product and its centered linear part is at most a constant times the square of the accumulated single-step variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {G : Type} [Monoid G] {f : G → V} {u : A → G} {x : V} {r : ℝ}

theorem iteration_room {m r : ℝ} (mp : 0 ≤ m) (small : 64*(m+1)*r ≤ 1) :
    (m+1+1+16*(m+1)*r)*(1000*m^2*r^2) +
      ((m+1)^2*16*r^2+(m+1)*64*r^2) + 16*(m+1)*r*(4*m*(4*r)) ≤
    (m+1)*(1000*(m+1)^2*r^2) := by
  have b : 0 ≤ 478*m^2+2648*m+920 := by positivity
  have c := mul_nonneg b (sq_nonneg r)
  have d := mul_le_mul_of_nonneg_right small (show 0 ≤ 250*m^2*r^2 by positivity)
  linarith only [c,d]

omit [FiniteDimensional ℝ V] in
theorem LocalError.total (h : LocalError p D x f u r) (m : Centered p D) (hr : 0 ≤ r)
    (n : ℕ) (small : 64*(n:ℝ)*r ≤ 1) :
    (p.batch n).avg (fun z => ‖discrepancy f u D x n z‖^2) ≤ 1000*n^2*r^2 := by
  induction n with
  | zero => simp [draw_zero,discrepancy,product,h.start,acc]
  | succ n ih =>
    rw [Nat.cast_succ] at small
    have kp : 0 < (n:ℝ)+1 := by positivity
    have b := ih ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (show (0:ℝ) ≤ 64 by norm_num)) hr).trans small)
    have e := m.second_le x n
    have g := e.trans (mul_le_mul_of_nonneg_left h.size (by positivity))
    rw [draw_succ,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ kp
    rw [← Pool.mul]
    refine ((p.batch n).mono (fun z _ => h.step hr n z kp.le)).trans ?_
    rw [Pool.add,Pool.add,Pool.mul,Pool.const,Pool.mul]
    exact (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left b (by positivity)) le_rfl)
      (mul_le_mul_of_nonneg_left g (by positivity))).trans
        (iteration_room (Nat.cast_nonneg _) small)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Centered isometries preserve the variance up to the squared drift. Rounding costs twice the squared radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {G : Type} [Monoid G] {f : G → V} {u : A → G} {x : V} {r : ℝ}

def subtractMean (p : Pool A) (T : A → V →L[ℝ] V) (a : A) := T a - p.avg T

def Preserves (p : Pool A) (T : A → V →L[ℝ] V) : Prop :=
  ∀ a ∈ p.supp, ∀ x, ‖T a x‖ = ‖x‖

theorem Pool.congr {W : Type} [AddCommMonoid W] [Module ℝ W] (p : Pool A) {f g : A → W}
    (h : ∀ a ∈ p.supp, f a = g a) : p.avg f = p.avg g :=
  sum_congr rfl (fun a ha => by rw [h a ha])

omit [FiniteDimensional ℝ V] in
theorem Preserves.avg (h : Preserves p T) (y : V) :
    p.avg (fun a => ‖T a y‖^2) = ‖y‖^2 :=
  (p.congr (g := fun _ => ‖y‖^2) (fun a ha => by rw [h a ha y])).trans (p.const _)

omit [FiniteDimensional ℝ V] in
theorem zero_mean (p : Pool A) (T : A → V →L[ℝ] V) : p.avg (subtractMean p T) = 0 := by
  unfold subtractMean
  rw [p.sub,p.const,sub_self]

omit [FiniteDimensional ℝ V] in
theorem Preserves.operate (h : Preserves p T) {a : A} (ha : a ∈ p.supp) (y : V) :
    ‖subtractMean p T a y‖ ≤ 2*‖y‖ := by
  have b := (p.size (fun a => T a y)).trans_eq (h.avg y)
  rw [p.apply] at b
  have d : ‖(p.avg T) y‖ ≤ ‖y‖ := le_of_sq_le_sq b (norm_nonneg _)
  rw [subtractMean,sub_apply]
  apply (norm_sub_le (T a y) ((p.avg T) y)).trans
  rw [h a ha y,two_mul]
  exact add_le_add le_rfl d

omit [FiniteDimensional ℝ V] in
theorem Preserves.center (h : Preserves p T) : Centered p (subtractMean p T) where
  vanish := zero_mean p T
  bound a ha := (subtractMean p T a).opNorm_le_bound (by norm_num) (h.operate ha)

omit [FiniteDimensional ℝ V] in
theorem Preserves.linear (h : Preserves p T) (y : V) (n : ℕ) :
    (p.batch n).avg (fun b => ‖acc (subtractMean p T) n b y‖^2) =
      n*(‖y‖^2-‖(p.avg T) y‖^2) := by
  have a := p.variance (fun a => T a y)
  rw [p.apply,h.avg] at a
  rw [h.center.second,← a]
  rfl

omit [FiniteDimensional ℝ V] in
theorem LocalError.fit (h : LocalError p D x f u r) (m : Centered p D) (hr : 0 ≤ r)
    {n : ℕ} {s : ℝ} (small : 1000000*(n:ℝ)*r ≤ 1) (accurate : 1000000*(n:ℝ)*r^2 ≤ s) {z : Batch A n → V} {ε : ℝ}
    (coarse : 1000000*ε^2 ≤ n*s)
    (close : ∀ b ∈ (p.batch n).supp, ‖f (product u n b)-z b‖^2 ≤ ε^2) :
    (p.batch n).avg (fun b => ‖acc D n b x-z b‖^2) ≤ n*s/32 := by
  have a := h.total m hr n (by linarith only [small])
  have b := (p.batch n).mono (f := fun b => ‖acc D n b x-z b‖^2)
    (g := fun b => 2*‖discrepancy f u D x n b‖^2 + 2*ε^2) (by
      intro b hb
      let v := f (product u n b)-z b
      let w := discrepancy f u D x n b
      have t : ‖v-w‖^2 ≤ 2*‖v‖^2 + 2*‖w‖^2 := by
        rw [norm_sub_sq_real]
        linarith only [norm_add_sq_real v w,sq_nonneg ‖v+w‖]
      rw [show v-w = acc D n b x-z b by unfold v w discrepancy; abel] at t
      have ht : ‖v‖^2 ≤ ε^2 := close _ hb
      apply t.trans
      unfold w
      linarith only [ht])
  rw [Pool.add,Pool.mul,Pool.const] at b
  have d := mul_le_mul_of_nonneg_right accurate (Nat.cast_nonneg n)
  linarith only [a,b,d,coarse,sq_nonneg ε]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Discard fibres containing less than one part in one hundred million of the average size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}

variable {J : Type} [DecidableEq J] {s : Finset A} {c : Finset J}

theorem choose_fibre {g : A → J} {f : A → ℝ} {u : ℝ} (h : s.Nonempty)
    (into : ∀ i ∈ s, g i ∈ c) (pos : 0 ≤ u)
    (bound : ∀ j ∈ c, (s.filter (fun i => g i = j)).Nonempty →
      (𝔼 i ∈ s with g i = j, f i) ≤ 10)
    (hi : u+1/10000000 < 𝔼 i ∈ s, f i) :
    ∃ j ∈ c, (s.filter (fun i => g i = j)).Nonempty ∧
      s.card ≤ (100000000*c.card)*(s.filter (fun i => g i = j)).card ∧
      u < 𝔼 i ∈ s with g i = j, f i := by
  have hc : 0 < c.card := card_pos.mpr ⟨_,into _ h.choose_spec⟩
  have k : 0 < 100000000*c.card := by positivity
  by_contra! z
  have w := sum_le_sum (s := c) fun j hj => small_fibre_bound pos k (bound j hj) (z j hj)
  rw [sum_fiberwise_of_maps_to into,sum_add_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul,
    ← Nat.cast_sum,card_eq_sum_card_fiberwise into |>.symm,← card_mul_expect] at w
  have r : (c.card:ℝ)*(10*s.card/↑(100000000*c.card)) = s.card*(1/10000000) := by
    push_cast
    have cp : 0 < (c.card:ℝ) := by exact_mod_cast hc
    field_simp
    ring
  rw [r,← mul_add] at w
  exact hi.not_ge (le_of_mul_le_mul_left w (by exact_mod_cast h.card_pos : 0 < (s.card:ℝ)))

theorem gain_fibre {g : A → J} {x : A → V} {z : J → V} {v : V} {L : V →L[ℝ] V}
    {P r : ℝ} (h : s.Nonempty) (into : ∀ i ∈ s, g i ∈ c) (hr : 0 < r) (hp : 0 < P)
    (size : ∀ i ∈ s, ‖x i‖^2 ≤ 4*r)
    (hi : P^2*(‖v‖^2 + r/4000000) + P^2*r/10000000 <
      (Pool.uniform h).avg (fun i => score P v L (x i) (z (g i)))) :
    ∃ a : Finset A, ∃ ha : a.Nonempty, a ⊆ s ∧ s.card ≤ (100000000*c.card)*a.card ∧
      ‖v‖^2+r/4000000 < ‖(Pool.uniform ha).avg x‖^2 := by
  let f := fun i => (P^2*r)⁻¹ * score P v L (x i) (z (g i))
  let u := r⁻¹*(‖v‖^2+r/4000000)
  have hP : 0 < P^2 := by positivity
  have b : ∀ j ∈ c, ∀ h' : (s.filter (fun i => g i = j)).Nonempty,
      (𝔼 i ∈ s with g i = j, f i) ≤ r⁻¹*‖(Pool.uniform h').avg x‖^2 := by
    intro j _ h'
    rw [Finset.expect_congr rfl (g := fun i => (P^2*r)⁻¹ * score P v L (x i) (z j))
      (fun i hi' => by unfold f; rw [(mem_filter.mp hi').2]),← Pool.scalar h',Pool.mul]
    refine (mul_le_mul_of_nonneg_left (fibre_score _ x v (z j) L hp.le)
      (by positivity : 0 ≤ (P^2*r)⁻¹)).trans_eq ?_
    field_simp
  have be : ∀ j ∈ c, (s.filter (fun i => g i = j)).Nonempty →
      (𝔼 i ∈ s with g i = j, f i) ≤ 10 := by
    intro j hj h'
    apply (b _ hj h').trans
    have t := ((Pool.uniform h').size x).trans ((Pool.uniform h').bound
      (fun i hi' => size i (mem_filter.mp hi').1))
    rw [inv_mul_le_iff₀ hr]
    linarith only [t,hr]
  have up : u+1/10000000 < 𝔼 i ∈ s, f i := by
    rw [← Pool.scalar h]
    unfold f u
    rw [Pool.mul,lt_inv_mul_iff₀ (by positivity),mul_add,← mul_assoc,
      mul_assoc (P^2) r r⁻¹,mul_inv_cancel₀ hr.ne',mul_one]
    linarith only [hi]
  obtain ⟨j,hj,h',card,inc⟩ := choose_fibre h into (by unfold u; positivity) be up
  exact ⟨_,h',filter_subset _ _,card,lt_of_mul_lt_mul_left (inc.trans_le (b _ hj h'))
    (by positivity : 0 ≤ r⁻¹)⟩

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The expected linear prediction score records a definite fraction of the variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {r : ℝ} {n : ℕ} {x : B → V} {z : Batch A n → B → V}

def floorScore (P n r : ℝ) (v x : V) :=
  P^2*(‖v‖^2 + 2*⟪v,x-v⟫) + (2*P*n)*(‖x-v‖^2 - r/16) - 1600*n^2*r

theorem Preserves.floor (h : Preserves p T) (v x : V) (z : Batch A n → V)
    {P : ℝ} (hp : 0 ≤ P)
    (size : ‖x-v‖^2 ≤ 16*r) (drift : ‖(p.avg T) (x-v)‖^2 ≤ r/32)
    (fit : (p.batch n).avg (fun b => ‖acc (subtractMean p T) n b x-z b‖^2) ≤ n*r/32) :
    floorScore P n r v x ≤
      (p.batch n).avg (fun b => score P v (acc (subtractMean p T) n b) x (z b)) := by
  have a := (h.center.fourth (x-v) n).trans (mul_le_mul_of_nonneg_left size (by positivity))
  have b := mul_le_mul_of_nonneg_left drift (show 0 ≤ 2*P*n by positivity)
  have c := mul_le_mul_of_nonneg_left fit (show 0 ≤ 2*P by positivity)
  unfold score floorScore
  rw [Pool.sub,Pool.add,Pool.const,Pool.mul,Pool.sub,h.linear]
  linarith only [a,b,c]

omit [FiniteDimensional ℝ V] in
theorem floor_total (q : Pool B) (x : B → V) (hr : 0 < r) (hn : 0 < n)
    (spread : r/8 ≤ q.avg (fun i => ‖x i-q.avg x‖^2)) :
    (80000*(n:ℝ))^2*(‖q.avg x‖^2+r/4000000) + (80000*(n:ℝ))^2*r/10000000 <
      q.avg (fun i => floorScore (80000*n) n r (q.avg x) (x i)) := by
  have e := mul_le_mul_of_nonneg_left spread (show 0 ≤ (n:ℝ)^2 by positivity)
  have b : 0 < (n:ℝ)^2*r := by positivity
  unfold floorScore
  rw [q.sub,q.const,q.add,q.mul,q.add,q.const,q.mul,q.right,q.centered,inner_zero_right,
    q.mul,q.sub,q.const]
  linarith only [b,e]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A common batch has a heavy fibre with a squared mean larger by a fixed multiple of the original squared scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {r : ℝ} {n : ℕ} {x : B → V}

variable {J : Type} {s : Finset B} {c : Finset J}
  {g : Batch A n → B → J} {z : J → V}

structure Records (p : Pool A) (T : A → V →L[ℝ] V) (x : B → V)
    (g : Batch A n → B → J) (z : J → V) (r : ℝ) (c : Finset J) (s : Finset B) : Prop where
  iso : Preserves p T
  pos : 0 < r
  small : 2048*r ≤ 1
  steps : 0 < n
  size : ∀ i ∈ s, ‖x i‖^2 ≤ 4*r
  drift : ∀ i ∈ s, ‖(p.avg T) (x i)‖^2 ≤ r/128
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < ‖x i-x j‖^2
  fit : ∀ i ∈ s, (p.batch n).avg
    (fun b => ‖acc (subtractMean p T) n b (x i)-z (g b i)‖^2) ≤ n*r/32
  code : ∀ b ∈ (p.batch n).supp, ∀ i ∈ s, g b i ∈ c

omit [FiniteDimensional ℝ V] in
theorem Records.restrict (h : Records p T x g z r c s) {a : Finset B} (ha : a ⊆ s) :
    Records p T x g z r c a where
  iso := h.iso
  pos := h.pos
  small := h.small
  steps := h.steps
  size _ hi := h.size _ (ha hi)
  drift _ hi := h.drift _ (ha hi)
  sep _ hi _ hj := h.sep _ (ha hi) _ (ha hj)
  fit _ hi := h.fit _ (ha hi)
  code _ hb _ hi := h.code _ hb _ (ha hi)

theorem Records.step (h : Records p T x g z r c s) (hs : s.Nonempty) (many : 3 ≤ s.card) :
    ∃ a : Finset B, ∃ ha : a.Nonempty, a ⊆ s ∧ s.card ≤ (100000000*c.card)*a.card ∧
      ‖(Pool.uniform hs).avg x‖^2+r/4000000 < ‖(Pool.uniform ha).avg x‖^2 := by
  classical
  let q := Pool.uniform hs
  let P := 80000*(n:ℝ)
  have hn := h.steps
  have hp : 0 < P := by unfold P; positivity
  let F := fun b i => score P (q.avg x) (acc (subtractMean p T) n b) (x i) (z (g b i))
  have bound : ∀ i ∈ q.supp, floorScore P n r (q.avg x) (x i) ≤
      (p.batch n).avg (fun b => F b i) := by
    intro i hi
    apply h.iso.floor _ _ _ hp.le _ _ (h.fit _ hi)
    · have a := q.sub_size x h.size hi
      linarith only [a]
    · have a := q.sub_size (fun j => (p.avg T) (x j)) h.drift hi
      rw [map_sub]
      have b : q.avg (fun j => (p.avg T) (x j)) = (p.avg T) (q.avg x) :=
        q.lin (p.avg T).toLinearMap x
      rw [b] at a
      linarith only [a]
  have total := (floor_total q x h.pos hn (Pool.spread hs many h.pos h.sep)).trans_le (q.mono bound)
  rw [← (p.batch n).swap q F] at total
  obtain ⟨b,hb,good⟩ := (p.batch n).witness total
  exact gain_fibre (L := acc (subtractMean p T) n b) (z := z) (v := q.avg x)
    hs (h.code _ hb) h.pos hp h.size good

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Iteration on subsets only. Each use of the recording maps has exactly the same length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}
variable {r : ℝ} {n : ℕ} {x : B → V}

variable {J : Type} {s : Finset B} {c : Finset J}
  {g : Batch A n → B → J} {z : J → V}

theorem Records.iterate (h : Records p T x g z r c s) (hc : c.Nonempty) (hs : s.Nonempty)
    (k : ℕ) (many : 3*(100000000*c.card)^k ≤ s.card) :
    ‖(Pool.uniform hs).avg x‖^2 + k*(r/4000000) ≤ 4*r := by
  induction k generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ((Pool.uniform hs).size x).trans ((Pool.uniform hs).bound h.size)
  | succ k ih =>
    have cp := hc.card_pos
    have pos : 0 < 100000000*c.card := by positivity
    have three : 3 ≤ s.card := (Nat.le_mul_of_pos_right _ (pow_pos pos (k+1))).trans many
    obtain ⟨a,ha,sub,card,hi⟩ := h.step hs three
    have b : 3*(100000000*c.card)^k ≤ a.card := by
      apply le_of_mul_le_mul_left _ pos
      rw [mul_comm _ (3*_ ),mul_assoc,← pow_succ]
      exact many.trans card
    have u := ih (h.restrict sub) ha b
    rw [Nat.cast_succ]
    linarith only [u,hi]

theorem Records.count (h : Records p T x g z r c s) (hc : c.Nonempty) :
    s.card < 3*(100000000*c.card)^16000001 := by
  by_contra! many
  have cp := hc.card_pos
  have hs := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) many)
  have b := h.iterate hc hs 16000001 many
  norm_num at b
  linarith only [sq_nonneg ‖(Pool.uniform hs).avg x‖,h.pos,b]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A fair sign symmetrizes the drift of an independent random conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

def lawPool (law : Law E) : Pool (Mark E) := ⟨law.atoms,law.mass,law.pos,law.total⟩

def fair : Pool Bool where
  supp := univ
  weight _ := 1/2
  pos _ _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

def sample (law : Law E) := (lawPool law).pair fair

abbrev Draw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Mark E × Bool

theorem fair_avg {V : Type} [AddCommGroup V] [Module ℝ V] (f : Bool → V) :
    fair.avg f = (1/2:ℝ) • (f true + f false) := by
  simp only [Pool.avg,fair,Fintype.sum_bool,smul_add]

def flip (a : Draw E) (X : Rot E) := if a.2 then X⁻¹ else X

def signed (X : Rot E) (a : Draw E) := a.1.2 * flip a X * a.1.2⁻¹

def action (a : Draw E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  op (adRot a.1.2 * (if a.2 then commIsometry ℝ E E else 1))

def vector (X : Rot E) := point X - point 1

theorem action_iso (law : Law E) : Preserves (sample law) (action (E := E)) := by
  intro a _ v
  exact (adRot a.1.2 * (if a.2 then commIsometry ℝ E E else 1)).norm_map v

theorem swap_point (X : Rot E) :
    commIsometry ℝ E E (point X) = point X⁻¹ := by
  unfold point frame
  rw [map_smul]
  congr 1
  apply mat_injective
  rw [mat_swap,mat_vec,mat_vec,adj_op_inv]

theorem action_point (X : Rot E) (a : Draw E) : action a (point X) = point (signed X a) := by
  unfold action signed flip
  split
  · change adRot a.1.2 (commIsometry ℝ E E (point X)) = _
    rw [swap_point,point,ad_word]
    rfl
  · change adRot a.1.2 (point X) = _
    rw [point,ad_word]
    rfl

theorem action_vector (X : Rot E) (a : Draw E) : action a (vector X) = vector (signed X a) := by
  rw [vector,map_sub,action_point,action_point,show signed 1 a = 1 by simp [signed,flip]]
  rfl

theorem vector_sub (X Y : Rot E) : ‖vector X-vector Y‖ = separation X Y := by
  rw [vector,vector,sub_sub_sub_cancel_right]
  rfl

theorem vector_eq (X : Rot E) : vector X = frame (op X-1) := by
  rw [frame_sub,vector,point,point,map_one]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The displacement of a rotation has identical left and right squared moduli. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

def defect (X : Rot E) := (op X-1)*adjoint (op X-1)

theorem defect_expand (X : Rot E) :
    defect X = -((op X-1)+(op X⁻¹-1)) := by
  rw [defect,map_sub,adj_op_inv,adjoint_one,sub_mul,mul_sub,← map_mul op,
    mul_inv_cancel,map_one,mul_one,one_mul]
  abel

theorem defect_inv (X : Rot E) : defect X⁻¹ = defect X := by
  rw [defect_expand,defect_expand,inv_inv,add_comm]

theorem defect_symm (X : Rot E) : adjoint (defect X) = defect X := by
  rw [defect,transpose_mul,adjoint_adjoint]

theorem defect_right (X : Rot E) : adjoint (op X-1)*(op X-1) = defect X := by
  conv => rhs; rw [← defect_inv,defect]
  simp only [map_sub,adj_op_inv,adjoint_one,inv_inv]

theorem defect_trace (X : Rot E) : tau (defect X) = ‖vector X‖^2 := by
  rw [vector_eq,frame_square,defect_right]

theorem defect_bound (X : Rot E) : ‖defect X‖ ≤ 4 := by
  have b : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  have c : ‖op X-1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [norm_op X,b])
  rw [defect]
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map,← sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) c 2).trans (by norm_num)

theorem defect_action (U X : Rot E) : defect (U*X*U⁻¹) = spun (defect X) U := by
  rw [defect_expand,defect_expand,spun,adj_op_inv,mul_inv_rev,mul_inv_rev,inv_inv,
    ← mul_assoc]
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_neg,neg_mul,mul_one,
    ← map_mul op,mul_inv_cancel,map_one]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Scaling the symmetric first moment test to unnormalized squared displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

def Mixes (law : Law E) (r : ℝ) : Prop :=
  ∀ B M : E →L[ℝ] E, ‖B‖ ≤ 4 → ‖M‖ ≤ 4 → adjoint M = M →
    law.mean (fun U => tau (B*spun M U)) ≤ tau B * tau M + 16*r^2

omit [FiniteDimensional ℝ E] in
theorem quarter (h : ‖B‖ ≤ 4) : ‖(1/4:ℝ) • B‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [h]

theorem scaled_mean (law : Law E) (B M : E →L[ℝ] E) :
    law.mean (fun U => tau (((1/4:ℝ) • B)*spun ((1/4:ℝ) • M) U)) =
      (1/4:ℝ)*((1/4:ℝ)*law.mean (fun U => tau (B*spun M U))) := by
  simp only [spun,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,law.factor]

variable {t i h q : ℕ} {big : 6000001 ≤ t} {Q : Submodule ℝ E}
  {A : Type} [Finite A] [DecidableEq (Rot E)] {s : Finset A} {R : A → Rot E}
  {J K : E →L[ℝ] E}

theorem mixes_of_design (p : Ready big i h s R J K) (d : Design law Q q t i h s R J K)
    (tiny : 64*(dR Q+1)*(dR E)⁻¹ ≤ r^2) : Mixes law r := by
  let := Ready.nontrivial p
  intro B M b m s
  have a : adjoint ((1/4:ℝ) • M) = (1/4:ℝ) • M := by
    rw [map_smulₛₗ,conj_trivial,s]
  have e := (le_abs_self _).trans ((d.linear p (quarter m) a (quarter b)).trans tiny)
  rw [scaled_mean,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  linarith only [e]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! For signed mixing only a single squared displacement is tested at a time. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]

def StepMix (law : Law E) (r : ℝ) (X : Rot E) :=
  ∀ Y : Rot E, law.mean (fun U => tau (defect Y*spun (defect X) U)) ≤
    4*r*‖vector Y‖^2+16*r^2

theorem Mixes.step (h : Mixes law r) (size : ‖vector X‖^2 ≤ 4*r) : StepMix law r X := by
  intro Y
  have a := h _ _ (defect_bound Y) (defect_bound X) (defect_symm X)
  rw [defect_trace,defect_trace] at a
  exact a.trans (by linarith only [mul_le_mul_of_nonneg_left size (sq_nonneg ‖vector Y‖)])

theorem StepMix.cross (h : StepMix law r X) (U : Rot E) :
    (lawPool law).avg (fun a =>
      ⟪frame (spun (defect X) U),frame (spun (defect X) a.2)⟫) ≤
        4*r*‖vector X‖^2+16*r^2 := by
  have a := h (U*X*U⁻¹)
  rw [← defect_trace,defect_action,spun_tau,defect_trace] at a
  simp only [frame_inner,spun_symm (defect_symm X)]
  exact a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! One short rotation bounds both a projected cross term and the loss on the exceptional columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

def exceptionalRatio (P : Submodule ℝ E) := (dR P + 1)*(dR E)⁻¹

omit [DecidableEq (Rot E)] in
theorem ray_ratio (P : Submodule ℝ E) :
    ‖frame P.starProjection‖^2 ≤ exceptionalRatio P :=
  (ray_frame_cut P).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (inv_nonneg.mpr (dR_nonneg E)))

omit [DecidableEq (Rot E)] in
theorem ray_design_error [Nontrivial E] (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (P : Submodule ℝ E) :
    dR E * (tower t 480810)⁻¹ ≤ exceptionalRatio P := by
  have p := dR_pos (E := E)
  have v : dR E*dR E ≤ tower t 480810 := by
    refine le_trans ?_ (polynomial_le_tower (k := 6000002) big (by decide) _ (by decide))
    have e := Nat.mul_le_mul dim dim
    rw [← pow_add] at e
    unfold dR
    exact_mod_cast e
  unfold exceptionalRatio
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) p]
  exact v.trans (le_mul_of_one_le_left (tower_pos _ _).le (le_add_of_nonneg_left (dR_nonneg _)))

theorem ray_capacity (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K) :
    8*finrank ℝ Q + 8 ≤ finrank ℝ E := by
  have tp : 0 < t := by omega
  have z := split_power big p.rank (by omega : (splitSize t (finrank ℝ E))+1 ≤ (splitSize t (finrank ℝ E))+2047)
  rw [pow_succ'] at z
  have lo : 1 ≤ t^(splitSize t (finrank ℝ E)) := Nat.one_le_pow _ _ tp
  have a := (Nat.mul_le_mul_right (t^(splitSize t (finrank ℝ E))) (show 16 ≤ t by omega)).trans z
  have r := d.rank
  omega

theorem ray_middle (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (eq : P = forbidden J K Q) (n : ‖B‖ ≤ 1) (u : ∀ x, adjoint B x ∈ Pᗮ) :
    ∃ V ∈ (relatives S R)^(2*q), ‖frame (B*op V*adjoint B)‖^2 +
      ‖frame (P.starProjection*op V*adjoint B)‖^2 ≤
      4*‖frame B‖^2*(‖frame B‖^2 + exceptionalRatio P) := by
  let := Ready.nontrivial p
  subst P
  let P := forbidden J K Q
  have f := ray_operator big d.moments p.units (ray_capacity p d) n u
  have g := ray_operator big d.moments p.units (ray_capacity p d) P.starProjection_norm_le u
  have m := add_le_add f g
  rw [← Law.mean_add,ray_frame_adjoint] at m
  have b := ray_ratio P
  have r := ray_design_error big p.dim P
  obtain ⟨x,hx,v⟩ := atom_witness m
  refine ⟨x.2⁻¹,word_inv (relatives_inv _ _) (atom_word p d hx),v.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg ‖frame B‖),
    mul_le_mul_of_nonneg_left r (sq_nonneg ‖frame B‖),
    mul_nonneg (sq_nonneg ‖frame B‖) (sq_nonneg ‖frame B‖)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Energy of the conditional mean on the complement of an exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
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

def rayMean (P : Submodule ℝ E) (a : Finset (Rot E)) := rotMean a * Pᗮ.starProjection

def rayScore (P : Submodule ℝ E) (a : Finset (Rot E)) := ‖frame (rayMean P a)‖^2

theorem rayMean_small (P : Submodule ℝ E) (h : a.Nonempty) : ‖rayMean P a‖ ≤ 1 :=
  mul_small (small_rotMean h) Pᗮ.starProjection_norm_le

theorem rayMean_image (P : Submodule ℝ E) (a : Finset (Rot E)) (x : E) :
    adjoint (rayMean P a) x ∈ Pᗮ := by
  rw [rayMean,transpose_mul,proj_adj]
  exact Pᗮ.starProjection_apply_mem _

theorem ray_frame_left (p : ‖B‖ ≤ 1) (C : E →L[ℝ] E) :
    ‖frame (B*C)‖^2 ≤ ‖frame C‖^2 := by
  rw [frame,norm_smul,mul_pow,frame,norm_smul,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let b := stdOrthonormalBasis ℝ E
  rw [vec_norm b,vec_norm b]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  exact (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) p)

theorem ray_frame_right (p : ‖B‖ ≤ 1) (C : E →L[ℝ] E) :
    ‖frame (C*B)‖^2 ≤ ‖frame C‖^2 := by
  rw [← ray_frame_adjoint (C*B),transpose_mul,← ray_frame_adjoint C]
  exact ray_frame_left ((adjoint.norm_map _).le.trans p) _

theorem ray_project (P : Submodule ℝ E) (D M : E →L[ℝ] E) :
    ⟪frame D,frame (M*P.starProjection)⟫ = ⟪frame (D*P.starProjection),frame M⟫ := by
  rw [frame_inner,frame_inner,transpose_mul,proj_adj,← mul_assoc,tau_comm,← mul_assoc]

theorem ray_dot_split (P : Submodule ℝ E) (D M : E →L[ℝ] E) :
    ⟪frame D,frame M⟫ = ⟪frame (D*P.starProjection),frame M⟫ +
      ⟪frame (D*Pᗮ.starProjection),frame M⟫ := by
  rw [show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,mul_sub,mul_one,frame_sub,inner_sub_left]
  ring

theorem ray_score_split (P : Submodule ℝ E) (D : E →L[ℝ] E) :
    ‖frame D‖^2 = ‖frame (D*P.starProjection)‖^2 + ‖frame (D*Pᗮ.starProjection)‖^2 := by
  have eq (W : Submodule ℝ E) :
      ⟪frame (D*W.starProjection),frame D⟫ = ‖frame (D*W.starProjection)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,ray_project W _ D,mul_assoc]
    have f : W.starProjection * W.starProjection = W.starProjection := by
      ext x
      exact starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)
    rw [f]
  rw [← real_inner_self_eq_norm_sq (frame D),ray_dot_split P D D,eq P,eq Pᗮ]

theorem ray_score_le (P : Submodule ℝ E) (a : Finset (Rot E)) : rayScore P a ≤ meanScore a :=
  ray_frame_right Pᗮ.starProjection_norm_le _

theorem ray_score_cost (P : Submodule ℝ E) (h : a.Nonempty) :
    meanScore a ≤ rayScore P a + exceptionalRatio P := by
  rw [meanScore,ray_score_split P,add_comm]
  exact add_le_add le_rfl ((ray_frame_left (small_rotMean h) _).trans (ray_ratio P))

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
