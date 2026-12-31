/- Growth project. Bootstrapping a bound on squared means from the projected traces and orders.
   Apache-2.0. -/
module
public import PowerGap.BeyondOrders
public import PowerGap.BeyondAmplification
public import PowerGap.UniformScreen
public import PowerGap.UniformAscent
public import PowerGap.UniformBasis

@[expose] public noncomputable section
namespace Growth.CapGrowth
open Real LabelCaps LogCosts OrderWindow
set_option maxHeartbeats 720000
variable {t H a b c u x y z g r : ℝ} {k n : ℕ}
def pay (t g b : ℝ) := scale t (g-10)*b^2

theorem upper (ht : 1000000000000 ≤ t) (hx : scale t x ≤ b) (hc : c ≤ 1000000000000)
    (lt : y+1 ≤ x) : c*scale t y < b :=
  (enlarge ht hc lt).trans_le hx

theorem lower (ht : 1000000000000 ≤ t) (ha : scale t a ≤ b) (hc : c ≤ 1000000000000)
    (gap : x+1 ≤ g-10+2*a) : c*scale t x < pay t g b := by
  have b2 := pow_le_pow_left₀ (scale_pos ..).le ha 2
  rw [scale_mul] at b2
  unfold pay
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left b2 (scale_pos ..).le)
  rw [←scale_add]
  exact enlarge ht hc (by push_cast;linarith only [gap])

theorem above (ht : 1000000000000 ≤ t) (ha : scale t a ≤ b) (gap : x+1 ≤ g-10+2*a) :
    scale t x < pay t g b := by
  simpa only [one_mul] using lower ht ha (by norm_num : (1:ℝ) ≤ 1000000000000) gap

theorem kick (ht : 1000000000000 ≤ t) (lo : scale t x ≤ a)
    (large : a/8 ≤ b) (slack : 1001 ≤ g-10+x) :
    scale t 1000*a ≤ pay t g b := by
  have ap := (scale_pos ..).trans_le lo
  have e := pow_le_pow_left₀ (show 0 ≤ a/8 by positivity) large 2
  have f : 64*scale t 1000 < scale t (g-10)*a := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left lo (scale_pos ..).le)
    rw [←scale_add]
    exact enlarge ht (by norm_num) (by linarith only [slack])
  unfold pay
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (scale_pos ..).le)
  rw [div_pow]
  linarith only [mul_lt_mul_of_pos_right f ap]

theorem thick (ht : 1000000000000 ≤ t) (lo : scale t x ≤ a)
    (high : -1001000 ≤ x) (large : a/8 ≤ b) : scale t (-4000000) ≤ b := by
  have e := upper ht lo (by norm_num : (8:ℝ) ≤ 1000000000000)
    (by linarith only [high] : (-4000000:ℝ)+1 ≤ x)
  linarith only [e,large]
end Growth.CapGrowth
end
@[expose] public noncomputable section
namespace Growth.CapGrowth
open Real LabelCaps LogCosts OrderWindow
set_option maxHeartbeats 720000
variable {t H a b c u x y z g r : ℝ} {k n : ℕ}
theorem push (ht : 1000000000000 ≤ t) (hi : scale t x ≤ b) (gap : -1000000 ≤ x) :
    scale t (-4000000) ≤ b^2/2 := by
  have e := pow_le_pow_left₀ (scale_pos ..).le hi 2
  rw [scale_mul] at e
  have f := enlarge ht (by norm_num : (2:ℝ) ≤ 1000000000000)
    (by push_cast;linarith only [gap] : (-4000000:ℝ)+1 ≤ x*(2:ℕ))
  linarith only [e,f]

theorem kick_spread (ht : 1000000000000 ≤ t) (hi : scale t (-170000) ≤ b)
    (large : a/8 ≤ b) :
    scale t 1000*a ≤ pay t 590000 (b^2/2) := by
  have bp := (scale_pos ..).trans_le hi
  have e := pow_le_pow_left₀ (scale_pos ..).le hi 3
  rw [scale_mul] at e
  have f : 32*scale t 1000 < scale t (590000-10)*b^3 := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left e (scale_pos ..).le)
    rw [←scale_add]
    exact enlarge ht (by norm_num) (by norm_num)
  have v := mul_le_mul_of_nonneg_left large (scale_pos t 1000).le
  unfold pay
  have g := mul_lt_mul_of_pos_right f bp
  rw [show scale t (590000-10)*(b^2/2)^2=scale t (590000-10)*b^3*b/4 by ring]
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ g.le
  convert mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 32) using 1 <;> ring

theorem gain_spread (ht : 1000000000000 ≤ t) (hi : scale t (-270000) ≤ b) :
    scale t (-540000) < pay t 590000 (b^2/2) := by
  have z : 4*scale t (-540000) < pay t 590000 (b^2) := by
    have e := pow_le_pow_left₀ (scale_pos ..).le hi 2
    rw [scale_mul] at e
    exact lower ht e (by norm_num) (by norm_num)
  unfold pay at *
  rw [show scale t (590000-10)*(b^2/2)^2=scale t (590000-10)*(b^2)^2/4 by ring]
  rw [lt_div_iff₀ (by norm_num),mul_comm];exact z

theorem gain_power (ht : 1000000000000 ≤ t) (hi : scale t (-(260000+2*x/3)) ≤ b) :
    scale t (-540000) < pay t (4*x/3-1000) b :=
  above ht hi (by linarith)

theorem gain_high (ht : 1000000000000 ≤ t) (hi : scale t (-223000) ≤ b) :
    1 < pay t 450000 b := by
  have e := above ht hi (by norm_num : (0:ℝ)+1 ≤ 450000-10+2*(-223000))
  simpa only [scale,zero_mul,exp_zero] using e

theorem gain_top (ht : 1000000000000 ≤ t) (hi : scale t (-996500) ≤ b) :
    scale t (-997000) < pay t 999100 b :=
  above ht hi (by norm_num)
end Growth.CapGrowth
end
@[expose] public noncomputable section
namespace Growth.CapGrowth
open Real LabelCaps LogCosts OrderWindow
set_option maxHeartbeats 720000
variable {t H a b c u x y z g r : ℝ} {k n : ℕ}
theorem iteration (ht : 1000000000000 ≤ t) (hx : x ≤ 997000)
    (P : ℕ → ℝ → Prop) (bounded : ∀ i a, P i a → a ≤ 1)
    (step : ∀ i : ℕ, i ≤ 4500 → ∀ a, P i a → scale t (-x) ≤ a →
      ∃ b, P (i+4) b ∧ scale t 1000*a ≤ b)
    (small : n ≤ 100) (start : P n a) : a < scale t (-x) := by
  by_contra! bad
  have hp := OrderWindow.positive ht
  have run (k : ℕ) (lim : k ≤ 1000) :
      ∃ b, P (n+4*k) b ∧ scale t (1000*k-x) ≤ b := by
    induction k with
    | zero => exact ⟨_,by simpa using start,by simpa using bad⟩
    | succ k ih =>
      obtain ⟨b,p,z⟩ := ih (by omega)
      obtain ⟨c,q,g⟩ := step _ (by omega) b p
        ((scale_mono hp.le (by linarith only [Nat.cast_nonneg (α:=ℝ) k])).trans z)
      refine ⟨c,by rwa [show n+4*(k+1)=n+4*k+4 by omega],?_⟩
      rw [Nat.cast_succ,show 1000*((k:ℝ)+1)-x=1000+(1000*k-x) by ring,scale_add]
      exact (mul_le_mul_of_nonneg_left z (scale_pos ..).le).trans g
  obtain ⟨b,p,v⟩ := run 1000 le_rfl
  have high := (v.trans (bounded _ _ p))
  rw [scale,exp_le_one_iff] at high
  have c : 0 < 1000*((1000:ℕ):ℝ)-x := by push_cast;linarith only [hx]
  exact (mul_pos c hp).not_ge high
end Growth.CapGrowth
end
@[expose] public noncomputable section
namespace Growth.TraceInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
def stride (t : ℝ) := ⌈scale t 2000000⌉₊
def length (n : ℕ) (t : ℝ) (i : ℕ) := stride t^i * n

theorem step_big (h : Clock t) : 100 ≤ stride t := by
  have s : (100:ℝ) ≤ stride t :=
    (le_trans (by linarith [OrderWindow.wide h.high (a:=2000000) (by norm_num)] :
      (100:ℝ) ≤ scale t 2000000) (Nat.le_ceil _))
  exact_mod_cast s

theorem covers (h : Clock t) (hx : x ≤ 750000) : Steps t x ≤ stride t := by
  have u : (Steps t x:ℝ) ≤ scale t x := Nat.floor_le (scale_pos ..).le
  exact_mod_cast (show (Steps t x:ℝ) ≤ stride t from u.trans
    ((scale_mono (OrderWindow.positive h.high).le (by linarith : x ≤ 2000000)).trans (Nat.le_ceil _)))

theorem square (h : Clock t) : mid t ^ 2 ≤ stride t := by
  have u : (mid t:ℝ) ≤ scale t 445000 := Nat.floor_le (scale_pos ..).le
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) u 2
  rw [scale_mul] at v
  exact_mod_cast (show (mid t:ℝ)^2 ≤ stride t from v.trans
    ((scale_mono (OrderWindow.positive h.high).le
      (by norm_num : (445000:ℝ)*(2:ℕ) ≤ 2000000)).trans (Nat.le_ceil _)))

theorem longer (h : Clock t) (le : i ≤ k) :
    length n t i ≤ length n t k :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := step_big h;omega) le)

theorem initial (h : Clock t) (np : 0 < n) : 0 < length n t i :=
  Nat.mul_pos (pow_pos (by have := step_big h;omega) _) np

theorem starts (h : Clock t) : n ≤ length n t i := by
  simpa [length] using longer (n:=n) h (Nat.zero_le i)

theorem step (h : Clock t) : 100*length n t i ≤ length n t (i+1) := by
  unfold length
  rw [pow_succ',mul_assoc]
  exact Nat.mul_le_mul_right _ (step_big h)

theorem ten (h : Clock t) : 10*n ≤ length n t 1 := by
  simpa [length] using (Nat.mul_le_mul_right n (le_trans (by decide : 10 ≤ 100) (step_big h)))

theorem length_pow (a : Length L) (z : Λ) (k : ℕ) : L (z^k) ≤ k*L z := by
  induction k with
  | zero => simp [a.one]
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (a.mul ..).trans (by omega)

theorem repetition (a : Length L) (l : L z ≤ length n t i) (k : ℕ) (small : k ≤ stride t) :
    L (z^k) ≤ length n t (i+1) := by
  refine (length_pow a z k).trans ((Nat.mul_le_mul small l).trans ?_)
  unfold length
  rw [pow_succ',mul_assoc]

theorem pair (h : Clock t) (a : Length L) {z' : Λ}
    (l : L z ≤ length n t i) (l' : L z' ≤ length n t i) :
    L (z⁻¹*z') ≤ length n t (i+1) := by
  have e := a.mul z⁻¹ z'
  rw [a.inv] at e
  have := step (n:=n) (i:=i) h
  omega
end Growth.TraceInput
end
@[expose] public noncomputable section
namespace Growth.TraceInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
def score (P : Submodule ℝ E) (A : Λ →* Rot E) (z : Λ) := mark P (A z)
def quiet (P : Submodule ℝ E) (A : Λ →* Rot E) (t : ℝ) (z : Λ) (j : ℝ) :=
  Clean (fun i => score P A (z^i)) (Steps t j)

structure Section (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E)
    (S : Finset (Rot E)) (w : Rot E → Λ) (R : ℕ) : Prop where
  realize : ∀ U ∈ S, A (w U) = U
  short : ∀ U ∈ S, L (w U) ≤ R
  inject : Set.InjOn (π ∘ w) ↑S

def Paid (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (n : ℕ) (t H : ℝ) (i : ℕ) (a : ℝ) :=
  ∃ S : Finset (Rot E), ∃ w : Rot E → Λ, Section L π A S w (length n t i) ∧
    exp (H/2) ≤ (S.card:ℝ) ∧ level P S = a

structure Input (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (light : Λ → ℝ → Prop) (n : ℕ) (t H : ℝ) : Prop where
  clock : Clock t
  size : OrderWindow.Size t (finrank ℝ E)
  lower : scale t 3999999 ≤ H
  mass : 1/2 ≤ tau P.starProjection
  law : Length L
  pos : 0 < n
  id : ∀ z, L z ≤ length n t 5000 → π z = 1 → ‖op (A z)-1‖ ≤ precision t
  thin : ∀ z, L z ≤ length n t 5000 → π z ≠ 1 →
    |tau (op (A z))| ≤ 1/100 ∧ |score P A z| ≤ 1/50
  test : ∀ z, L z ≤ length n t 5000 → ∀ j : ℝ, 250000 ≤ j → j ≤ 750000 →
    quiet P A t z j → light z j
  spread : ∀ z, L z ≤ length n t 5000 → Free (π z) 2 →
    scale t (-1000000) ≤ |score P A z| →
    ∃ y, L y ≤ 2*L z+4 ∧ light y 445000 ∧ |score P A z|^2/2 ≤ |score P A y|
  boost : ∀ z, L z ≤ length n t 5000 → ∀ j : ℝ, 250000 ≤ j → j ≤ 750000 →
    light z j → ∀ g : ℝ, 0 ≤ g → g ≤ 999150 → g ≤ 4*j/3-300 →
    ∀ b : ℝ, scale t (-4000000) ≤ b → b ≤ |score P A z| →
    ∃ S : Finset (Rot E), ∃ w : Rot E → Λ, Section L π A S w (L z+2*n) ∧
      exp (H/2) ≤ (S.card:ℝ) ∧ CapGrowth.pay t g b ≤ level P S
end Growth.TraceInput
end
@[expose] public noncomputable section
namespace Growth.TraceInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem Section.restrict (c : Section L π A S w r) (sub : F ⊆ S) :
    Section L π A F w r :=
  ⟨fun X h => c.realize X (sub h),fun X h => c.short X (sub h),c.inject.mono sub⟩

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem Section.mono (c : Section L π A S w r) (le : r ≤ m) :
    Section L π A S w m :=
  ⟨c.realize,fun X h => (c.short X h).trans le,c.inject⟩

omit [Nontrivial E] in
theorem Paid.mono (h : Clock t) (c : Paid L π A P n t H i a) (le : i ≤ k) :
    Paid L π A P n t H k a := by
  obtain ⟨F,w,z,e,r⟩ := c
  exact ⟨F,w,z.mono (longer h le),e,r⟩

omit [Nontrivial E] in
theorem Paid.upper (c : Paid L π A P n t H i a) : a ≤ 1 := by
  obtain ⟨F,w,z,e,rfl⟩ := c
  exact level_le _ (card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans_le e)))

omit [Nontrivial E] in
theorem unit (P : Submodule ℝ E) (A : Λ →* Rot E) (z : Λ) :
    |score P A z| ≤ 1 := by
  unfold score mark
  exact (tau_bound _).trans ((norm_mul_le ..).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (norm_op _)).trans P.starProjection_norm_le))

omit [Nontrivial E] in
theorem Input.long (s : Input L π A P light n t H) (l : L z ≤ length n t i) (le : i ≤ 5000) :
    L z ≤ length n t 5000 := l.trans (longer s.clock le)

omit [Nontrivial E] in
theorem Input.earn (s : Input L π A P light n t H) (l : L z ≤ length n t i) (le : i ≤ 5000)
    (lo : 250000 ≤ j) (hi : j ≤ 750000) (c : light z j)
    (x₀ : 0 ≤ x) (x₁ : x ≤ 999150) (x₂ : x ≤ 4*j/3-300)
    (good : scale t (-4000000) ≤ b) (up : b ≤ |score P A z|) :
    ∃ a, Paid L π A P n t H (i+1) a ∧ CapGrowth.pay t x b ≤ a := by
  obtain ⟨S,w,f,k,v⟩ := s.boost z (s.long l le) j lo hi c x x₀ x₁ x₂ b good up
  have b := step (n:=n) (i:=i) s.clock
  have d := starts (i:=i) (n:=n) s.clock
  exact ⟨_,⟨S,w,f.mono (by omega),k,rfl⟩,v⟩
end Growth.TraceInput
end
@[expose] public noncomputable section
namespace Growth.TraceInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
omit [Nontrivial E] in
theorem Input.rule (s : Input L π A P light n t H)
    (u : Section L π A S w (length n t i)) (l : i ≤ 4900) (short : k ≤ stride t) :
    Works S (π ∘ w) _root_.id k t := by
  intro U p V r _ j _ cap
  have c := pair s.clock s.law (u.short U p) (u.short V r)
  have x := s.long (repetition s.law c j (cap.trans short)) (by omega)
  have e : A ((w U)⁻¹*w V) = U⁻¹*V := by rw [map_mul,map_inv,u.realize U p,u.realize V r]
  have y : π (((w U)⁻¹*w V)^j) = (((π ∘ w) U)⁻¹*(π ∘ w) V)^j := by simp
  constructor
  · intro h
    simpa only [map_pow,e,id_eq] using s.id _ x (y.trans h)
  · intro h
    simpa only [map_pow,e,id_eq] using (s.thin _ x (fun d => h (y.symm.trans d))).1

omit [Nontrivial E] in
theorem at_pair (u : Section L π A S w r) {X Y : Rot E} (hx : X ∈ S) (hy : Y ∈ S) :
    score P A ((w X)⁻¹*w Y) = tau (P.starProjection*op (X⁻¹*Y)) := by
  rw [score,mark,map_mul A,map_inv A,u.realize X hx,u.realize Y hy]

theorem Input.medium (s : Input L π A P light n t H)
    (c : Paid L π A P n t H i a) (l : i ≤ 4900) (v : scale t (-540000) ≤ a) :
    ∃ z, L z ≤ length n t (i+1) ∧ Free (π z) (mid t) ∧ a/8 ≤ |score P A z| := by
  obtain ⟨S,w,u,d,rfl⟩ := c
  have sh : mid t ≤ stride t := covers (x:=445000) s.clock (by norm_num)
  obtain ⟨X,hx,Y,hy,_,f,b⟩ :=
    MeanSelection.medium s.size s.mass s.lower d v (s.rule u l sh) u.inject
  exact ⟨_,pair s.clock s.law (u.short X hx) (u.short Y hy),
    by simpa only [map_mul π,map_inv π,Function.comp_apply] using f,
    by rwa [at_pair u hx hy]⟩
end Growth.TraceInput
end
@[expose] public noncomputable section
namespace Growth.PrimaryCap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open TraceInput
omit [Nontrivial E] in
theorem by_spread (s : Input L π A P light n t H) (l : L z ≤ length n t i)
    (room : i ≤ 4900) (f : Free (π z) 2) (big : scale t (-1000000) ≤ |score P A z|) :
    ∃ a, Paid L π A P n t H (i+2) a ∧ CapGrowth.pay t 590000 (|score P A z|^2/2) ≤ a := by
  obtain ⟨y,e,lgt,b⟩ := s.spread _ (s.long l (by omega)) f big
  have h : L y ≤ length n t (i+1) := by
    have v := step (n:=n) (i:=i) s.clock
    have d := initial (i:=i) s.clock s.pos
    omega
  exact s.earn h (by omega) (by norm_num) (by norm_num) lgt
    (by norm_num) (by norm_num) (by norm_num) (CapGrowth.push s.clock.high big le_rfl) b

omit [Nontrivial E] in
theorem from_light (s : Input L π A P light n t H) (l : L z ≤ length n t i)
    (room : i ≤ 4900) (c : quiet P A t z 445000)
    (lo : scale t (-540000) ≤ a) (large : a/8 ≤ |score P A z|) :
    ∃ b, Paid L π A P n t H (i+3) b ∧ scale t 1000*a ≤ b := by
  have e := s.test z (s.long l (by omega)) 445000 (by norm_num) (by norm_num) c
  have thick := CapGrowth.thick s.clock.high lo (by norm_num) large
  obtain ⟨b,p,g⟩ := s.earn (x:=590000) l (by omega) (by norm_num) (by norm_num)
    e (by norm_num) (by norm_num) (by norm_num : (590000:ℝ) ≤ 4*445000/3-300) thick le_rfl
  exact ⟨b,p.mono s.clock (by omega),(CapGrowth.kick s.clock.high lo large (by norm_num)).trans g⟩

omit [Nontrivial E] in
theorem from_power (s : Input L π A P light n t H) (l : L z ≤ length n t i)
    (room : i ≤ 4800) (kcap : k ≤ mid t^2) (f : Free (π z^k) 2)
    (hi : scale t (-170000) ≤ |score P A (z^k)|) (large : a/8 ≤ |score P A (z^k)|) :
    ∃ b, Paid L π A P n t H (i+3) b ∧ scale t 1000*a ≤ b := by
  have h := repetition s.law l k (kcap.trans (square s.clock))
  rw [←map_pow] at f
  have e := scale_mono (OrderWindow.positive s.clock.high).le
    (by norm_num : (-1000000:ℝ) ≤ -170000)
  obtain ⟨b,p,g⟩ := by_spread s h (by omega) f (e.trans hi)
  exact ⟨b,p,(CapGrowth.kick_spread s.clock.high hi large).trans g⟩
end Growth.PrimaryCap
end
@[expose] public noncomputable section
namespace Growth.PrimaryCap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open TraceInput
omit [Nontrivial E] in
theorem not_small (s : Input L π A P light n t H) (l : L z ≤ length n t i)
    (room : i ≤ 4800) (f : Free (π z) (mid t)) (bad : ¬quiet P A t z 445000) :
    ∃ k, 0 < k ∧ k ≤ mid t^2 ∧ Free (π z^k) 2 ∧ scale t (-170000) ≤ |score P A (z^k)| := by
  by_contra! small
  let w := fun k : ℕ => score P A (z^k)
  have c : ¬Clean w (mid t) := bad
  obtain ⟨k,_,cap,_,thick,clean⟩ :=
    step_two (w:=w) s.clock f (fun _ _ _ => unit _ _ _)
      (fun k p u e => (small k p u e).le) c
  have r := repetition s.law l k ((cap.trans (Nat.le_self_pow (by decide) _)).trans (square s.clock))
  have e : quiet P A t (z^k) 339000 := by
    unfold TraceInput.quiet
    simp only [←pow_mul]
    exact clean
  have u := s.test (z^k) (s.long r (by omega)) _ (by norm_num) (by norm_num) e
  have ll := scale_mono (OrderWindow.positive s.clock.high).le
    (by norm_num : (-4000000:ℝ) ≤ -223000)
  obtain ⟨a,p,y⟩ := s.earn (x:=450000) r (by omega) (by norm_num) (by norm_num) u
    (by norm_num) (by norm_num) (by norm_num) (ll.trans thick.le) le_rfl
  exact (CapGrowth.gain_high s.clock.high thick.le).not_ge (y.trans p.upper)

theorem increase (s : Input L π A P light n t H) (r : i ≤ 4500)
    (c : Paid L π A P n t H i a) (lo : scale t (-540000) ≤ a) :
    ∃ b, Paid L π A P n t H (i+4) b ∧ scale t 1000*a ≤ b := by
  obtain ⟨z,l,f,large⟩ := s.medium c (by omega) lo
  by_cases q : quiet P A t z 445000
  · exact from_light s l (by omega) q lo large
  have mp : 2 ≤ mid t := Nat.le_floor (by norm_num;linarith [OrderWindow.wide s.clock.high (a:=445000) (by norm_num)])
  by_cases high : scale t (-170000) ≤ |score P A z|
  · refine from_power (k:=1) s l (by omega) (by exact one_le_pow₀ (by omega)) ?_ ?_ ?_
    · rw [pow_one]
      exact fun j jp jq => f j jp (jq.trans mp)
    · rwa [pow_one]
    rwa [pow_one]
  obtain ⟨k,_,cap,o,u⟩ := not_small s l (by omega) f q
  exact from_power s l (by omega) cap o u (large.trans ((le_of_not_ge high).trans u))

theorem cap (s : Input L π A P light n t H) (c : Paid L π A P n t H i a)
    (r : i ≤ 100) : a < scale t (-540000) :=
  CapGrowth.iteration s.clock.high (by norm_num : (540000:ℝ) ≤ 997000)
    (Paid L π A P n t H) (fun _ _ h => h.upper)
      (fun _ h _ p q => increase s h p q) r c

theorem rough (s : Input L π A P light n t H) (l : L z ≤ length n t i)
    (r : i ≤ 90) (f : Free (π z) 2) : |score P A z| ≤ scale t (-270000) := by
  by_contra! bad
  have d := (scale_mono (OrderWindow.positive s.clock.high).le
    (by norm_num : (-1000000:ℝ) ≤ -270000)).trans bad.le
  obtain ⟨b,p,g⟩ := by_spread s l (by omega) f d
  exact (CapGrowth.gain_spread s.clock.high bad.le).not_ge (g.trans (cap s p (by omega)).le)
end Growth.PrimaryCap
end


/- Growth project. The coupled order and trace conclusion for nested word balls.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SharpPowers
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open TraceInput PrimaryCap
theorem from_test (s : Input L π A P light n t H)
    (l : L z ≤ length n t i) (le : i ≤ 85)
    (lo : 250000 ≤ j) (hi : j ≤ 750000) (c : light z j) :
    |score P A z| ≤ scale t (-(260000+2*j/3)) := by
  by_contra! bad
  have e := scale_mono (OrderWindow.positive s.clock.high).le
    (by linarith only [hi] : (-4000000:ℝ) ≤ -(260000+2*j/3))
  obtain ⟨b,p,g⟩ := s.earn (x:=4*j/3-1000) l (by omega) lo hi c
    (by linarith) (by linarith) (by linarith) (e.trans bad.le) le_rfl
  exact (CapGrowth.gain_power s.clock.high bad.le).not_ge (g.trans (cap s p (by omega)).le)

theorem rough_powers (s : Input L π A P light n t H)
    (l : L z ≤ length n t i) (le : i ≤ 85) (hi : j ≤ 750000) :
    ∀ k, 0 < k → k ≤ Steps t j → Free (π z^k) 2 → |score P A (z^k)| ≤ scale t (-270000) := by
  intro k _ b f
  exact rough s (repetition s.law l k (b.trans (covers s.clock hi))) (by omega)
    (by rwa [map_pow])

theorem first_half (s : Input L π A P light n t H)
    (l : L z ≤ length n t i) (le : i ≤ 85)
    (lo : 250000 ≤ j) (hi : j ≤ 500000) (f : Free (π z) (Steps t j)) :
    |score P A z| ≤ scale t (-(260000+2*j/3)) := by
  have up : j ≤ 750000 := by linarith
  have e : quiet P A t z j :=
    short_part s.clock f lo hi (fun _ _ _ => unit _ _ _) (rough_powers s l le up)
  exact from_test s l le lo up (s.test z (s.long l (by omega)) j lo up e)
end Growth.SharpPowers
end
@[expose] public noncomputable section
namespace Growth.SharpPowers
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open TraceInput PrimaryCap
theorem exactly (s : Input L π A P light n t H)
    (l : L z ≤ length n t i) (le : i ≤ 80)
    (lo : 250000 ≤ j) (hi : j ≤ 750000) (f : Free (π z) (Steps t j)) :
    light z j ∧ |score P A z| ≤ scale t (-(260000+2*j/3)) := by
  have e : quiet P A t z j := by
    refine full_part s.clock f hi (fun _ _ _ => unit _ _ _) (rough_powers s l (by omega) hi) ?_
    intro k kp cap b
    have v := repetition s.law l k (cap.trans (covers s.clock hi))
    exact (first_half s v (by omega) (by norm_num : (250000:ℝ) ≤ 500000)
      le_rfl (by rwa [map_pow])).trans
        (scale_mono (OrderWindow.positive s.clock.high).le (by norm_num))
  have c := s.test _ (s.long l (by omega)) j lo hi e
  exact ⟨c,from_test s l (by omega) lo hi c⟩

theorem power_sum (s : Input L π A P light n t H)
    (l : L z ≤ length n t i) (le : i ≤ 75) (p : 0 < orderOf (π z))
    (cap : orderOf (π z) ≤ OrderWindow.orders t) :
    ∑ k ∈ range (orderOf (π z)-1), |score P A (z^(k+1))| ≤ 1/40 := by
  have v (k : ℕ) (b : k < orderOf (π z)) : L (z^k) ≤ length n t (i+1) :=
    repetition s.law l k (b.le.trans (cap.trans (covers (x:=750000) s.clock (by norm_num))))
  refine OrderSum.absolute (w:=fun k => score P A (z^k)) s.clock p
    ((Nat.cast_le.mpr cap).trans (Nat.floor_le (scale_pos ..).le)) ?_ ?_ ?_
  · intro k kp b
    refine (s.thin _ (s.long (v k b) (by omega)) ?_).2
    rw [map_pow]
    exact fun e => b.not_ge (orderOf_le_of_pow_eq_one kp e)
  · intro k _ b f
    exact rough s (v k b) (by omega) (by rwa [map_pow])
  · intro k _ b j lo hi f
    exact (exactly s (v k b) (by omega) lo hi (by rwa [map_pow])).2

theorem returns (s : Input L π A P light n t H)
    (l : L z ≤ n) (ne : π z ≠ 1)
    (move : commError P.starProjection (A z) ≤ OrderWindow.eps t)
    (bad : ¬Free (π z) (OrderWindow.orders t)) :
    OrderWindow.Returns P (A z) t := by
  have a : ¬Free (π z^1) (OrderWindow.orders t) := by rwa [pow_one]
  obtain ⟨p,u⟩ := low_order (by decide : 0 < 1) a
  rw [one_mul] at u
  have q : orderOf (π z) ≠ 1 := mt orderOf_eq_one_iff.mp ne
  have c := l.trans (starts (i:=0) s.clock)
  refine ⟨orderOf (π z),by omega,u,move,?_,?_⟩
  · have m := repetition s.law c _ (u.trans (covers (x:=750000) s.clock (by norm_num)))
    have h := s.id _ (s.long m (by decide)) (by rw [map_pow,pow_orderOf_eq_one])
    rw [map_pow] at h
    exact h.trans (exp_le_exp.mpr (neg_le_neg (scale_mono (OrderWindow.positive s.clock.high).le
      (by norm_num : (970000:ℝ) ≤ 999400))))
  · simpa only [score,mark,map_pow] using power_sum s c (by decide) p u
end Growth.SharpPowers
end
@[expose] public noncomputable section
namespace Growth.SecondCap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open TraceInput PrimaryCap SharpPowers
variable {l : ℕ} {H' : ℝ} {other : Λ → ℝ → Prop}
structure Linked (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P Q : Submodule ℝ E)
    (light other : Λ → ℝ → Prop) (n l : ℕ) (t H H' : ℝ) : Prop where
  first : Input L π A P light n t H
  second : Input L π A Q other l t H'
  span : length n t 50 ≤ l
  dim : finrank ℝ E ≤ 2*finrank ℝ Q
  fine : ∀ z, L z ≤ length n t 50 →
    commError Q.starProjection (A z) ≤ OrderWindow.eps t
end Growth.SecondCap
end
@[expose] public noncomputable section
namespace Growth.SecondCap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open TraceInput PrimaryCap SharpPowers
variable {l : ℕ} {H' : ℝ} {other : Λ → ℝ → Prop}
theorem Linked.strong (s : Linked L π A P Q light other n l t H H')
    (c : Paid L π A P n t H i a) (r : i ≤ 40) (v : scale t (-997000) ≤ a) :
    ∃ z, L z ≤ length n t (i+1) ∧ Free (π z) (OrderWindow.orders t) ∧ a/8 ≤ |score P A z| := by
  obtain ⟨F,w,u,d,rfl⟩ := c
  have test (U : Rot E) (hu : U ∈ F) (V : Rot E) (hv : V ∈ F) (ne : U ≠ V)
      (bad : ¬Free (((π ∘ w) U)⁻¹*(π ∘ w) V) (OrderWindow.orders t)) :
      OrderWindow.Returns Q (U⁻¹*V) t := by
    have c := pair s.first.clock s.first.law (u.short U hu) (u.short V hv)
    have e := c.trans (longer s.first.clock (by omega : i+1 ≤ 50))
    have p : π ((w U)⁻¹*w V) ≠ 1 := by
      rw [map_mul,map_inv]
      exact fun eq => ne (u.inject hu hv (inv_mul_eq_one.mp eq))
    have f : ¬Free (π ((w U)⁻¹*w V)) (OrderWindow.orders t) := by
      simpa only [map_mul π,map_inv π,Function.comp_apply] using bad
    have k := returns s.second (e.trans s.span) p (s.fine _ e) f
    rwa [map_mul A,map_inv A,u.realize U hu,u.realize V hv] at k
  obtain ⟨X,hx,Y,hy,_,f,b⟩ := MeanSelection.strong s.first.size s.first.mass s.first.lower d v s.dim test
  exact ⟨_,pair s.first.clock s.first.law (u.short X hx) (u.short Y hy),
    by simpa only [map_mul π,map_inv π,Function.comp_apply] using f,
    by rwa [at_pair u hx hy]⟩

def exponent (k : ℕ) : ℝ := 2000*2^k-999000

theorem exponent_low (k : ℕ) : -997000 ≤ exponent k := by
  unfold exponent
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]

theorem exponent_next (k : ℕ) :
    exponent (k+1)+1 ≤ 999100-10+2*(exponent k-1) := by
  unfold exponent
  rw [pow_succ]
  linarith
end Growth.SecondCap
end
@[expose] public noncomputable section
namespace Growth.SecondCap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open TraceInput PrimaryCap SharpPowers
variable {l : ℕ} {H' : ℝ} {other : Λ → ℝ → Prop}
theorem advance (s : Linked L π A P Q light other n l t H H')
    (c : Paid L π A P n t H i a) (r : i ≤ 40) (v : scale t (exponent k) ≤ a) :
    ∃ b, Paid L π A P n t H (i+2) b ∧ scale t (exponent (k+1)) ≤ b := by
  have ht := s.first.clock.high
  have hp := (OrderWindow.positive ht).le
  have d := (scale_mono hp (exponent_low k)).trans v
  obtain ⟨z,o,u,w⟩ := s.strong c r d
  have cut : scale t (exponent k-1) ≤ |score P A z| := by
    have e := CapGrowth.upper ht v (by norm_num : (8:ℝ) ≤ 1000000000000)
      (by linarith : exponent k-1+1 ≤ exponent k)
    linarith only [w,e]
  have e := (exactly s.first o (by omega)
    (by norm_num : (250000:ℝ) ≤ 750000) le_rfl u).1
  obtain ⟨b,p,g⟩ := s.first.earn (x:=999100) o (by omega)
    (by norm_num) (by norm_num) e (by norm_num) (by norm_num) (by norm_num)
    (CapGrowth.thick ht d (by norm_num) w) le_rfl
  exact ⟨b,p,(CapGrowth.above ht cut (exponent_next k)).le.trans g⟩

theorem Linked.cap (s : Linked L π A P Q light other n l t H H')
    (c : Paid L π A P n t H i a) (r : i ≤ 20) :
    a < scale t (-997000) := by
  by_contra! bad
  have run (k : ℕ) (lim : k ≤ 9) :
      ∃ b, Paid L π A P n t H (i+2*k) b ∧ scale t (exponent k) ≤ b := by
    induction k with
    | zero =>
      rw [show exponent 0 = -997000 by norm_num [exponent],mul_zero,add_zero]
      exact ⟨a,c,bad⟩
    | succ k ih =>
      obtain ⟨b,p,e⟩ := ih (by omega)
      rw [show i+2*(k+1)=i+2*k+2 by omega]
      exact advance s p (by omega) e
  obtain ⟨b,p,e⟩ := run 9 le_rfl
  have u := e.trans p.upper
  rw [scale,Real.exp_le_one_iff] at u
  exact (mul_pos (by norm_num [exponent] : 0 < exponent 9)
    (OrderWindow.positive s.first.clock.high)).not_ge u

theorem Linked.bound (s : Linked L π A P Q light other n l t H H')
    (u : Section L π A S w (10*n)) : RiseCore.Small S (level P) t H := by
  intro F f h
  exact (s.cap (i:=1) ⟨F,w,(u.restrict f).mono (ten s.first.clock),h,rfl⟩ (by decide)).le
end Growth.SecondCap
end
@[expose] public noncomputable section
namespace Growth.TwoWindow
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open TraceInput PrimaryCap SharpPowers
variable {l : ℕ} {H' : ℝ} {other : Λ → ℝ → Prop}
open SecondCap JoinedWindows
omit [Nontrivial E] in
theorem with_signal (s : Input L π A P light n t H)
    (u : Section L π A S w n) (h : Signal S (π ∘ w) id P t x) :
    ∃ z, L z ≤ 2*n ∧ Free (π z) (OrderWindow.orders t) ∧ scale t (-x) ≤ |score P A z| := by
  obtain ⟨X,hx,Y,hy,_,f,b⟩ := h
  have e := s.law.mul (w X)⁻¹ (w Y)
  rw [s.law.inv] at e
  have o : L ((w X)⁻¹*w Y) ≤ 2*n :=
    by linarith only [e,u.short X hx,u.short Y hy]
  exact ⟨_,o,by simpa only [map_mul π,map_inv π,Function.comp_apply] using f,
    by rw [at_pair u hx hy];exact b⟩

omit [Nontrivial E] in
theorem on_ball (s : Input L π A P light n t H) (u : Section L π A S w n) :
    Works S (π ∘ w) id (OrderWindow.orders t) t :=
  s.rule (u.mono (starts (i:=0) s.clock)) (by decide)
    (covers (x:=750000) s.clock (by norm_num))

theorem seed (s : Input L π A P light n t H) (u : Section L π A S w n)
    (vol : exp H ≤ (S.card:ℝ)) :
    Seed L π A P n (OrderWindow.orders t) t :=
  with_signal s u (ordinary s.size (on_ball s u) u.inject s.mass ((exp_le_exp.mpr s.lower).trans vol))

theorem high (s : Linked L π A P Q light other n l t H H') (u : Section L π A S w n)
    (vol : exp H ≤ (S.card:ℝ)) : H < scale t 4008500 := by
  by_contra! bad
  have h := excess s.first.size (on_ball s.first u) u.inject s.first.mass
    ((exp_le_exp.mpr bad).trans vol)
  obtain ⟨z,short,f,b⟩ := with_signal s.first u h
  have c : L z ≤ length n t 1 :=
    short.trans ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 10)).trans (ten s.first.clock))
  have g := (exactly s.first c (by decide)
    (by norm_num : (250000:ℝ) ≤ 750000) le_rfl f).1
  have d := scale_mono (OrderWindow.positive s.first.clock.high).le
    (by norm_num : (-4000000:ℝ) ≤ -996500)
  obtain ⟨a,p,r⟩ := s.first.earn (x:=999100) c (by decide) (by norm_num) (by norm_num)
    g (by norm_num) (by norm_num) (by norm_num) (d.trans b) le_rfl
  exact (CapGrowth.gain_top s.first.clock.high b).not_ge (r.trans (s.cap p (by decide)).le)

theorem window (s : Linked L π A P Q light other n l t H H') (u : Section L π A S w n)
    (vol : exp H ≤ (S.card:ℝ)) : Range t H :=
  ⟨s.first.clock.high,s.first.lower,(high s u vol).le⟩
end Growth.TwoWindow
end
@[expose] public noncomputable section
namespace Growth.TwoWindow
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open TraceInput PrimaryCap SharpPowers
variable {l : ℕ} {H' : ℝ} {other : Λ → ℝ → Prop}
open SecondCap JoinedWindows
def Supply (L : Λ → ℕ) (π : Λ →* G) (light : Λ → ℝ → Prop) (n : ℕ) (t H : ℝ) :=
  ∀ z, L z ≤ 2*n → ∀ j : ℝ, 250000 ≤ j → j ≤ 750000 → light z j →
    Orbit L π z n H (scale t (4000100-4*j/3))

theorem bands (s : Input L π A P light n t H) (g : Supply L π light n t H) :
    Bands L π A P n (Steps t 444000) (OrderWindow.orders t) t H := by
  constructor
  · intro z l f _
    have c := l.trans ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 10)).trans (ten s.clock))
    have e := (exactly s c (by decide) (by norm_num : (250000:ℝ) ≤ 750000) le_rfl f).1
    have h := g z l _ (by norm_num) (by norm_num) e
    rwa [show (4000100:ℝ)-4*750000/3=3000100 by norm_num] at h
  intro z l f _
  have c := l.trans ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 10)).trans (ten s.clock))
  have e := (exactly s c (by decide)
    (by norm_num : (250000:ℝ) ≤ 444000) (by norm_num) f).1
  have h := g z l _ (by norm_num) (by norm_num) e
  rwa [show (4000100:ℝ)-4*444000/3=3408100 by norm_num] at h
end Growth.TwoWindow
end

/- Growth project. Amplification starting with any large separated family of rotations.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TraceOdds
open Real LabelCaps LogCosts Finset
set_option maxHeartbeats 730000
variable {t H g w p x y B b a c K : ℝ} {k : ℕ} {ι : Type*} {s f : Finset ι}
theorem precision (h : Range t H) :
    30*scale t (-50) ≤ 1 ∧ 30*scale t (-50)*(3000000*t) ≤ 1 := by
  have a : 1000000000*t ≤ scale t 50 :=
    (charge h.clock).trans (scale_mono h.ht.le (by norm_num))
  rw [scale_neg, mul_right_comm (30:ℝ) _ (3000000*t)]
  simp only [← div_eq_mul_inv,div_le_one (scale_pos ..)]
  constructor <;> linarith [h.clock]

theorem schedule (h : Range t H) (pos : 0 ≤ g) (up : g ≤ 999150) :
    ∃ k : ℕ, (2:ℝ)^k ≤ 2*scale t g ∧
      scale t g ≤ 2*(2-30*scale t (-50))^k := by
  obtain ⟨i,lo,hi⟩ := exists_nat_pow_near (one_scale h.ht.le pos)
    (by norm_num : (1:ℝ) < 2)
  have m : (i:ℝ)+1 ≤ 3000000*t := by
    have e : exp (i*log 2) ≤ exp (g*t) := by
      rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
      exact lo
    rw [exp_le_exp] at e
    linarith only [e,h.clock,mul_le_mul_of_nonneg_right up h.ht.le,
      mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α := ℝ) i),
      Nat.cast_nonneg (α := ℝ) i]
  refine ⟨i+1,by rw [pow_succ']; exact mul_le_mul_of_nonneg_left lo (by norm_num),?_⟩
  let u := 30*scale t (-50)
  have p : 0 ≤ u := mul_nonneg (by norm_num) (scale_pos ..).le
  have z : u ≤ 1 := (precision h).1
  have f : (((i+1:ℕ):ℝ))*u ≤ 1 := by
    rw [mul_comm,Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left m p).trans (precision h).2
  have a : (1:ℝ)/2 ≤ (1 + -u/2)^(i+1) := by
    have b := one_add_mul_le_pow (a := -u/2) (by linarith only [z]) (i+1)
    linarith only [b,f]
  change _ ≤ 2*(2-u)^(i+1)
  rw [show 2-u = 2*(1 + -u/2) by ring,mul_pow]
  linarith only [hi,mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^(i+1))]
theorem range_at (ht : 1000000000000 ≤ t) : Range t (scale t 3999999) :=
  ⟨ht,le_rfl,scale_mono (OrderWindow.positive ht).le (by norm_num)⟩

theorem enough (ht : 1000000000000 ≤ t) (lo : scale t 3999999 ≤ H)
    (u : g ≤ 999150) (fit : g ≤ 4*x/3-300) :
    2*scale t g*(H*scale t (-999200)+scale t (4000100-4*x/3)+40000000*t) ≤ H/2 := by
  have hp := (OrderWindow.positive ht).le
  have hh := (scale_pos ..).trans_le lo
  have f : 12*(scale t g * scale t (-999200)) ≤ 1 := by
    rw [←scale_add,show (1:ℝ) = scale t 0 by simp [scale]]
    exact (enlarge ht (by norm_num) (by linarith only [u])).le
  have y : 12*(scale t g*scale t (4000100-4*x/3)) ≤ H := by
    rw [←scale_add]
    exact (enlarge ht (by norm_num) (by linarith only [fit])).le.trans lo
  have z : 12*(scale t g*(40000000*t)) ≤ H := by
    have e : 40000000*t ≤ scale t 2 := by linarith only [charge ht,hp]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (scale_pos ..).le)
      (by norm_num : (0:ℝ) ≤ 12)).trans ?_
    rw [←scale_add]
    exact (enlarge ht (by norm_num) (by linarith only [u])).le.trans lo
  linarith only [mul_le_mul_of_nonneg_left f hh.le,y,z]

theorem initial (ht : 1000000000000 ≤ t) (low : scale t (-4000000) ≤ b) :
    scale t (-10000000) ≤ b^2/4 := by
  have f := pow_le_pow_left₀ (scale_pos ..).le low 2
  rw [scale_mul] at f
  rw [le_div_iff₀' (by norm_num)]
  exact (enlarge ht (by norm_num) (by norm_num)).le.trans f

theorem recover (ht : 1000000000000 ≤ t) (seed : b^2/4 ≤ x)
    (budget : scale t g ≤ 2*y)
    (high : 0 ≤ y) (achieved : y*x*(scale t (-5)) ≤ a) :
    CapGrowth.pay t g b ≤ a := by
  have f := mul_le_mul budget seed (by positivity) (by linarith)
  have b₀ := mul_le_mul_of_nonneg_right f (scale_pos t (-5)).le
  have c : 8*scale t (g-10) ≤ scale t g*scale t (-5) := by
    rw [←scale_add]
    exact (enlarge ht (by norm_num) (by linarith)).le
  unfold CapGrowth.pay
  linarith only [achieved,b₀,mul_le_mul_of_nonneg_right c (sq_nonneg b)]
end Growth.TraceOdds
end
@[expose] public noncomputable section
namespace Growth.TraceOdds
open Real LabelCaps LogCosts Finset
set_option maxHeartbeats 730000
variable {t H g w p x y B b a c K : ℝ} {k : ℕ} {ι : Type*} {s f : Finset ι}
def Stable (S : Finset ι) (score : Finset ι → ℝ) (t H : ℝ) :=
  ∀ f ⊆ S, exp (H/2) ≤ (f.card:ℝ) → scale t (-5) ≤ 1-score f

def Step (S : Finset ι) (score : Finset ι → ℝ) (t H B : ℝ) :=
  ∀ f ⊆ S, f.Nonempty → ∀ w : ℝ, 0 ≤ w → B ≤ exp w*f.card →
    exp (H/2) ≤ (f.card:ℝ) → scale t (-10000000) ≤ score f →
    ∀ b, b*(1-score f) ≤ score f →
    ∃ C ⊆ f, C.Nonempty ∧ B ≤ exp (2*w+40000000*t)*C.card ∧
      score f ≤ score C ∧ (2-30*scale t (-50))*b*(1-score C) ≤ score C

variable {score : Finset ι → ℝ}

theorem run (ht : 1000000000000 ≤ t) (lo : exp H ≤ B)
    (next : Step s score t H B) (k : ℕ) (sub : f ⊆ s) (ne : f.Nonempty)
    (wp : 0 ≤ w) (card : B ≤ exp w*f.card)
    (room : 2^k*(w+40000000*t) ≤ H/2) (high : scale t (-10000000) ≤ score f)
    (odds : b*(1-score f) ≤ score f) :
    ∃ F ⊆ f, exp (H/2) ≤ (F.card:ℝ) ∧
      (2-30*scale t (-50))^k*b*(1-score F) ≤ score F := by
  induction k generalizing w f b with
  | zero =>
    rw [pow_zero,one_mul] at room
    refine ⟨f,Subset.rfl,RiseCore.size lo (by linarith : w ≤ H/2) card,?_⟩
    simpa only [pow_zero,one_mul] using odds
  | succ k ih =>
    have hp := OrderWindow.positive ht
    have cur : w ≤ H/2 := by
      have a : 1 ≤ (2:ℝ)^(k+1) := one_le_pow₀ (by norm_num)
      linarith only [room,hp,mul_le_mul_of_nonneg_right a
        (by positivity : 0 ≤ w+40000000*t)]
    obtain ⟨C,cf,nc,cost,inc,gain⟩ := next _ sub ne w wp card
      (RiseCore.size lo cur card) high b odds
    have y : 2^k*(2*w+40000000*t+40000000*t) ≤ H/2 := by
      rw [pow_succ] at room
      linarith only [room]
    obtain ⟨F,z,a,g⟩ := ih (cf.trans sub) nc (by positivity) cost y (high.trans inc) gain
    exact ⟨F,z.trans cf,a,by rwa [pow_succ,mul_assoc (_^k)]⟩

theorem amplify (ht : 1000000000000 ≤ t) (lo : exp H ≤ B)
    (stay : Stable s score t H) (next : Step s score t H B)
    (ne : s.Nonempty) (wp : 0 ≤ w) (card : B ≤ exp w*s.card)
    (pos : 0 ≤ g) (up : g ≤ 999150)
    (room : 2*scale t g*(w+40000000*t) ≤ H/2)
    (low : scale t (-4000000) ≤ b) (seed : b^2/4 ≤ score s) :
    ∃ F ⊆ s, exp (H/2) ≤ (F.card:ℝ) ∧ CapGrowth.pay t g b ≤ score F := by
  have h := range_at ht
  obtain ⟨k,v,u⟩ := schedule h pos up
  have x := OrderWindow.positive ht
  have w' := (mul_le_mul_of_nonneg_right v
    (by positivity : 0 ≤ w+40000000*t)).trans room
  have nn := le_trans (by positivity : (0:ℝ) ≤ b^2/4) seed
  have o := sub_nonneg.mpr (show score s*(1-score s) ≤ score s by nlinarith [sq_nonneg (score s)])
  obtain ⟨F,f,e,z⟩ := run ht lo next k Subset.rfl ne wp card w'
    ((initial ht low).trans seed) (sub_nonneg.mp o)
  have high : 0 ≤ (2-30*scale t (-50))^k :=
    pow_nonneg (by linarith [(precision h).1]) _
  refine ⟨F,f,e,recover ht seed u high ?_⟩
  exact (mul_le_mul_of_nonneg_left (stay F f e) (mul_nonneg high nn)).trans z
end Growth.TraceOdds
end
@[expose] public noncomputable section
namespace Growth.SurveyOdds
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset Real LabelCaps LogCosts ProjectedFibre TraceOdds TensorProduct
open scoped BigOperators Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
variable {b x y g j z : ℝ} [Nontrivial E]
theorem variance (ht : 1000000000000 ≤ t)
    (large : 3 ≤ F.card) (far : HSSeparated F σ) (strong : 1/10^22 ≤ σ) :
    scale t (-5) ≤ 1-level P F := by
  by_contra! bad
  have boss : scale t (-5) ≤ ((1:ℝ)/10^22)^2/32 := by
    have e := pow_le_pow_left₀ (by norm_num) (scale_one ht).le 5
    rw [scale_mul,show (1:ℝ)*(5:ℕ)=5 by norm_num] at e
    rw [scale_neg]
    exact le_trans (inv_anti₀ (by norm_num) e) (by norm_num)
  have q : 1-meanScore F ≤ ((1:ℝ)/10^22)^2/32 := by linarith only [level_mean P F,bad,boss]
  obtain ⟨C,w,s,k⟩ := half_diameter (card_pos.mp (by omega)) (by norm_num) q
  have e : C.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro X x Y y
    by_contra ne
    exact (far X (w x) Y (w y) ne).not_ge ((k X x Y y).trans ((by norm_num :
      ((1:ℝ)/10^22)/2 ≤ 1/10^22).trans strong))
  omega

theorem stable (ht : 1000000000000 ≤ t) (lo : scale t 3999999 ≤ H)
    (s : Survey Y O P μ t σ) (strong : 1/10^22 ≤ σ) :
    Stable Y (level P) t H := by
  intro F sub enough
  have l : 3 ≤ F.card := by
    have p := OrderWindow.wide ht (a:=3999999) (by norm_num)
    exact_mod_cast (show (3:ℝ) ≤ F.card from by
      linarith only [p,lo,enough,add_one_le_exp (H/2)])
  exact variance ht l (fun _ a _ b => s.apart _ (sub a) _ (sub b)) strong

theorem step_loss (ht : 1000000000000 ≤ t) (p : 0 ≤ x)
    (gap : scale t (-5) ≤ 1-x) :
    19*(x*scale t (-100)) ≤ 30*scale t (-50)*x*(1-x) := by
  have g : scale t (-100) ≤ scale t (-50)*scale t (-5) := by
    rw [←scale_add]
    exact scale_mono (OrderWindow.positive ht).le (by norm_num)
  have k := scale_pos t (-50)
  have e := scale_pos t (-100)
  have u := g.trans (mul_le_mul_of_nonneg_left gap k.le)
  linarith only [mul_le_mul_of_nonneg_left u p,mul_nonneg p e.le]
end Growth.SurveyOdds
end
@[expose] public noncomputable section
namespace Growth.SurveyOdds
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset Real LabelCaps LogCosts ProjectedFibre TraceOdds TensorProduct
open scoped BigOperators Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
variable {b x y g j z : ℝ} [Nontrivial E]
theorem step (ht : 1000000000000 ≤ t) (lo : scale t 3999999 ≤ H)
    (s : Survey Y O P μ t σ) (strong : 1/10^22 ≤ σ) :
    Step Y (level P) t H O.card := by
  intro F sub ne w wp card big high b odds
  have h := range_at ht
  have gap := stable ht lo s strong F sub big
  have topl : level P F < 1 := by linarith only [gap,scale_pos t (-5)]
  obtain ⟨U,cont,mix⟩ := pick h s sub ne high
  obtain ⟨D,a,size,into,cl⟩ := witnesses cont
  have far : HSSeparated F σ := fun _ x _ z => s.apart _ (sub x) _ (sub z)
  obtain ⟨p,e,ep,st⟩ := FibreCost.limits h high (level_le P ne)
  have budget : D.card^2 ≤ ⌈exp (2*w)⌉₊ * (F ×ˢ F).card := by
    rw [size,card_product]
    exact FibreCost.size w card
  obtain ⟨C,v,m,c,g⟩ := forecast_gain ne far s.precise p e ep st cl into
    (FibreCost.fees t w) budget (FibreCost.ratio h high w) mix
  refine ⟨C,v,m,?_,Adaptive.advance (level_nn _ _) topl (level_le _ m)
    (mul_nonneg (level_nn _ _) (scale_pos ..).le) (mul_nonneg (by norm_num) (scale_pos ..).le)
    (precision h).1 (step_loss ht (level_nn _ _) gap) g odds⟩
  rw [size] at c
  have a : (O.card:ℝ) ≤ (FibreCost.fee t w:ℝ)*C.card := by exact_mod_cast c
  exact a.trans (mul_le_mul_of_nonneg_right (FibreCost.price h wp) (by positivity))
end Growth.SurveyOdds
end
@[expose] public noncomputable section
namespace Growth.SurveyOdds
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset Real LabelCaps LogCosts ProjectedFibre TraceOdds TensorProduct
open scoped BigOperators Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
variable {b x y g j z : ℝ} [Nontrivial E]
theorem amplify (ht : 1000000000000 ≤ t) (lo : scale t 3999999 ≤ H)
    (s : Survey Y O P μ t σ) (strong : 1/10^22 ≤ σ)
    (base : exp H ≤ (O.card:ℝ)) (ne : Y.Nonempty)
    (density : (O.card:ℝ) ≤ exp (H*scale t (-999200)+scale t (4000100-4*j/3))*Y.card)
    (pos : 0 ≤ g) (up : g ≤ 999150) (fit : g ≤ 4*j/3-300)
    (low : scale t (-4000000) ≤ b) (signal : b ≤ |z|)
    (retained : ∀ X ∈ Y, |tau (P.starProjection*op X)-z| ≤ scale t (-5000000)) :
    ∃ F ⊆ Y, exp (H/2) ≤ (F.card:ℝ) ∧ CapGrowth.pay t g b ≤ level P F := by
  have e := projected_mean ne retained
  have u := (double_scale (by linarith : 2 ≤ t) (by norm_num :
    (-5000000:ℝ)+1 ≤ -4000000)).le.trans low
  have bp := (scale_pos ..).trans_le low
  have c : b^2/4 ≤ level P Y := by
    have m : b/2 ≤ ‖frame (lead P Y)‖ := by linarith only [e,u,signal]
    rw [show b^2/4=(b/2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) m _
  have h := (scale_pos ..).trans_le lo
  exact TraceOdds.amplify ht base (stable ht lo s strong) (step ht lo s strong) ne
    (add_nonneg (mul_nonneg h.le (scale_pos ..).le) (scale_pos ..).le)
    density pos up (enough ht lo up fit) low c
end Growth.SurveyOdds
end

/- Growth project. The full angular contradiction from the two local actions and the earlier estimates.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.OrderConclusion
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  [Nontrivial E] {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
open TraceWords
variable {F Γ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Group Γ] [MulAction Γ F] {B : ℕ → Set Γ}
  {M : Submodule ℝ F} {ν : Γ →* G} {T : Finset G}
  {J K b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
open JoinedWindows
variable {C S : Finset G}
open SecondCap OrderSum TwoWindow TraceInput
variable {light other : Λ → ℝ → Prop} {H' : ℝ} {l : ℕ} {Q : Submodule ℝ E}
  {u : Rot E → Λ}
omit [Nontrivial E] in
theorem representatives (x : TraceWords.Action L π A P n m t σ)
    (p : Pick L π v (10*n)) :
    ∃ w : Rot E → Λ, Section L π A (univ.map (reps x p)) w (10*n) := by
  have choose (X : Rot E) (h : X ∈ univ.map (reps x p)) :
      ∃ y : Λ, A y = X ∧ L y ≤ 10*n ∧ ∀ i, reps x p i = X → y = v i := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact ⟨v i,rfl,p.short i,fun k e => (congrArg v ((reps x p).injective e)).symm⟩
  choose! w label short rep using choose
  refine ⟨w,label,short,?_⟩
  intro X hx Y hy eq
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hy
  change π (w _) = π (w _) at eq
  rw [rep _ hx i rfl,rep _ hy j rfl] at eq
  exact congrArg (reps x p) (p.distinct eq)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem count (p : Pick L π v (10*n)) (s : Section L π A Y u n)
    (h : exp H ≤ (Y.card:ℝ)) : exp H ≤ (Fintype.card κ:ℝ) := by
  have images (X : Y) : ∃ i, π (v i) = π (u X) := p.all (u X)
    ((s.short X X.property).trans (by omega))
  choose g hg using images
  have inj : Function.Injective g := by
    intro X Z e
    exact Subtype.ext (s.inject X.property Z.property
      ((hg X).symm.trans ((congrArg (fun i => π (v i)) e).trans (hg Z))))
  have c := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe] at c
  exact h.trans (Nat.cast_le.mpr c)
end Growth.OrderConclusion
end
@[expose] public noncomputable section
namespace Growth.OrderConclusion
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  [Nontrivial E] {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
open TraceWords
variable {F Γ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Group Γ] [MulAction Γ F] {B : ℕ → Set Γ}
  {M : Submodule ℝ F} {ν : Γ →* G} {T : Finset G}
  {J K b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
open JoinedWindows
variable {C S : Finset G}
open SecondCap OrderSum TwoWindow TraceInput
variable {light other : Λ → ℝ → Prop} {H' : ℝ} {l : ℕ} {Q : Submodule ℝ E}
  {u : Rot E → Λ}
theorem excludes
    (e : Linked L π A P Q light other n l t H H')
    (supply : Supply L π light n t H)
    (s₀ : Section L π A Y u n) (vol : exp H ≤ (Y.card:ℝ))
    (x : TraceWords.Action L π A P n m t σ)
    (p : Pick L π v (10*n))
    (d : LawTest L π A P O μ n m t H)
    (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (c₀ : AffineWindow.Available B U₀ M ν C (Steps t 444000) k t) :
    ¬ MatchedLabels.Compatible C L π t := by
  obtain ⟨w,r⟩ := representatives x p
  exact MatchedLabels.excludes (window e s₀ vol) c₀ x p d (count p s₀ vol) up
    (e.bound r) (bands e.first supply) (seed e.first s₀ vol)

theorem excludes_all
    (e : Linked L π A P Q light other n l t H H')
    (supply : Supply L π light n t H)
    (s₀ : Section L π A Y u n) (vol : exp H ≤ (Y.card:ℝ))
    (x : TraceWords.Action L π A P n m t σ)
    (p : Pick L π v (10*n))
    (d : LawTest L π A P O μ n m t H)
    (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (aff : AffineWindow.Input B U₀ M ν S T b k (Steps t 444000) t)
    (matchLabels : ∀ C, S ⊆ C → C.Nonempty →
      AffineWindow.Available B U₀ M ν C (Steps t 444000) k t →
      MatchedLabels.Compatible C L π t) : False := by
  obtain ⟨C,sub,hc,o⟩ := MatchedLabels.choose (window e s₀ vol) aff
  exact excludes e supply s₀ vol x p d up o (matchLabels C sub hc o)
end Growth.OrderConclusion
end

/- Growth project. From light words and their conjugates to the angular contradiction.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.UsingOrbits
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
theorem survey (a : Action L π A P n m t σ) (u : Section L π A S w r)
    (p : r ≤ 10*n) (d : LawTest L π A P O μ n m t H) :
    Survey S O P μ t σ := by
  refine ⟨?_,a.scale_sep,d.test,?_⟩
  · intro X hx Y hy ne
    have b := show r ≤ m by linarith [a.window]
    have e := a.distinct _ _ ((u.short X hx).trans b) ((u.short Y hy).trans b)
      (fun v => ne (u.inject hx hy v))
    rwa [u.realize X hx,u.realize Y hy] at e
  intro i hi j hj X hx Y hy
  obtain ⟨z,e,f⟩ := d.ratios _ hi _ hj
  have h : L (w X*z*(w Y)⁻¹) ≤ m := by
    linarith only [a.length.mul (w X*z) (w Y)⁻¹,a.length.mul (w X) z,
      a.length.inv (w Y),u.short X hx,u.short Y hy,p,f]
  obtain ⟨y,b,c,o⟩ := d.cover _ h
  have e' := a.agree _ _ h b c
  rw [map_mul A,map_mul A,map_inv A,e,u.realize X hx,u.realize Y hy] at e'
  exact ⟨_,o,e'⟩

theorem narrow (a : Action L π A P n m t σ) (p : 0 < k) (l : k ≤ n) :
    Action L π A P k m t σ :=
  ⟨a.length,p,by linarith [a.window],a.scale_sep,a.distinct,a.agree,
    fun z h => a.nearly z (h.trans l)⟩

theorem restrict (d : LawTest L π A P O μ n m t H) (l : k ≤ n) :
    LawTest L π A P O μ k m t H := by
  refine ⟨d.test,?_,d.cover,d.left,d.right⟩
  intro i hi j hj
  obtain ⟨z,e,h⟩ := d.ratios _ hi _ hj
  exact ⟨z,e,by linarith⟩
end Growth.UsingOrbits
end
@[expose] public noncomputable section
namespace Growth.UsingOrbits
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
def large (n : ℕ) (t : ℝ) := length n t 5000

structure Station (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (n : ℕ) (t H : ℝ) (m : ℕ) (σ : ℝ) (O : Finset (Rot E)) (μ : Law E) : Prop where
  clock : Clock t
  pos : 0 < n
  lower : scale t 3999999 ≤ H
  action : TraceWords.Action L π A P (large n t) m t σ
  law : LawTest L π A P O μ (large n t) m t H
  strong : 1/10^22 ≤ σ
  control : ∀ z, L z ≤ n → commError P.starProjection (A z) ≤ scale t (-5000000)

def Orbits (L : Λ → ℕ) (π : Λ →* G) (light : Λ → ℝ → Prop) (n : ℕ) (t H : ℝ) :=
  ∀ z, L z ≤ large n t → ∀ j : ℝ, 250000 ≤ j → j ≤ 750000 → light z j →
    Orbit L π z n H (scale t (4000100-4*j/3))

theorem Station.tall (s : Station L π A P n t H m σ O μ) : n ≤ large n t :=
  starts s.clock

theorem Station.price (s : Station L π A P n t H m σ O μ) (lo : L z ≤ large n t) :
    L z+2*n ≤ 10*large n t := by linarith [s.tall]

theorem Station.cost (s : Station L π A P n t H m σ O μ)
    (c : exp (H-D) ≤ (F.card:ℝ)) :
    (O.card:ℝ) ≤ exp (H*scale t (-999200)+D)*F.card := by
  refine s.law.right.trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left c (exp_pos _).le)
  rw [←Real.exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem Station.orbit (s : Station L π A P n t H m σ O μ)
    (l : L z ≤ large n t)
    (orb : Orbit L π z n H D) :
    ∃ (F : Finset (Rot E)) (w : Rot E → Λ),
      Section L π A F w (L z+2*n) ∧ exp (H-D) ≤ (F.card:ℝ) ∧
      ∀ X ∈ F, |tau (P.starProjection*op X)-score P A z| ≤ scale t (-5000000) := by
  obtain ⟨C,vol,all⟩ := orb
  choose! f le eq using all
  let h := fun x => f x*z*(f x)⁻¹
  have label (x) (hx : x ∈ C) : π (h x) = x := eq x hx
  have a := s.action
  have short (x) (hx : x ∈ C) : L (h x) ≤ L z+2*n := by
    unfold h
    linarith only [a.length.mul (f x*z) (f x)⁻¹,a.length.mul (f x) z,
      a.length.inv (f x),le x hx]
  have span : L z+2*n ≤ m := by linarith [s.price l,a.window]
  have inj : Set.InjOn (A ∘ h) ↑C := by
    intro x hx y hy e
    exact (label x hx).symm.trans ((a.faithful ((short x hx).trans span)
      ((short y hy).trans span) e).trans (label y hy))
  let F := C.image (A ∘ h)
  have mem (X) (p : X ∈ F) : ∃ x ∈ C, A (h x) = X := mem_image.mp p
  choose! k sub right using mem
  refine ⟨F,h ∘ k,⟨fun X p => right X p,fun X p => short _ (sub X p),?_⟩,?_,?_⟩
  · intro X hx Y hy e
    have u : k X = k Y := (label _ (sub X hx)).symm.trans ((show π (h (k X)) = π (h (k Y))
      from e).trans (label _ (sub Y hy)))
    exact (right X hx).symm.trans ((congrArg (A ∘ h) u).trans (right Y hy))
  · unfold F
    rwa [card_image_of_injOn inj]
  intro X hx
  rw [←right X hx]
  unfold h
  rw [map_mul A,map_mul A,map_inv A]
  exact projected_turn (s.control _ (le _ (sub X hx))) _
end Growth.UsingOrbits
end
@[expose] public noncomputable section
namespace Growth.UsingOrbits
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
variable [Nontrivial E]

theorem Station.amplify (s : Station L π A P n t H m σ O μ)
    (l : L z ≤ large n t) (orb : Orbit L π z n H (scale t (4000100-4*j/3)))
    (pos : 0 ≤ g) (top : g ≤ 999150) (fit : g ≤ 4*j/3-300)
    (low : scale t (-4000000) ≤ b) (signal : b ≤ |score P A z|) :
    ∃ S : Finset (Rot E), ∃ w : Rot E → Λ, Section L π A S w (L z+2*n) ∧
      exp (H/2) ≤ (S.card:ℝ) ∧ CapGrowth.pay t g b ≤ level P S := by
  obtain ⟨F,w,p,q,r⟩ := s.orbit l orb
  have ne := card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans_le q))
  have e := survey s.action p (s.price l) s.law
  obtain ⟨S,sub,card,gain⟩ := SurveyOdds.amplify s.clock.high s.lower e s.strong
    s.law.left ne (s.cost q) pos top fit low signal r
  exact ⟨S,w,p.restrict sub,card,gain⟩

structure Tests (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (light : Λ → ℝ → Prop) (n : ℕ) (t : ℝ) : Prop where
  size : OrderWindow.Size t (finrank ℝ E)
  mass : 1/2 ≤ tau P.starProjection
  id : ∀ z, L z ≤ large n t → π z = 1 → ‖op (A z)-1‖ ≤ OrderSearch.precision t
  thin : ∀ z, L z ≤ large n t → π z ≠ 1 →
    |tau (op (A z))| ≤ 1/100 ∧ |score P A z| ≤ 1/50
  test : ∀ z, L z ≤ large n t → ∀ j : ℝ, 250000 ≤ j → j ≤ 750000 →
    TraceInput.quiet P A t z j → light z j
  spread : ∀ z, L z ≤ large n t → Free (π z) 2 →
    scale t (-1000000) ≤ |score P A z| →
    ∃ y, L y ≤ 2*L z+4 ∧ light y 445000 ∧ |score P A z|^2/2 ≤ |score P A y|

theorem Station.input (s : Station L π A P n t H m σ O μ) (w : Tests L π A P light n t)
    (c : Orbits L π light n t H) : TraceInput.Input L π A P light n t H :=
  ⟨s.clock,w.size,s.lower,w.mass,s.action.length,s.pos,w.id,w.thin,w.test,w.spread,
    fun z l j lo hi b _ pos up fit _ low e =>
      s.amplify l (c z l j lo hi b) pos up fit low e⟩

omit [Nontrivial E] in
theorem Station.supply (s : Station L π A P n t H m σ O μ)
    (c : Orbits L π light n t H) : TwoWindow.Supply L π light n t H := by
  intro z l
  have e := (ten (n:=n) s.clock).trans (longer s.clock (by decide : 1 ≤ 5000))
  exact c z (le_trans l (le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 10)) e))
end Growth.UsingOrbits
end
@[expose] public noncomputable section
namespace Growth.OrbitConclusion
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  [Nontrivial E] {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
open TraceWords
variable {F Γ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Group Γ] [MulAction Γ F] {B : ℕ → Set Γ}
  {M : Submodule ℝ F} {ν : Γ →* G} {T : Finset G}
  {J K b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
open JoinedWindows
variable {C S : Finset G}
open SecondCap OrderSum TwoWindow TraceInput
variable {light other : Λ → ℝ → Prop} {H' : ℝ} {l : ℕ} {Q : Submodule ℝ E}
  {u : Rot E → Λ}
open UsingOrbits
variable {m' : ℕ} {O' : Finset (Rot E)} {μ' : Law E} {σ' : ℝ}
structure TwoBalls (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P Q : Submodule ℝ E)
    (light other : Λ → ℝ → Prop) (n l : ℕ) (t H H' : ℝ) (m m' : ℕ)
    (σ σ' : ℝ) (O O' : Finset (Rot E)) (μ μ' : Law E) : Prop where
  first : Station L π A P n t H m σ O μ
  second : Station L π A Q l t H' m' σ' O' μ'
  small : Tests L π A P light n t
  big : Tests L π A Q other l t
  orbit : Orbits L π light n t H
  orbit' : Orbits L π other l t H'
  span : length n t 50 ≤ l
  dim : Module.finrank ℝ E ≤ 2*Module.finrank ℝ Q
  fine : ∀ z, L z ≤ length n t 50 →
    commError Q.starProjection (A z) ≤ OrderWindow.eps t

theorem linked (d : TwoBalls L π A P Q light other n l t H H' m m' σ σ' O O' μ μ') :
    Linked L π A P Q light other n l t H H' :=
  ⟨d.first.input d.small d.orbit,d.second.input d.big d.orbit',d.span,d.dim,d.fine⟩
end Growth.OrbitConclusion
end
@[expose] public noncomputable section
namespace Growth.OrbitConclusion
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  [Nontrivial E] {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
open TraceWords
variable {F Γ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Group Γ] [MulAction Γ F] {B : ℕ → Set Γ}
  {M : Submodule ℝ F} {ν : Γ →* G} {T : Finset G}
  {J K b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
open JoinedWindows
variable {C S : Finset G}
open SecondCap OrderSum TwoWindow TraceInput
variable {light other : Λ → ℝ → Prop} {H' : ℝ} {l : ℕ} {Q : Submodule ℝ E}
  {u : Rot E → Λ}
open UsingOrbits
variable {m' : ℕ} {O' : Finset (Rot E)} {μ' : Law E} {σ' : ℝ}
theorem excludes (d : TwoBalls L π A P Q light other n l t H H' m m' σ σ' O O' μ μ')
    (s₀ : Section L π A Y u n) (vol : exp H ≤ (Y.card:ℝ))
    (p : Pick L π v (10*n))
    (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (c₀ : AffineWindow.Available B U₀ M ν C (Steps t 444000) k t) :
    ¬ MatchedLabels.Compatible C L π t :=
  OrderConclusion.excludes (linked d) (d.first.supply d.orbit) s₀ vol
    (narrow d.first.action d.first.pos d.first.tall) p
    (UsingOrbits.restrict d.first.law d.first.tall) up c₀

theorem excludes_all (d : TwoBalls L π A P Q light other n l t H H' m m' σ σ' O O' μ μ')
    (s₀ : Section L π A Y u n) (vol : exp H ≤ (Y.card:ℝ))
    (p : Pick L π v (10*n))
    (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (aff : AffineWindow.Input B U₀ M ν S T b k (Steps t 444000) t)
    (matchLabels : ∀ C, S ⊆ C → C.Nonempty →
      AffineWindow.Available B U₀ M ν C (Steps t 444000) k t →
      MatchedLabels.Compatible C L π t) : False :=
  OrderConclusion.excludes_all (linked d) (d.first.supply d.orbit) s₀ vol
    (narrow d.first.action d.first.pos d.first.tall) p
    (UsingOrbits.restrict d.first.law d.first.tall) up aff matchLabels
end Growth.OrbitConclusion
end

/- Growth project. Projected trace energy forces a small total dimension in large bands.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LightBands
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
def cutoff (d : ℕ) (t j : ℝ) := ⌈(d:ℝ)*scale t (10-j)⌉₊

def cost : ℝ := 1/10^60

def Low (X : Rot E) (t j : ℝ) : Prop :=
  ((bandLoss (angleBand X) (cutoff (finrank ℝ E) t j)).card:ℝ) ≤ cost*dR E

def Light (A : Λ →* Rot E) (t : ℝ) (z : Λ) (j : ℝ) := Low (A z) t j

def High (P : Submodule ℝ E) : Prop :=
  dR E-realTr P.starProjection ≤ cost/4*dR E

theorem cost_pos : 0 < cost := by unfold cost;positivity

theorem high_one (ht : 1000000000000 ≤ t) :
    10^90 ≤ scale t 1 := by
  have hh : 10^9 ≤ scale t (1/10) := by
    unfold scale
    linarith only [Real.add_one_le_exp (1/10*t),ht]
  have r := pow_le_pow_left₀ (by norm_num) hh 10
  rw [scale_mul] at r
  norm_num at r ⊢
  exact r

theorem strong (ht : 1000000000000 ≤ t) (hc : c ≤ 10^90) (gap : x+1 ≤ y) :
    c*scale t x ≤ scale t y := by
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (hc.trans (high_one ht)) (scale_pos ..).le).trans ?_
  rw [←scale_add]
  exact scale_mono (positive ht).le gap

theorem cutoff_size (s : Size t d) (_lo : 250000 ≤ j) (hi : j ≤ 750000) :
    0 < cutoff d t j ∧ (cutoff d t j:ℝ) ≤ scale t (3000012-j) := by
  have dp := (scale_pos ..).trans_le s.lower
  have large : 1 ≤ (d:ℝ)*scale t (10-j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right s.lower (scale_pos ..).le)
    rw [←scale_add]
    exact one_scale (positive s.clock).le (by linarith)
  refine ⟨Nat.ceil_pos.mpr (by linarith),?_⟩
  have c : (cutoff d t j:ℝ) < d*scale t (10-j)+1 := Nat.ceil_lt_add_one (by
    exact mul_nonneg dp.le (scale_pos ..).le)
  have l := mul_le_mul_of_nonneg_right s.upper (scale_pos t (10-j)).le
  rw [←scale_add] at l
  linarith only [c,large,l,double_scale (show 2 ≤ t by linarith [s.clock])
    (by linarith : 3000001 + (10-j)+1 ≤ 3000012-j)]
end Growth.LightBands
end
@[expose] public noncomputable section
namespace Growth.LightBands
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
theorem traces (s : Size t (finrank ℝ E)) (high : High P)
    (lo : 250000 ≤ j) (hi : j ≤ 750000)
    (large : scale t j ≤ 2*(k:ℝ)) (upper : k ≤ finrank ℝ E)
    (energy : (∑ i ∈ range k, tau (P.starProjection*op (X^i))^2) ≤ scale t 5) :
    Low X t j := by
  have pk : 0 < k := by
    have h : 0 < (k:ℝ) := by linarith only [scale_pos t j,large]
    exact_mod_cast h
  have big := cutoff_size s lo hi
  have p : 0 < dR E := (scale_pos ..).trans_le s.lower
  have product : dR E*scale t 10 ≤ (2*k:ℝ)*cutoff (finrank ℝ E) t j := by
    have h : dR E*scale t (10-j) ≤ (cutoff (finrank ℝ E) t j:ℝ) := Nat.le_ceil _
    refine le_trans ?_ (mul_le_mul large h (mul_nonneg p.le (scale_pos ..).le) (by positivity))
    rw [mul_left_comm,←scale_add,show j+(10-j) = 10 by ring]
  have rate : scale t 5 ≤ cost/32*scale t 10 := by
    unfold cost
    linarith only [strong s.clock (by norm_num : (10:ℝ)^62 ≤ 10^90)
      (by norm_num : (5:ℝ)+1 ≤ 10),scale_pos t 10]
  have goal : dR E * (∑ i ∈ range k, tau (P.starProjection*op (X^i))^2) ≤
      cost/16*k*cutoff (finrank ℝ E) t j := by
    refine (mul_le_mul_of_nonneg_left (energy.trans rate) p.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left product cost_pos.le]
  exact (angle_band_loss pk upper big.1 (show dR E-realTr P.starProjection ≤
    cost/4*dR E from high) goal).trans_eq (by ring)

theorem test [Nontrivial E] (s : Size t (finrank ℝ E)) (high : High P)
    (lo : 250000 ≤ j) (hi : j ≤ 750000) (q : TraceInput.quiet P A t z j) :
    Light A t z j := by
  have l : scale t j ≤ 2*(Steps t j:ℝ) := by
    unfold Steps
    linarith only [Nat.lt_floor_add_one (scale t j),wide s.clock (by linarith : 1 ≤ j)]
  have u : Steps t j ≤ finrank ℝ E := by
    have h : (Steps t j:ℝ) ≤ scale t j := Nat.floor_le (scale_pos ..).le
    exact_mod_cast h.trans ((scale_mono (positive s.clock).le (by linarith : j ≤ 2999999)).trans s.lower)
  apply traces s high lo hi l u
  have h := clean_start q (TraceInput.unit P A (z^0))
  simp only [TraceInput.score,mark,map_pow A] at h
  exact h.trans (by linarith only [wide s.clock (by norm_num : (1:ℝ) ≤ 5)])
end Growth.LightBands
end

/- Growth project. Short comparison laws with an adjustable precision.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.WordScales
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open ContinuousLinearMap InnerProductSpace
open scoped commutatorElement
open LightBands
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
variable {v y₀ : ℕ} {c₁ ε : ℝ} {Z D₁ : Finset (Rot E)} {V₀ : Set (Rot E)}
def stepCount (t a : ℝ) := ⌈exp (scale t a)⌉₊
def error (t a : ℝ) := (stepCount t a:ℝ)⁻¹

theorem pos (t a : ℝ) : 0 < stepCount t a := Nat.ceil_pos.mpr (exp_pos _)

theorem ep (t a : ℝ) : 0 < error t a := inv_pos.mpr (Nat.cast_pos.mpr (pos ..))

theorem lo (t a : ℝ) : exp (scale t a) ≤ (stepCount t a:ℝ) := Nat.le_ceil _

theorem hi (ht : 1000000000000 ≤ t) (p : 0 ≤ a) : (stepCount t a:ℝ) ≤ exp (2*scale t a) := by
  have l : (stepCount t a:ℝ) < exp (scale t a) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  rw [two_mul,Real.exp_add]
  have h := one_scale (positive ht).le p
  nlinarith only [h,l,Real.add_one_le_exp (scale t a)]

theorem order (ht : 1000000000000 ≤ t) (l : a ≤ b) : stepCount t a ≤ stepCount t b :=
  Nat.ceil_mono (exp_le_exp.mpr (scale_mono (positive ht).le l))

theorem antitone (ht : 1000000000000 ≤ t) (l : a ≤ b) : error t b ≤ error t a := by
  apply inv_anti₀ (Nat.cast_pos.mpr (pos ..))
  exact_mod_cast order ht l

theorem eu (t a : ℝ) : error t a ≤ exp (-scale t a) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (exp_pos _) (lo ..)

theorem bound (ht : 1000000000000 ≤ t) (low : 2 ≤ a)
    (upper : b ≤ 1000000000) : scale t b ≤ (stepCount t a:ℝ) := by
  refine le_trans ?_ (lo ..)
  apply exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right upper (positive ht).le).trans
    ((LogCosts.charge ht).trans (scale_mono (positive ht).le low))

theorem huge (ht : 1000000000000 ≤ t) (low : 2 ≤ a) :
    1000000000000 ≤ stepCount t a := by
  have l := (wide ht (by norm_num : (1:ℝ) ≤ 1)).trans (bound ht low (by norm_num))
  exact_mod_cast l

theorem dim (s : Size t d) (low : 2 ≤ a) : d ≤ stepCount t a := by
  exact_mod_cast s.upper.trans (bound s.clock low (by norm_num))

theorem power (ht : 1000000000000 ≤ t) (p : 0 ≤ a) (l : a+1 ≤ b)
    (k : ℕ) (sm : k ≤ 100000000000) :
    stepCount t a ^ k ≤ stepCount t b := by
  have r : ((stepCount t a:ℝ))^k ≤ exp (scale t b) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hi ht p) _).trans ?_
    rw [←Real.exp_nat_mul,←mul_assoc]
    have h : (k:ℝ) ≤ 100000000000 := by exact_mod_cast sm
    exact exp_le_exp.mpr (enlarge ht (by linarith only [h]) l).le
  exact_mod_cast r.trans (lo _ _)

theorem save (ht : 1000000000000 ≤ t) (p : 2 ≤ a) (l : a+1 ≤ b)
    (k : ℕ) (sm : k ≤ 1000000000) :
    (stepCount t a:ℝ)^k*error t b ≤ error t a := by
  have v : 0 < (stepCount t a:ℝ) := Nat.cast_pos.mpr (pos ..)
  have u : 0 < (stepCount t b:ℝ) := Nat.cast_pos.mpr (pos ..)
  unfold error
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ u v,one_mul,←pow_succ]
  exact_mod_cast power ht (by linarith only [p]) l (k+1) (by omega)

theorem fast (ht : 1000000000000 ≤ t) (p : 2 ≤ a) (l : a+1 ≤ b)
    (h : c ≤ 1000000000000) :
    c*error t b ≤ error t a := by
  refine le_trans ?_ (save ht p l 1 (by decide))
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (h.trans (by exact_mod_cast huge ht p)) (ep ..).le

theorem small (ht : 1000000000000 ≤ t) (p : 2 ≤ a)
    (h : b ≤ 1000000000) : error t a ≤ scale t (-b) := by
  rw [scale_neg]
  exact inv_anti₀ (scale_pos ..) (bound ht p h)
end Growth.WordScales
end
@[expose] public noncomputable section
namespace Growth.WordScales
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open ContinuousLinearMap InnerProductSpace
open scoped commutatorElement
open LightBands
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
variable {v y₀ : ℕ} {c₁ ε : ℝ} {Z D₁ : Finset (Rot E)} {V₀ : Set (Rot E)}
theorem compare (ht : 1000000000000 ≤ t) (size : Size t (finrank ℝ E))
    (p : 2 ≤ a) (D : Finset (Rot E)) :
    ∃ law : Law E, law.Short D (stepCount t (a+1)) ∧
      law.Compares D (error t a) (error t a) (error t a) := by
  let j := stepCount t a
  have hj : 1000000000000 ≤ j := huge ht p
  have d : finrank ℝ E ≤ j := dim size p
  have h : 2+error t a ≤ 2^(j+2)*error t a := by
    have v : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
    have b : (j:ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self : j < 2^j).le
    have e : 1 ≤ (j:ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    change 2+(j:ℝ)⁻¹ ≤ 2^(j+2)*(j:ℝ)⁻¹
    rw [←div_eq_mul_inv,←one_div,le_div_iff₀ v,add_mul,div_mul_cancel₀ _ v.ne',pow_add]
    linarith only [b,e]
  have l : j*((j+2)*(finrank ℝ E)^2+0+1) ≤ stepCount t (a+1) := by
    refine le_trans ?_ (power ht (by linarith : 0 ≤ a) le_rfl 6 (by decide))
    change _ ≤ j^6
    have b : j+2 ≤ j^2 := by nlinarith only [hj]
    have c := Nat.mul_le_mul b (Nat.pow_le_pow_left d 2)
    have g : 1 ≤ j^4 := Nat.one_le_pow 4 j (by omega)
    have f : 2*j^4 ≤ j^5 := by
      rw [show 5=4+1 by decide,pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [show 6=5+1 by decide,pow_succ' j 5]
    exact Nat.mul_le_mul_left _ (by linarith only [c,f,g])
  obtain ⟨μ,w,u⟩ := short_law (a:=0) (j:=j) (l:=j+2) (q:=stepCount t (a+1)) D (ep t a) (ep t a) h
    (show 1 ≤ (j:ℝ)*error t a from (mul_inv_cancel₀ (by positivity : (j:ℝ) ≠ 0)).symm.le) l
  rw [pow_zero,inv_one,mul_one] at u
  exact ⟨μ,w,u⟩
end Growth.WordScales
end
@[expose] public noncomputable section
namespace Growth.WordScales
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open ContinuousLinearMap InnerProductSpace
open scoped commutatorElement
open LightBands
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
variable {v y₀ : ℕ} {c₁ ε : ℝ} {Z D₁ : Finset (Rot E)} {V₀ : Set (Rot E)}
def FiniteBalls (L : Λ → ℕ) := ∀ n : ℕ, ∃ B : Finset Λ, ∀ z, z ∈ B ↔ L z ≤ n

def Supported (L : Λ → ℕ) (A : Λ →* Rot E) (q : ℕ) (law : Law E) :=
  ∀ i ∈ law.atoms, ∃ z, L z ≤ q ∧ A z = i.2

def Stable (L : Λ → ℕ) (A : Λ →* Rot E) (n : ℕ) (M : E →L[ℝ] E) (ε : ℝ) :=
  ∀ z, L z ≤ n → commError M (A z) ≤ ε

structure Averaging (L : Λ → ℕ) (A : Λ →* Rot E) (n q : ℕ) (law : Law E) (ε : ℝ) : Prop where
  support : Supported L A q law
  fixes : ∀ M, ‖M‖ ≤ 1 → Stable L A n (law.mean (carryOp M)) ε

omit [FiniteDimensional ℝ E] in
theorem Averaging.twirl (r : Averaging L A n q law ε) (u : ‖M‖ ≤ 1) :
    Stable L A n (BGT.Gap.Power.Rotations.Front.Moving.twirl law M) ε :=
  r.fixes _ (mean_norm _ fun _ => carryOp_bound u _)

omit [FiniteDimensional ℝ E] in
theorem pull (s : Length L) (h : ∀ X ∈ S, ∃ z, L z ≤ n ∧ A z = X)
    (x : U ∈ S^k) : ∃ z, L z ≤ k*n ∧ A z = U := by
  induction k generalizing U with
  | zero =>
    simp only [pow_zero,mem_one] at x
    exact ⟨1,by rw [s.one];omega,(map_one A).trans x.symm⟩
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨V,u,W,v,rfl⟩ := mem_mul.mp x
    obtain ⟨z,l,e⟩ := ih u
    obtain ⟨y,r,f⟩ := h W v
    exact ⟨z*y,by rw [Nat.succ_mul];exact (s.mul _ _).trans (Nat.add_le_add l r),
      by rw [map_mul,e,f]⟩

omit [FiniteDimensional ℝ E] in
theorem letters (s : Length L) (h : ∀ X ∈ S, ∃ z, L z ≤ n ∧ A z = X)
    (a : law.Short S q) : Supported L A (q*n) law := by
  intro i hi
  obtain ⟨x,y⟩ := mem_marks.mp (a hi)
  obtain ⟨z,l,e⟩ := pull s h y
  exact ⟨z,l.trans (Nat.mul_le_mul_right _ x),e⟩

theorem cost (ht : 1000000000000 ≤ t) (p : 2 ≤ a) :
    2*error t a+(1+error t a)*(2*error t a)+2*error t a ≤ 8*error t a := by
  have u : error t a ≤ 1 := inv_le_one_of_one_le₀ (by
    exact_mod_cast (show 1 ≤ stepCount t a by have := huge ht p;omega))
  nlinarith only [u,ep t a]

theorem averaging (size : Size t (finrank ℝ E)) (s : Length L)
    (finite : FiniteBalls L) (A : Λ →* Rot E) (n : ℕ) (p : 2 ≤ a) :
    ∃ law, Averaging L A n (stepCount t (a+1)*n) law (8*error t a) := by
  obtain ⟨B,h⟩ := finite n
  obtain ⟨μ,w,c⟩ := compare size.clock size p (B.image A)
  refine ⟨μ,letters s ?_ w,?_⟩
  · intro U hu
    obtain ⟨z,l,rfl⟩ := mem_image.mp hu
    exact ⟨z,(h _).mp l,rfl⟩
  intro M u z l
  exact (carryOp_fix u c (ep ..).le (ep ..).le _ (mem_image_of_mem _ ((h _).mpr l))).trans
    (cost size.clock p)
end Growth.WordScales
end
@[expose] public noncomputable section
namespace Growth.WordScales
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open ContinuousLinearMap InnerProductSpace
open scoped commutatorElement
open LightBands
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
variable {v y₀ : ℕ} {c₁ ε : ℝ} {Z D₁ : Finset (Rot E)} {V₀ : Set (Rot E)}
theorem product (ht : 1000000000000 ≤ t) (p : 0 ≤ a) (l : a ≤ b) (gap : b+1 ≤ c) :
    stepCount t a*stepCount t b ≤ stepCount t c := by
  refine le_trans ?_ (power ht (by linarith : 0 ≤ b) gap 2 (by decide))
  rw [sq]
  exact Nat.mul_le_mul_right _ (order ht l)

theorem combine (ht : 1000000000000 ≤ t) (p : 0 ≤ b) (l : b ≤ a) (gap : a+1 ≤ c) :
    stepCount t a*(stepCount t b*n) ≤ stepCount t c*n := by
  rw [←Nat.mul_assoc,Nat.mul_comm (stepCount t a)]
  exact Nat.mul_le_mul_right _ (product ht p l gap)

theorem weakened (ht : 1000000000000 ≤ t) (l : a+1 ≤ b) :
    error t b ≤ error t a := antitone ht (by linarith)

theorem offset (ht : 1000000000000 ≤ t) (p : 2 ≤ a) (l : a+1 ≤ b) :
    stepCount t a * error t b ≤ error t a := by
  rw [←pow_one (stepCount t a:ℝ)]
  exact save ht p l 1 (by decide)

theorem rate (ht : 1000000000000 ≤ t) (a : ℝ) :
    stepCount t a ≤ stepCount t (a+1) := order ht (by linarith)
end Growth.WordScales
end

/- Growth project. Large projections with two levels of almost commutation.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.WordScreens
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open ContinuousLinearMap InnerProductSpace
open scoped commutatorElement
open LightBands
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
variable {v y₀ : ℕ} {c₁ ε : ℝ} {Z D₁ : Finset (Rot E)} {V₀ : Set (Rot E)}
open WordScales
open BGT.Gap.Power.Rotations.Front (together jointAtoms together_eval)
variable {ν : Law E} {l s r₀ q₀ : ℕ} {δ : ℝ}
omit [FiniteDimensional ℝ E] in
theorem product (v : Length L) (u : Supported L A n μ) (w : Supported L A l ν) :
    Supported L A (n+l) (together μ ν) := by
  intro z hz
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp (show z ∈ jointAtoms μ ν from hz)
  obtain ⟨x,f,a⟩ := u _ (mem_product.mp h).1
  obtain ⟨y,g,b⟩ := w _ (mem_product.mp h).2
  exact ⟨x*y,(v.mul ..).trans (Nat.add_le_add f g),by rw [map_mul,a,b];rfl⟩

theorem twice (Q : Submodule ℝ E)
    (first : Averaging L A n q ν ε) (second : Averaging L A l r μ δ)
    (le : r ≤ n) :
    Stable L A n ((together μ ν).mean (tilted Q)) (3*ε) ∧
    Stable L A l ((together μ ν).mean (tilted Q)) δ := by
  have g : Stable L A n (ν.mean (tilted Q)) ε := first.fixes _ Q.starProjection_norm_le
  have close := stable_conjugate (μ:=μ) (M:=ν.mean (tilted Q)) (ε:=ε) (by
    intro i hi
    obtain ⟨z,a,b⟩ := second.support _ hi
    rw [←b]
    exact g z (a.trans le))
  have key : (together μ ν).mean (tilted Q) = μ.mean (carryOp (ν.mean (tilted Q))) := by
    rw [together_eval]
    exact congrArg μ.mean (funext (fun U => carryOp_mean ν Q.starProjection U))
  rw [key]
  exact ⟨fun z h => near_conjugate close (g _ h),
    second.fixes _ (mean_norm ν (tilted_bound Q))⟩

theorem both (finite : FiniteBalls L) (law : Law E) (Q : Submodule ℝ E)
    (gp : 0 < δ) (fit : dR E*δ ≤ 1/4)
    (fix : Stable L A n (law.mean (tilted Q)) ε)
    (room : dR E^2*(δ⁻¹*ε) ≤ a)
    (fine : Stable L A l (law.mean (tilted Q)) b) (cost : dR E^2*(δ⁻¹*b) ≤ c) :
    ∃ P, Screen Q P law ∧ Stable L A n P.starProjection a ∧
      Stable L A l P.starProjection c := by
  obtain ⟨U,u⟩ := finite n
  obtain ⟨V,v⟩ := finite l
  have p : Fixed (U.image A) id (law.mean (tilted Q)) ε := by
    intro X h
    obtain ⟨x,e,rfl⟩ := mem_image.mp h
    exact fix _ ((u _).mp e)
  have r : Fixed (V.image A) id (law.mean (tilted Q)) b := by
    intro X h
    obtain ⟨x,e,rfl⟩ := mem_image.mp h
    exact fine _ ((v _).mp e)
  obtain ⟨P,s,x,y⟩ := screen_twice law Q gp fit p room r cost
  exact ⟨P,s,fun z h => x _ (mem_image_of_mem _ ((u _).mpr h)),
    fun z h => y _ (mem_image_of_mem _ ((v _).mpr h))⟩
end Growth.WordScreens
end
@[expose] public noncomputable section
namespace Growth.WordScreens
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open ContinuousLinearMap InnerProductSpace
open scoped commutatorElement
open LightBands
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
variable {v y₀ : ℕ} {c₁ ε : ℝ} {Z D₁ : Finset (Rot E)} {V₀ : Set (Rot E)}
open WordScales
open BGT.Gap.Power.Rotations.Front (together jointAtoms together_eval)
variable {ν : Law E} {l s r₀ q₀ : ℕ} {δ : ℝ}
omit [FiniteDimensional ℝ E] in
theorem fit (h : Size t (finrank ℝ E)) :
    dR E*error t 10 ≤ 1/4 := by
  have d : dR E ≤ (stepCount t 2:ℝ) := by
    unfold dR;exact_mod_cast dim h (by norm_num : (2:ℝ) ≤ 2)
  have k : (4:ℝ) ≤ stepCount t 2 := by
    exact_mod_cast (by have := huge h.clock (le_refl 2);omega : 4 ≤ stepCount t 2)
  have v := mul_le_mul_of_nonneg_right d (ep t 10).le
  have j := offset h.clock (le_refl 2) (by norm_num : (2:ℝ)+1 ≤ 10)
  have u : error t 2 ≤ 1/4 := by rw [one_div];exact inv_anti₀ (by norm_num) k
  exact v.trans (j.trans u)

omit [FiniteDimensional ℝ E] in
theorem screen_cost (h : Size t (finrank ℝ E)) (p : 10 ≤ a) (le : a+1 ≤ b)
    (c₀ : c ≤ 24) :
    dR E^2*((error t 10)⁻¹*(c*error t b)) ≤ error t a := by
  have d : dR E ≤ (stepCount t a:ℝ) := by
    unfold dR;exact_mod_cast dim h (by linarith : 2 ≤ a)
  have k : (24:ℝ) ≤ stepCount t a := by
    exact_mod_cast (by have := huge h.clock (by linarith : 2 ≤ a);omega : 24 ≤ stepCount t a)
  have s : (error t 10)⁻¹ ≤ (stepCount t a:ℝ) := by
    rw [error,inv_inv]
    exact_mod_cast WordScales.order h.clock p
  have g := mul_le_mul (pow_le_pow_left₀ (dR_nonneg _) d 2) s
    (inv_nonneg.mpr (ep ..).le) (by positivity)
  have f := mul_le_mul_of_nonneg_left (c₀.trans k) (show 0 ≤ dR E^2*(error t 10)⁻¹ from
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (ep ..).le))
  have w := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) (stepCount t a))
  refine le_trans ?_ (save h.clock (by linarith : 2 ≤ a) le 4 (by decide))
  linarith only [mul_le_mul_of_nonneg_right (f.trans w) (ep t b).le]

def Limited (L : Λ → ℕ) (A : Λ →* Rot E) (P Q : Submodule ℝ E) (l : ℕ) (t : ℝ) :=
  ∃ μ, Screen Q P μ ∧ Supported L A (stepCount t 80*l) μ

theorem choose (h : Size t (finrank ℝ E)) (len : Length L)
    (finite : FiniteBalls L) (A : Λ →* Rot E) (Q : Submodule ℝ E)
    (gap : stepCount t 980000*n ≤ l) :
    ∃ P, Limited L A P Q l t ∧
      Stable L A (stepCount t 40*l) P.starProjection (error t 30) ∧
      Stable L A (stepCount t 40*n) P.starProjection (error t 970000) := by
  obtain ⟨ν,v⟩ := averaging h len finite A (stepCount t 40*l) (by norm_num : (2:ℝ) ≤ 70)
  obtain ⟨μ,w⟩ := averaging h len finite A (stepCount t 40*n) (by norm_num : (2:ℝ) ≤ 975000)
  have a := h.clock
  have le := (combine (n:=n) a (by norm_num : (0:ℝ) ≤ 40)
    (by norm_num : (40:ℝ) ≤ 975000+1) (by norm_num : (975000:ℝ)+1+1 ≤ 980000)).trans gap
  have c : l ≤ stepCount t 40*l := Nat.le_mul_of_pos_left _ (pos ..)
  obtain ⟨x,y⟩ := twice Q v w (le.trans c)
  rw [←mul_assoc] at x
  obtain ⟨P,u,j,k⟩ := both finite _ Q (ep ..) (fit h) x
    (screen_cost h (by norm_num : (10:ℝ) ≤ 30) (by norm_num) (by norm_num)) y
    (screen_cost h (by norm_num : (10:ℝ) ≤ 970000) (by norm_num) (by norm_num))
  have p := product len w.support v.support
  refine ⟨P,⟨_,u,?_⟩,j,k⟩
  intro i hi
  obtain ⟨z,r,e⟩ := p _ hi
  refine ⟨z,?_,e⟩
  have b := combine (n:=l) a (by norm_num : (0:ℝ) ≤ 40)
    (by norm_num : (40:ℝ) ≤ 70+1) (by norm_num : (70:ℝ)+1+1 ≤ 79)
  have g := WordScales.power a (by norm_num : (0:ℝ) ≤ 79) (by norm_num : (79:ℝ)+1 ≤ 80) 2 (by decide)
  have m : 2*stepCount t 79 ≤ stepCount t 80 := by
    rw [sq] at g
    exact (Nat.mul_le_mul_right _ (by have := huge a (by norm_num : (2:ℝ) ≤ 79);omega)).trans g
  have i : l ≤ stepCount t 79*l := Nat.le_mul_of_pos_left _ (pos ..)
  linarith only [le,b,r,i,Nat.mul_le_mul_right l m]
end Growth.WordScreens
end

/- Growth project. The entry counts and the sampling and length budgets.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BandNumbers
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Front.Moving BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z j u A i m x y h q v p : ℕ}
def label (d : ℕ) := 10^124*d
def samples (u : ℕ) := 10^252*u^2

structure Room (s R B d : ℕ) : Prop where
  big : 10^300 ≤ s
  deep : 10^126 ≤ R
  base : B = s^R
  low : 0 < d
  dim : d ≤ 2^(s^2)

theorem Room.wide (a : Room s R B d) : s ≤ B ∧ 10^300 ≤ B ∧ 5*s^2 ≤ B := by
  have r := a.deep
  have b := a.big
  have k : s ≤ B := a.base.symm ▸ Nat.le_self_pow (by omega : R ≠ 0) s
  refine ⟨k,b.trans k,?_⟩
  refine le_trans (Nat.mul_le_mul_right _ (by omega : 5 ≤ s)) ?_
  rw [←pow_succ',a.base]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem values (dp : 0 < d) :
    0 < label d ∧ (d:ℝ) ≤ label d * (1/10^124:ℝ) ∧
      (label d:ℝ) ≤ (label d:ℝ)^2*(1/10^60:ℝ) ∧
      (d:ℝ) ≤ (label d:ℝ)^2*(27*(1/10^60:ℝ)) := by
  have p : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have k : (d:ℝ) ≤ (d:ℝ)^2 := le_self_pow₀ p (by decide)
  unfold label
  push_cast
  exact ⟨by positivity,by linarith only [],by linarith only [k,p],by linarith only [k,p]⟩

theorem Room.entry (a : Room s R B d) :
    8*(label d+1)*label d+1 ≤ 2^B := by
  have g := a.big
  have f : s ≤ 2^(s^2) :=
    (Nat.lt_two_pow_self : s < 2^s).le.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have x : label d ≤ 2^(2*s^2) := by
    unfold label
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (le_trans (by omega : 10^124 ≤ s) f) a.dim
  have m : 8*(label d+1)*label d+1 ≤ 17*(label d)^2 := by
    nlinarith only [(values a.low).1]
  refine m.trans ((Nat.mul_le_mul ((show 17 ≤ s by omega).trans f)
    (Nat.pow_le_pow_left x 2)).trans ?_)
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := a.wide;omega)
end Growth.BandNumbers
end
@[expose] public noncomputable section
namespace Growth.BandNumbers
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Front.Moving BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z j u A i m x y h q v p : ℕ}
theorem Room.cost (a : Room s R B d) (inc : d*B^3 ≤ B^A) :
    2*(2^(0*4)*(8*(label d+1)*label d+1)^label d) < 2^(B^A) := by
  have h := a.wide
  have g : label d ≤ B*d := Nat.mul_le_mul_right _ (by omega)
  have v : 3 ≤ B := by omega
  have p : 0 < d*B^2 := by have := a.low;positivity
  have q : B*label d+1 < d*B^3 := by
    have l := Nat.mul_le_mul_right (d*B^2) v
    linarith only [Nat.mul_le_mul_left B g,l,p]
  rw [zero_mul,pow_zero,one_mul]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.entry _))
  rw [←pow_mul,←pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (q.trans_le inc)

theorem Room.last (a : Room s R B d) (A : ℕ) :
    2^(0*4)*(8*label d+1)^(d^2) < 2^(B^(A+4*B+2)) := by
  have h := a.wide
  have v : 2 ≤ B := by omega
  have u : 8*label d+1 ≤ 8*(label d+1)*label d+1 := by nlinarith
  have dp : d ≤ B^B := a.dim.trans ((Nat.pow_le_pow_left v _).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [zero_mul,pow_zero,one_mul]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (u.trans a.entry) _)
  rw [←pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dp _)) ?_
  rw [←pow_mul,←pow_succ']
  exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem sample_enough (l : ℕ) : 128*(l:ℝ)^2 ≤ samples l*(1/10^124:ℝ)^2 := by
  unfold samples
  push_cast
  linarith only [sq_nonneg (l:ℝ)]

theorem degree (a : Room s R B d) :
    ∃ e, d^2 ≤ 2^(2^e) ∧ (2*samples (2^e))^(2*10^121) ≤ B ∧
      10^121*(1+4*(2^e+8)) ≤ B := by
  have g := a.big
  have r := a.deep
  let e := Nat.log 2 (2*s^2)+1
  have u : 2*s^2 ≤ 2^e := (Nat.lt_pow_succ_log_self (by decide) _).le
  have l : 2^e ≤ 4*s^2 := by
    unfold e
    rw [pow_succ]
    have p : 0 < s := by omega
    have h := Nat.pow_log_le_self 2 (show 2*s^2 ≠ 0 by positivity)
    omega
  refine ⟨e,?_,?_,?_⟩
  · refine (Nat.pow_le_pow_left a.dim 2).trans ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have v : 2*samples (2^e) ≤ s^5 := by
      unfold samples
      have f : 32*10^252 ≤ s := by omega
      linarith only [Nat.pow_le_pow_left l 2,Nat.mul_le_mul_right (s^4) f]
    refine (Nat.pow_le_pow_left v _).trans ?_
    rw [←pow_mul,a.base]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · have v : 10^121*(1+4*(2^e+8)) ≤ s^3 := by
      have f : 50*10^121 ≤ s := by omega
      have m : 1 ≤ s^2 := Nat.one_le_pow 2 s (by omega)
      linarith only [l,m,Nat.mul_le_mul_right (s^2) f]
    rw [a.base]
    exact v.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem pulse : (2*Growth.Sieve.Phases.pulse 8)^2 ≤ (1/10^60:ℝ) := by
  norm_num [Growth.Sieve.Phases.pulse]
end Growth.BandNumbers
end
@[expose] public noncomputable section
namespace Growth.BandNumbers
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Front.Moving BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z j u A i m x y h q v p : ℕ}
theorem span (b : 3 ≤ B) (a : 1 ≤ A) :
    (4^B*2^(B^A))^B ≤ 2^(B^(A+2)) := by
  have f : B ≤ B^A := Nat.le_self_pow (by omega) _
  rw [show 4 = (2:ℕ)^2 by decide,←pow_mul,←pow_add,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.mul_le_mul_right (B^A) b
  rw [pow_succ,pow_succ]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_comm (B^A)]
  omega

theorem saving (y : (2*samples u)^(2*10^121) ≤ B) (A : ℕ) :
    (2*samples u)^(2*10^121)*B^A ≤ B^(A+2) := by
  rw [pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (y.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
end Growth.BandNumbers
end

/- Growth project. Paying for every cover of an individual projected band.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BandIndices
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open Growth.Uniform BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z j u A i m x y h q v p : ℕ}
structure Prior (E D T : ℕ) : Prop where
  pos : 0 < E
  ratio : 29999999*E ≤ 10000000*D
  covers : ∀ a ≥ T, Local E D a

structure Mesh (E D Q : ℕ) : Prop where
  range : (D+E+10)^2 ≤ Q
  pos : 0 < E
  ratio : 29999999*E ≤ 10000000*D

theorem Mesh.large (h : Mesh E D Q) : 0 < D ∧ D + E + 10 ≤ Q := by
  have d : 0 < D := by have := h.ratio;have := h.pos;omega
  exact ⟨d,(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h.range⟩

def charge (z : ℕ) := 4000050-4*z/3
def start (Q z : ℕ) := Q*charge z

theorem rate (lo : 250000 ≤ z) (hi : z ≤ 750000) :
    3000050 ≤ charge z ∧ charge z ≤ 4000050 ∧
    4*(3000014-z)+6 ≤ 3*charge z ∧ 3*charge z + 12 ≤ 3*4000060-4*(z+1) := by
  unfold charge;omega

theorem floor_u (p : 0 < D) :
    x ≤ (x/D+1)*D ∧ (x/D+1)*D ≤ x+D := by
  have l := Nat.div_mul_le_self x D
  have b := Nat.mod_add_div x D
  have k := Nat.mod_lt x p
  rw [Nat.mul_comm D] at b
  rw [Nat.add_mul,one_mul]
  omega

theorem first (h : Mesh E D Q) (lo : 250000 ≤ z) (hi : z ≤ 750000) :
    ∃ k, 0 < k ∧ Q*(3000014-z) ≤ k*D ∧ k*E ≤ 940000*Q ∧
      k*(D+E) ≤ start Q z := by
  let x := 3000014-z
  let k := Q*x/D+1
  have q := h.large
  have l : Q*x ≤ k*D ∧ k*D ≤ Q*x+D := floor_u q.1
  have a : Q*x ≤ Q*2750014 := Nat.mul_le_mul_left Q (by unfold x;omega)
  have b : 4*(Q*x)+6*Q ≤ 3*start Q z := by
    unfold start x
    linarith only [Nat.mul_le_mul_left Q (rate lo hi).2.2.1]
  have v : 29999999*(k*E) ≤ 10000000*(k*D) := by
    linarith only [Nat.mul_le_mul_left k h.ratio]
  refine ⟨k,Nat.succ_pos _,l.1,by omega,?_⟩
  rw [Nat.mul_add]
  omega
end Growth.BandIndices
end
@[expose] public noncomputable section
namespace Growth.BandIndices
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open Growth.Uniform BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z j u A i m x y h q v p : ℕ}
theorem second (h : Mesh E D Q) (lo : Q ≤ A) (ok : k*(D+E) ≤ A) :
    ∃ m, k ≤ m ∧ m*(D+E) ≤ A ∧ A+6 ≤ m*(D+E+512) := by
  have p := h.large
  have w : 0 < D+E := by omega
  let m := A/(D+E)
  have g : (D+E+10)*(D+E) ≤ A := by
    refine le_trans ?_ (h.range.trans lo)
    rw [sq]
    exact Nat.mul_le_mul_left _ (by omega)
  have l : D+E+10 ≤ m := (Nat.le_div_iff_mul_le w).mpr g
  have a : A ≤ (m+1)*(D+E) := (floor_u w).1
  rw [Nat.add_mul,one_mul] at a
  refine ⟨m,(Nat.le_div_iff_mul_le w).mpr ok,Nat.div_mul_le_self _ _,?_⟩
  rw [Nat.mul_add m (D+E)]
  omega

def period (B Q : ℕ) := 2^(B^(940000*Q))

def Slots (B Q n z : ℕ) : Prop :=
  ∀ i, CoveredProducts (period B Q) n (2^(B^(start Q z+4*i))) (B^(start Q z+4*(i+1)+2))

theorem slots (s : Prior E D T) (size : (D+E+10)^2 ≤ Q) (l : 0 < B)
    (b : T ≤ B) (lo : 250000 ≤ z) (hi : z ≤ 750000)
    (cut : n ≤ B^(Q*(3000014-z))) : Slots B Q n z := by
  intro i
  have g : Mesh E D Q := ⟨size,s.pos,s.ratio⟩
  obtain ⟨k,kp,a,c,f⟩ := first g lo hi
  have ge : Q ≤ start Q z := Nat.le_mul_of_pos_right _ (by have := (rate lo hi).1;omega)
  obtain ⟨m,bm,lm,hm⟩ := second g (k:=k) (A:=start Q z+4*i) (by omega) (by omega)
  have kp' : T ≤ B^k := b.trans (Nat.le_self_pow (by omega) _)
  intro F _ _ _ _ X Y
  refine cover_relax (s.covers (B^k) kp' (B^m) (Nat.pow_le_pow_right l bm)) (by positivity) ?_ ?_ ?_ ?_ X Y
  · unfold period
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right l
      ((Nat.mul_le_mul_left k (Nat.sub_le E 1)).trans c))
  · rw [←pow_mul]
    exact cut.trans (Nat.pow_le_pow_right l a)
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right l lm
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right l (by omega)
end Growth.BandIndices
end

/- Growth project. Budgets for lifting products of band corrections.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BandErrors
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands
variable {plan : BandPlan d k} {δ : ℝ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {e : OrthonormalBasis ι ℝ E} {p : ι → κ} {f g₁ g₂ : BandGroup e p}
  {V W : Finset (BandGroup e p)} {U T : E →L[ℝ] E}
def reach (t : ℝ) := ⌈exp (scale t 950000)⌉₊

def window (n : ℕ) (t : ℝ) := 4*large n t+4*n*reach t

structure Valid (t j : ℝ) (plan : BandPlan d k) : Prop where
  const : plan.c = LightBands.cost
  affordable : (plan.q 0:ℝ) ≤ scale t (4000100-4*j/3)
  short : plan.span ≤ reach t
  exactness : eps t ≤ plan.η
  small : plan.η ≤ 1/10^34

structure World (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (n : ℕ) (t : ℝ) : Prop where
  law : Length L
  size : Size t (finrank ℝ E)
  agree : ∀ x y, L x ≤ window n t → L y ≤ window n t → π x = π y →
    ‖op (A x)-op (A y)‖ ≤ precision t
  separate : ∀ x y, L x ≤ window n t → L y ≤ window n t → π x ≠ π y →
    1/10^22 < ‖frame (op (A x))-frame (op (A y))‖

theorem reach_pos (t : ℝ) : 0 < reach t := Nat.ceil_pos.mpr (exp_pos _)

theorem reach_le (t : ℝ) : (reach t:ℝ) ≤ 2*exp (scale t 950000) := by
  have g : (reach t:ℝ) < exp (scale t 950000) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  linarith only [g,Real.add_one_le_exp (scale t 950000),scale_pos t 950000]

theorem compare (s : Size t d) :
    100*(d:ℝ)^7 * reach t * precision t ≤ eps t := by
  have h := s.clock
  have dp := (scale_pos ..).trans_le s.lower
  have l := OrderWindow.log_size h s.upper dp (by norm_num)
  have bound : 200*(d:ℝ)^7 ≤ exp (scale t 950000) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 200 by norm_num),l,
      wide h (by norm_num : (1:ℝ) ≤ 2),enlarge h (by norm_num : (10:ℝ) ≤ 1000000000000)
        (by norm_num : (2:ℝ)+1 ≤ 950000)]
  unfold precision eps
  have w : 100*(d:ℝ)^7 * reach t ≤ exp (scale t 950000) * exp (scale t 950000) := by
    refine (mul_le_mul_of_nonneg_left (reach_le t) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right bound (exp_pos (scale t 950000)).le]
  refine (mul_le_mul_of_nonneg_right w (exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add]
  apply exp_le_exp.mpr
  linarith only [scale_mono (positive h).le (by norm_num : (950000:ℝ) ≤ 970000),
    enlarge h (by norm_num : (3:ℝ) ≤ 1000000000000) (by norm_num : (970000:ℝ)+1 ≤ 999400)]
end Growth.BandErrors
end
@[expose] public noncomputable section
namespace Growth.BandErrors
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands
variable {plan : BandPlan d k} {δ : ℝ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {e : OrthonormalBasis ι ℝ E} {p : ι → κ} {f g₁ g₂ : BandGroup e p}
  {V W : Finset (BandGroup e p)} {U T : E →L[ℝ] E}
def err (d : ℕ) (t : ℝ) := 8*(d:ℝ)^5 * precision t

theorem err_pos (s : Size t d) : 0 < err d t := by
  have dp := (scale_pos ..).trans_le s.lower
  unfold err precision
  positivity

theorem correction (s : Size t d) (v : Valid t j plan) (l : i ≤ reach t) :
    (d:ℝ)^2 * (i*(2*err d t)) ≤ plan.η/4 := by
  have a := compare s
  have u : (i:ℝ) ≤ reach t := by exact_mod_cast l
  have h := mul_le_mul_of_nonneg_left u (show 0 ≤ 100*(d:ℝ)^7*precision t by
    unfold precision;positivity)
  unfold err
  linarith only [h,a,v.exactness,plan.eta]

theorem first_error (s : Size t d) (v : Valid t j plan) :
    (d:ℝ)^2 * (2*err d t) ≤ plan.η/4 := by
  simpa only [Nat.cast_one,one_mul] using correction s v (show 1 ≤ reach t from reach_pos t)

theorem err_small (s : Size t d) (v : Valid t j plan) :
    err d t < 1 ∧ precision t ≤ plan.η/4 := by
  have a := first_error s v
  have dp : 1 ≤ (d:ℝ) :=
    (one_scale (positive s.clock).le (by norm_num : (0:ℝ) ≤ 2999999)).trans s.lower
  have p : precision t ≤ err d t := by
    have g := one_le_pow₀ (n:=5) dp
    unfold err
    linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ precision t from
      (exp_pos _).le),show 0 ≤ precision t from (exp_pos _).le]
  have q := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) dp)
    (show 0 ≤ 2*err d t by linarith only [err_pos s])
  constructor <;> linarith only [a,q,p,v.small,plan.eta]

theorem World.short (s : World L π A n t) : 2*n + large n t ≤ window n t := by
  have _ := s.size.clock
  have l := Nat.mul_le_mul_left n (show 1 ≤ reach t from reach_pos _)
  unfold window
  rw [mul_assoc 4 n]
  omega

theorem World.blocks (s : World L π A n t) (l : i ≤ reach t) :
    i*(2*n) ≤ window n t := by
  have _ := s.size.clock
  have b := Nat.mul_le_mul_left n l
  unfold window
  rw [mul_assoc 4 n,show i*(2*n) = 2*(n*i) by ring]
  omega
end Growth.BandErrors
end
@[expose] public noncomputable section
namespace Growth.BandErrors
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands
variable {plan : BandPlan d k} {δ : ℝ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {e : OrthonormalBasis ι ℝ E} {p : ι → κ} {f g₁ g₂ : BandGroup e p}
  {V W : Finset (BandGroup e p)} {U T : E →L[ℝ] E}
theorem frame_compare [Nontrivial E] (X Y : Rot E) :
    ‖vec (op X-op Y)‖^2 = dR E*‖frame (op X)-frame (op Y)‖^2 := by
  rw [vec_to_frame,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (dR_nonneg E),frame_sub]

theorem World.same [Nontrivial E] (s : World L π A n t)
    {x y : Λ} (hx : L x ≤ window n t) (hy : L y ≤ window n t)
    (a : ‖op (A x)-U‖ ≤ δ) (b : ‖op (A y)-T‖ ≤ δ)
    (tiny : δ ≤ 1/10^34)
    (close : ‖vec (U-T)‖^2 ≤ (27*LightBands.cost)*dR E) : π x = π y := by
  by_contra ne
  have g := s.separate x y hx hy ne
  have l := hs_compare a b
  rw [frame_compare] at l
  have dpos : 0 < dR E := (scale_pos ..).trans_le s.size.lower
  have h := pow_lt_pow_left₀ g (by norm_num) (by decide : 2 ≠ 0)
  have k := pow_le_pow_left₀ ((norm_nonneg _).trans a) tiny 2
  unfold LightBands.cost at close
  linarith only [close,l,mul_lt_mul_of_pos_left h dpos,mul_le_mul_of_nonneg_left k dpos.le,dpos]

theorem World.far [Nontrivial E] (s : World L π A n t)
    {x y : Λ} (hx : L x ≤ window n t) (hy : L y ≤ window n t)
    (a : ‖op (A x)-U‖ ≤ δ) (b : ‖op (A y)-T‖ ≤ δ)
    (tiny : δ ≤ 1/10^34) (sm : u ≤ 1/10^34) (ne : π x ≠ π y) :
    u < ‖U-T‖ := by
  by_contra! l
  apply ne (s.same hx hy a b tiny _)
  have k := pow_le_pow_left₀ (norm_nonneg (U-T)) (l.trans sm) 2
  apply (vec_bound _).trans
  have g := mul_le_mul_of_nonneg_left k (dR_nonneg E)
  unfold LightBands.cost
  change dR E * _ ≤ _
  linarith only [g,dR_nonneg E]

def Relative (L : Λ → ℕ) (A : Λ →* Rot E)
    (V : Finset (BandGroup e p)) (q : ℕ) (δ : ℝ) :=
  ∀ g ∈ V, ∃ u, L u ≤ q ∧ Tracks e p (A u) g δ

omit [FiniteDimensional ℝ E] [DecidableEq ι]

theorem Relative.reverse (h : Relative L A V q δ) (s : Length L) (d : 0 ≤ δ) :
    Relative L A (withReverse V) q δ := by
  intro g t
  rcases mem_insert.mp t with rfl|t
  · exact ⟨1,by rw [s.one];omega,by rw [map_one];exact (Tracks.id _ _).increase d⟩
  rcases mem_union.mp t with t|t
  · exact h _ t
  obtain ⟨f,v,rfl⟩ := Finset.mem_inv.mp t
  obtain ⟨u,i,r⟩ := h f v
  exact ⟨u⁻¹,by rwa [s.inv],by rw [map_inv];exact r.inv⟩

theorem Relative.product (h : Relative L A V q δ) (s : Length L) (i : ℕ) :
    Relative L A (V^i) (i*q) (i*δ) := by
  induction i with
  | zero =>
    intro g t
    simp only [pow_zero,Finset.mem_one] at t
    subst g
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact ⟨1,by rw [s.one],by rw [map_one];exact Tracks.id _ _⟩
  | succ i ih =>
    intro g t
    rw [pow_succ] at t
    obtain ⟨f,a,g,b,rfl⟩ := mem_mul.mp t
    obtain ⟨x,c,u⟩ := ih _ a
    obtain ⟨y,d,v⟩ := h _ b
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ⟨x*y,(s.mul _ _).trans (Nat.add_le_add c d),by rw [map_mul];exact u.mul v⟩
end Growth.BandErrors
end
@[expose] public noncomputable section
namespace Growth.BandErrors
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands
variable {plan : BandPlan d k} {δ : ℝ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {e : OrthonormalBasis ι ℝ E} {p : ι → κ} {f g₁ g₂ : BandGroup e p}
  {V W : Finset (BandGroup e p)} {U T : E →L[ℝ] E}
variable [Nontrivial E] {B : BandPlan (finrank ℝ E) k}

omit [DecidableEq ι] in
theorem local_cap (s : World L π A n t) (v : Valid t j B)
    (r : Relative L A V (2*n) (2*err (finrank ℝ E) t))
    (U : Finset (BandGroup e p)) (sub : U ⊆ V^B.span)
    (sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → B.η < ‖bandOp e p x-bandOp e p y‖)
    (small : ∀ x ∈ U, ∀ y ∈ U, ‖vec (bandOp e p x-bandOp e p y)‖^2 ≤
      (27*B.c)*(finrank ℝ E:ℝ)) :
    U.card ≤ 2^(B.v*4) := by
  have lift (x) (u : x ∈ U) : ∃ y, L y ≤ window n t ∧ ‖op (A y)-bandOp e p x‖ ≤ B.η/4 := by
    obtain ⟨y,hy,w⟩ := r.product s.law B.span x (sub u)
    have ep := err_pos s.size
    exact ⟨y,hy.trans (s.blocks v.short),(w.norm (by positivity)).trans (correction s.size v v.short)⟩
  apply le_trans _ (show 1 ≤ 2^(B.v*4) from Nat.one_le_iff_ne_zero.mpr (by positivity))
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  by_contra ne
  obtain ⟨a,ha,u⟩ := lift x hx
  obtain ⟨b,hb,w⟩ := lift y hy
  have i := small x hx y hy
  rw [v.const] at i
  have f := s.same ha hb u w (by linarith only [v.small]) i
  have z := s.agree a b ha hb f
  have m := matrix_compare ((norm_sub_rev _ _).le.trans u) ((norm_sub_rev _ _).le.trans w)
  linarith only [sep x hx y hy ne,m,z,(err_small s.size v).2,B.eta]

theorem band_card {I : Type} {C : Finset I} {g : I → BandGroup e p} {b : I → Λ}
    (s : World L π A n t) (v : Valid t j B) (dim : Fintype.card ι = finrank ℝ E)
    (miss : ((bandLoss p k).card:ℝ) ≤ B.c*(finrank ℝ E:ℝ))
    (short : ∀ x ∈ C, L (b x) ≤ 2*n)
    (inj : Set.InjOn (π ∘ b) ↑C)
    (fix : ∀ x ∈ C, Tracks e p (A (b x)) (g x) (2*err (finrank ℝ E) t)) :
    C.card < 2^(B.q 0) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [dim];exact finrank_pos)
  have bound (x) (hx : x ∈ C) : L (b x) ≤ window n t :=
    (short _ hx).trans (by linarith only [s.short])
  have near (x) (hx : x ∈ C) : ‖op (A (b x))-bandOp e p (g x)‖ ≤ B.η/4 :=
    ((fix x hx).norm (by have := err_pos s.size;positivity)).trans (first_error s.size v)
  have sep (x) (hx : x ∈ C) (y) (hy : y ∈ C) (ne : x ≠ y) :=
    s.far (bound x hx) (bound y hy) (near x hx) (near y hy) (by linarith only [v.small])
      v.small (fun l => ne (inj hx hy l))
  have i : Set.InjOn g ↑C := by
    intro x hx y hy l
    by_contra ne
    have f := sep x hx y hy ne
    rw [l,sub_self,norm_zero] at f
    exact B.eta.not_gt f
  have r : Relative L A (C.image g) (2*n) (2*err (finrank ℝ E) t) := by
    intro y z
    obtain ⟨x,hx,rfl⟩ := mem_image.mp z
    exact ⟨b x,short _ hx,fix _ hx⟩
  obtain ⟨sub,one,rev⟩ := reverse_in (C.image g)
  rw [←card_image_of_injOn i]
  refine B.ascend dim miss one rev (local_cap s v (r.reverse s.law
    (by have := err_pos s.size;positivity))) sub ?_
  intro x hx y hy ne
  obtain ⟨a,u,rfl⟩ := mem_image.mp hx
  obtain ⟨b,w,rfl⟩ := mem_image.mp hy
  exact sep a u b w (fun h => ne (congrArg g h))
end Growth.BandErrors
end
@[expose] public noncomputable section
namespace Growth.BandErrors
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands
variable {plan : BandPlan d k} {δ : ℝ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {e : OrthonormalBasis ι ℝ E} {p : ι → κ} {f g₁ g₂ : BandGroup e p}
  {V W : Finset (BandGroup e p)} {U T : E →L[ℝ] E}
variable [Nontrivial E] {B : BandPlan (finrank ℝ E) (cutoff (finrank ℝ E) t j)}

theorem fibre (s : World L π A n t) (v : Valid t j B)
    (sec : Section L π A S w n)
    (len : L z ≤ large n t) (light : Light A t z j)
    (sub : F ⊆ S) (ne : F.Nonempty)
    (same : ∀ U ∈ F, ∀ V ∈ F, π (w U*z*(w U)⁻¹) = π (w V*z*(w V)⁻¹)) :
    F.card < 2^(B.q 0) := by
  obtain ⟨Y,hy⟩ := ne
  let b := fun X => (w Y)⁻¹*w X
  have short (X) (hx : X ∈ F) : L (b X) ≤ 2*n := by
    unfold b
    linarith only [s.law.mul (w Y)⁻¹ (w X),s.law.inv (w Y),sec.short _ (sub hy),
      sec.short _ (sub hx)]
  have inj : Set.InjOn (π ∘ b) ↑F := by
    intro X hx Z hz eq
    change π ((w Y)⁻¹*w X) = π ((w Y)⁻¹*w Z) at eq
    rw [map_mul,map_mul] at eq
    exact sec.inject (sub hx) (sub hz) (mul_left_cancel eq)
  have word (X) (hx : X ∈ F) : L (w X*z*(w X)⁻¹) ≤ window n t := by
    linarith only [s.short,s.law.mul (w X*z) (w X)⁻¹,s.law.mul (w X) z,s.law.inv (w X),
      len,sec.short X (sub hx)]
  have act (X) (hx : X ∈ F) :
      ∃ g : BandGroup (angleBasis (A z)) (angleBand (A z)),
        Tracks (angleBasis (A z)) (angleBand (A z)) (A (b X)) g (2*err (finrank ℝ E) t) := by
    have u := s.agree _ _ (word Y hy) (word X hx) (same _ hy _ hx)
    simp only [map_mul A,map_inv A] at u
    have p : 0 < dR E := (scale_pos ..).trans_le s.size.lower
    have a : commError (op (A z)) (A (b X)) ≤ precision t := by
      unfold b
      rw [map_mul,map_inv,conjugate_distance]
      exact u
    exact small_band_action p a le_rfl (err_small s.size v).1
  choose! g fix using act
  refine band_card s v (finrank_eq_card_basis (angleBasis (A z)).toBasis).symm ?_ short inj fix
  rw [v.const]
  exact light

theorem pack_image {I J : Type} {C : Finset I} {f : I → J}
    (h : ∀ F ⊆ C, F.Nonempty → (∀ i ∈ F, ∀ j ∈ F, f i = f j) → F.card < 2^k) :
    C.card ≤ (C.image f).card * 2^k := by
  have w : Set.MapsTo f ↑C ↑(C.image f) := fun x p => mem_image_of_mem _ p
  rw [card_eq_sum_card_fiberwise w,←smul_eq_mul,←Finset.sum_const]
  refine sum_le_sum ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (h (C.filter (fun z => f z = f x)) (filter_subset _ _) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    (fun i hi l hl => (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)).le

theorem many (s : World L π A n t) (v : Valid t j B)
    (sec : Section L π A S w n) (vol : exp H ≤ (S.card:ℝ))
    (len : L z ≤ large n t) (light : Light A t z j) :
    Orbit L π z n H (scale t (4000100-4*j/3)) := by
  let f := fun X => π (w X*z*(w X)⁻¹)
  have bound : S.card ≤ (S.image f).card * 2^(B.q 0) :=
    pack_image (f:=f) fun _ sub ne h => fibre s v sec len light sub ne h
  refine ⟨S.image f,?_,?_⟩
  · have c : (S.card:ℝ) ≤ (S.image f).card * (2:ℝ)^(B.q 0) := by exact_mod_cast bound
    rw [Real.exp_sub,div_le_iff₀ (exp_pos _)]
    refine (vol.trans c).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [←Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) unit_log_two).trans v.affordable
  intro x hx
  obtain ⟨X,h,rfl⟩ := mem_image.mp hx
  exact ⟨w X,sec.short X h,rfl⟩

def Plans (t : ℝ) (d : ℕ) : Prop :=
  ∀ j : ℝ, 250000 ≤ j → j ≤ 750000 → ∃ B : BandPlan d (cutoff d t j), Valid t j B

theorem counts (s : World L π A n t) (r : Plans t (finrank ℝ E))
    (sec : Section L π A S w n) (vol : exp H ≤ (S.card:ℝ)) :
    Orbits L π (Light A t) n t H := by
  intro z len j lo hi light
  obtain ⟨B,v⟩ := r j lo hi
  exact many s v sec vol len light
end Growth.BandErrors
end

/- Growth project. Rounding and precision on the common exponential scale.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BandRounding
open BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Front.Moving BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z u A i m x y h q v p : ℕ}
open LabelCaps LogCosts LightBands BandErrors OrderWindow
variable {t j w : ℝ}
structure Scale (t : ℝ) (Q B : ℕ) : Prop where
  high : 1000000000000 ≤ t
  size : 2 ≤ Q
  big : 3 ≤ B
  lower : ∀ y : ℕ, scale t y ≤ (B^(Q*y):ℕ)
  upper : ∀ y : ℕ, y ≤ 10000000 → ((B^(Q*y):ℕ):ℝ) ≤ scale t (y+1)

theorem root (_ht : 1000000000000 ≤ t) (p : 0 < n) (g : 10000000 ≤ k)
    (w : (k:ℝ)*n ≤ t) :
    ∃ s : ℕ, k ≤ s ∧
      (∀ y : ℕ, scale t y ≤ (s^(n*y):ℕ)) ∧
      ∀ y : ℕ, y ≤ 10000000 → ((s^(n*y):ℕ):ℝ) ≤ scale t (y+1) := by
  let a := t/n
  have np : 0 < (n:ℝ) := by exact_mod_cast p
  have h : (k:ℝ) ≤ a := (le_div_iff₀ np).mpr w
  have f : 0 ≤ a := (Nat.cast_nonneg _).trans h
  let s := ⌈exp a⌉₊
  have l : exp a ≤ (s:ℝ) := Nat.le_ceil _
  have u : (s:ℝ) ≤ exp (a+1) := by
    have v : (s:ℝ) < exp a + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    rw [Real.exp_add]
    linarith only [v,Real.add_one_le_exp a,f,mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp 1) (exp_pos a).le]
  have q : k ≤ s := by
    have b : (k:ℝ) ≤ s := by linarith only [h,l,Real.add_one_le_exp a]
    exact_mod_cast b
  have m (y : ℕ) : ((n*y:ℕ):ℝ)*a = y*t := by
    unfold a
    push_cast
    field_simp
  refine ⟨s,q,?_,?_⟩
  · intro y
    rw [Nat.cast_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le l _)
    rw [←Real.exp_nat_mul,m]
    exact le_rfl
  intro y hy
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) u _).trans ?_
  unfold scale
  rw [←Real.exp_nat_mul,mul_add,m,mul_one]
  have l : ((n*y:ℕ):ℝ) ≤ t := by
    have hh : n*y ≤ k*n := by rw [mul_comm];exact Nat.mul_le_mul_right _ (by omega)
    refine le_trans ?_ w
    exact_mod_cast hh
  apply exp_le_exp.mpr
  linarith only [l]

theorem choose (ht : 1000000000000 ≤ t) (p : 0 < R) (q : 2 ≤ Q) (g : 10000000 ≤ k)
    (w : (k:ℝ)*(R*Q:ℕ) ≤ t) :
    ∃ s : ℕ, k ≤ s ∧ Scale t Q (s^R) := by
  obtain ⟨s,h,l,u⟩ := root ht (by positivity : 0 < R*Q) g w
  refine ⟨s,h,ht,q,le_trans (by omega : 3 ≤ s) (Nat.le_self_pow p.ne' _),?_,?_⟩
  · intro y
    rw [←pow_mul,←mul_assoc]; exact l y
  intro y hy
  rw [←pow_mul,←mul_assoc]
  exact u y hy
end Growth.BandRounding
end
@[expose] public noncomputable section
namespace Growth.BandRounding
open BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Front.Moving BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z u A i m x y h q v p : ℕ}
open LabelCaps LogCosts LightBands BandErrors OrderWindow
variable {t j w : ℝ}
theorem Scale.first (a : Scale t Q B) :
    ((B^(940000*Q+2):ℕ):ℝ) ≤ scale t 940002 := by
  have h : 940000*Q+2 ≤ Q*940001 := by have := a.size;omega
  refine le_trans ?_ (show ((B^(Q*940001):ℕ):ℝ) ≤ scale t 940002 from
    (a.upper 940001 (by decide)).trans_eq (by norm_num))
  exact_mod_cast Nat.pow_le_pow_right (by have := a.big;omega : 0 < B) h

theorem Scale.length (a : Scale t Q B) :
    (2^(B^(940000*Q+2))) ≤ reach t := by
  have tp := (positive a.high).le
  have v : ((2^(B^(940000*Q+2)):ℕ):ℝ) ≤ exp (scale t 950000) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) unit_log_two).trans
      (a.first.trans (scale_mono tp (by norm_num)))
  exact_mod_cast v.trans (Nat.le_ceil _)

theorem Scale.small (a : Scale t Q B) :
    exp (-scale t 960000) ≤ 1/10^90 := by
  have l := (high_one a.high).trans (scale_mono (positive a.high).le
    (by norm_num : (1:ℝ) ≤ 960000))
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [l,Real.add_one_le_exp (scale t 960000)])

theorem Scale.fine (a : Scale t Q B) :
    exp (-scale t 960000) ≤ ((((2^(B^(940000*Q)):ℕ):ℝ))^100)⁻¹ := by
  rw [Real.exp_neg]
  have h := a.big
  apply inv_anti₀ (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.log_le_iff_le_exp (by positivity),
    Real.log_pow,Real.log_pow]
  have g : ((B^(940000*Q):ℕ):ℝ) ≤ scale t 940002 := by
    refine le_trans ?_ a.first
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < B)
      (show 940000*Q ≤ 940000*Q+2 by omega)
  have l := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (B^(940000*Q))) unit_log_two
  norm_num only [Nat.cast_ofNat]
  exact le_trans (mul_le_mul_of_nonneg_left (l.trans g) (by norm_num))
    (strong a.high (by norm_num) (by norm_num))

theorem Scale.precision (a : Scale t Q B) :
    (4^B*(2*exp (-scale t 960000)))^2 ≤ (1/10^124:ℝ)/2 := by
  have k : (B:ℝ) ≤ scale t 940002 := by
    refine le_trans ?_ a.first
    exact_mod_cast Nat.le_self_pow (by omega : 940000*Q+2 ≠ 0) B
  have b : (4:ℝ)^B*(2*exp (-scale t 960000)) ≤ exp (-scale t 1) := by
    rw [←Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_mul (by norm_num) (exp_pos _).ne',Real.log_exp]
    linarith only [k,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show (0:ℝ)<4 by norm_num)) (Nat.cast_nonneg (α:=ℝ) B),unit_log_two,
      scale_mono (positive a.high).le (by norm_num : (1:ℝ) ≤ 940002),
      high_one a.high,strong a.high (by norm_num : (5:ℝ) ≤ 10^90)
        (by norm_num : (940002:ℝ)+1 ≤ 960000)]
  have c : exp (-scale t 1) ≤ 1/10^90 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [high_one a.high,Real.add_one_le_exp (scale t 1)])
  exact (pow_le_pow_left₀ (by positivity) (b.trans c) 2).trans (by norm_num)
end Growth.BandRounding
end
@[expose] public noncomputable section
namespace Growth.BandRounding
open BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Front.Moving BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z u A i m x y h q v p : ℕ}
open LabelCaps LogCosts LightBands BandErrors OrderWindow
variable {t j w : ℝ}
theorem Scale.dim (a : Scale t Q B) (g : Size t d) :
    d ≤ B^(Q*3000001) := by
  have p := a.lower 3000001
  norm_num at p
  exact_mod_cast g.upper.trans p

theorem Scale.little (a : Scale t Q B) (g : Size t d)
    (lo : 250000 ≤ j) (hi : j ≤ 750000) :
    cutoff d t j ≤ B^(Q*(3000014-⌊j⌋₊)) := by
  have h : (⌊j⌋₊:ℝ) ≤ j := Nat.floor_le (by linarith)
  have n : ⌊j⌋₊ ≤ 3000014 := by
    exact_mod_cast (show (⌊j⌋₊:ℝ) ≤ 3000014 by linarith)
  have p : 3000012-j ≤ ((3000014-⌊j⌋₊:ℕ):ℝ) := by
    rw [Nat.cast_sub n];push_cast;linarith
  exact_mod_cast ((cutoff_size g lo hi).2.trans (scale_mono (positive a.high).le p)).trans (a.lower _)

theorem Scale.fee (a : Scale t Q B) (z : ℕ) (h : z ≤ 4000050)
    (fee : 3*(z:ℝ) + 12 ≤ 3*4000060-4*j) :
    ((B^(Q*z+2):ℕ):ℝ) ≤ scale t (4000100-4*j/3) := by
  have r : Q*z+2 ≤ Q*(z+1) := by rw [Nat.mul_add];have := a.size;omega
  have v := a.upper (z+1) (by omega)
  have l : ((B^(Q*z+2):ℕ):ℝ) ≤ (B^(Q*(z+1)):ℕ) := by
    exact_mod_cast Nat.pow_le_pow_right (by have := a.big;omega : 0 < B) r
  refine (l.trans v).trans (scale_mono (positive a.high).le ?_)
  push_cast
  linarith only [fee]

theorem Scale.depth (a : Scale t Q (s^R)) (g : Size t d) (large : R*(Q*3000001) ≤ s) :
    d ≤ 2^(s^2) := by
  refine (a.dim g).trans ?_
  rw [←pow_mul]
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self : s < 2^s).le _).trans ?_
  rw [←pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ large)
end Growth.BandRounding
end

/- Growth project. The direct sum lemma supplies sufficient band plans at every large scale.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BandEstimate
open BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Front.Moving BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z u A i m x y h q v p : ℕ}
open LabelCaps LogCosts LightBands BandErrors OrderWindow
variable {t j w : ℝ}
open BandNumbers BandIndices BandRounding
theorem fit (g : Room s R B d) (a : BandRounding.Scale t Q B)
    (sl : Slots B Q n z) (inc : d*B^3 ≤ B^(BandIndices.start Q z))
    (fee : ((B^(BandIndices.start Q z+2):ℕ):ℝ) ≤ scale t (4000100-4*j/3)) :
    ∃ plan : BandPlan d n, Valid t j plan := by
  let x := BandIndices.start Q z
  obtain ⟨e,l,w,h⟩ := degree g
  obtain ⟨k,b,v,f⟩ := values g.low
  have d₀ : d ≤ 2^(2^e) := (Nat.le_self_pow (by decide) _).trans l
  have p := a.big
  have bq := a.size
  have dp : 0 < B := by omega
  have jp : 0 < samples (2^e) := by unfold samples;positivity
  let plan : BandPlan d n :=
    { a := 1/10^124, b := 1/10^124, c := 1/10^60, η := exp (-scale t 960000)
      t := 10^121, k := label d, j := label d, l := 2^e, e := e
      J := samples (2^e), h := 2^e, z := 8, N := B, p := period B Q
      u := B, w := label d, v := 0
      H := fun i => B^(x+4*i), K := fun i => B^(x+4*i), q := fun i => B^(x+4*i+2)
      hc := by norm_num
      ha := by norm_num
      hb := by norm_num
      small := by norm_num
      many := by norm_num
      budget := b, jk := k, scale := v, dyadic := rfl
      dim := by exact_mod_cast l
      enough := sample_enough _, eta := (exp_pos _).le, pos := jp, blocks := d₀
      fit := h, precision := a.precision
      depth := BandNumbers.pulse, hp := by unfold period;positivity, hw := k, grid := f
      last := g.last x
      cost := fun i _ => g.cost (inc.trans (Nat.pow_le_pow_right dp (Nat.le_add_right _ _)))
      price := fun _ _ => le_rfl
      saving := fun i _ => saving w (x+4*i)
      fine := a.fine
      step := fun i _ => sl i }
  refine ⟨plan,rfl,?_,?_,?_,?_⟩
  · change ((B^(x+4*0+2):ℕ):ℝ) ≤ _
    rw [mul_zero,add_zero]
    exact fee
  · exact (BandNumbers.span p (by omega : 1 ≤ 940000*Q)).trans a.length
  · exact exp_le_exp.mpr (neg_le_neg (scale_mono (positive a.high).le
      (by norm_num : (960000:ℝ) ≤ 970000)))
  exact a.small.trans (by norm_num)

theorem plans (r : Prior E D T) (q : (D+E+10)^2 ≤ Q)
    (g : Room s R B d) (a : BandRounding.Scale t Q B) (lb : T ≤ B)
    (h : Size t d) : Plans t d := by
  intro j lo hi
  let z := ⌊j⌋₊
  have l : 250000 ≤ z := Nat.le_floor (by norm_num;exact lo)
  have lz : (z:ℝ) ≤ j := Nat.floor_le (by linarith)
  have u : z ≤ 750000 := by exact_mod_cast lz.trans hi
  have big := a.big
  have p : 0 < B := by omega
  have r' := BandIndices.rate l u
  have q' := a.size
  have inc : d*B^3 ≤ B^(BandIndices.start Q z) := by
    refine (Nat.mul_le_mul_right _ (a.dim h)).trans ?_
    rw [←pow_add]
    apply Nat.pow_le_pow_right p
    unfold BandIndices.start
    linarith only [Nat.mul_le_mul_left Q r'.1,q']
  have fee : 3*(BandIndices.charge z:ℝ)+12 ≤ 3*4000060-4*j := by
    have g : 3*(BandIndices.charge z)+12+4*(z+1) ≤ 3*4000060 := by omega
    have v : 3*(BandIndices.charge z:ℝ)+12+4*(z+1) ≤ 3*4000060 := by exact_mod_cast g
    linarith only [v,show j < (z:ℝ)+1 from Nat.lt_floor_add_one j]
  exact fit g a (slots r q p lb l u (a.little h lo hi)) inc (a.fee _ r'.2.1 fee)
end Growth.BandEstimate
end
@[expose] public noncomputable section
namespace Growth.BandEstimate
open BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Front.Moving BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z u A i m x y h q v p : ℕ}
open LabelCaps LogCosts LightBands BandErrors OrderWindow
variable {t j w : ℝ}
open BandNumbers BandIndices BandRounding
theorem ample (r : Prior E D T) (q : (D+E+10)^2 ≤ Q)
    (deep : 10^126 ≤ R) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ d, Size t d → Plans t d := by
  let k := 10^300+T+R*(Q*3000001)
  have p : 0 < R := by omega
  have high : 2 ≤ Q := by
    have := (Mesh.large (E:=E) (D:=D) (Q:=Q) ⟨q,r.pos,r.ratio⟩).2
    omega
  refine ⟨(k:ℝ)*(R*Q:ℕ),?_⟩
  intro t ht d size
  obtain ⟨s,l,a⟩ := BandRounding.choose size.clock p high (by unfold k;omega : 10000000 ≤ k) ht
  unfold k at l
  have low : 0 < d := by
    have h := (scale_pos ..).trans_le size.lower
    exact_mod_cast h
  have g : Room s R (s^R) d := ⟨by omega,deep,rfl,low,a.depth size (by omega)⟩
  exact plans r q g a (by have := g.wide;omega) size

theorem eventually (r : Prior E D T) : ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ d, Size t d → Plans t d :=
  ample r (le_refl _) (le_refl _)
end Growth.BandEstimate
end
@[expose] public noncomputable section
namespace Growth.BandEstimate
open BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Front.Moving BGT.Gap.Power.Rotations.Sketch
open Real (exp exp_pos exp_le_exp)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option exponentiation.threshold 2000000000
variable {B C Q R E D T d n s k r z u A i m x y h q v p : ℕ}
open LabelCaps LogCosts LightBands BandErrors OrderWindow
variable {t j w : ℝ}
open BandNumbers BandIndices BandRounding
open BGT.Gap.Power.Rotations.Front Growth.Uniform

theorem prior (seed : Covers 27188000 74767000) (step : Growth.Uniform.Step) :
    ∃ a b T, BandIndices.Prior a b T := by
  let m := 21
  let a := 8*2^m
  let u := 6797*(a+50000)
  let v := 8*(2^m*u)
  have big : 50000 ≤ u := by unfold u;omega
  have dv : 6797 ∣ u := ⟨_,rfl⟩
  have eq : v = a*u := (Nat.mul_assoc 8 (2^m) u).symm
  have room : v ≤ u*u := eq.le.trans (Nat.mul_le_mul_right _ (by unfold u;omega))
  have r := iterate (P:=Covers) (fun _ hn => seed.inflate hn)
    (fun _ _ p q w => move step p q w) m big dv (rfl : v=8*(2^m*u)) room
  obtain ⟨T,h⟩ := r
  exact ⟨Growth.Uniform.E v,nextDim u v,T,by unfold v u a m;decide,by unfold v u a m;decide,h⟩

theorem all_scales (seed : Covers 27188000 74767000) (step : Growth.Uniform.Step) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ d, Size t d → Plans t d := by
  obtain ⟨u,v,T,h⟩ := prior seed step
  exact eventually h
end Growth.BandEstimate
end

/- Growth project. An explicit bound for the number and length of trace-lowering steps.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BiasWalk
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands BandErrors
variable {r₀ M : ℕ} {f : Λ → ℝ} {x₀ : Λ}
def Next (L : Λ → ℕ) (f : Λ → ℝ) (M : ℕ) :=
  ∀ z, L z ≤ M → 1/100 < f z → ∃ y, L y ≤ 2*L z+4 ∧
    f z^2 - 1/10^55 ≤ f y ∧ f y ≤ f z^2 + 1/10^55

theorem grow (l : 1/100 < a) (u : 1/10^45 ≤ 1-a)
    (x : a^2 - 1/10^55 ≤ b) (y : b ≤ a^2 + 1/10^55) :
    1/20000 ≤ b ∧ (1+1/200)*(1-a) ≤ 1-b := by
  constructor
  · nlinarith only [l,x]
  linarith only [y,u,mul_nonneg (sub_nonneg.mpr l.le)
    (by linarith only [u] : 0 ≤ 1-a)]

omit [Group Λ]

theorem chain (step : Next L f M) (v : L z+4 ≤ r₀)
    (e : 1/100 < f z) (d : 1/10^45 ≤ 1-f z)
    (m : ℕ) (len : 2^m*r₀ ≤ M)
    (none : ∀ y, L y+4 ≤ M → 1/20000 ≤ f y → 1/100 < f y) :
    ∃ y, L y+4 ≤ 2^m*r₀ ∧ 1/100 < f y ∧ 1/10^45 ≤ 1-f y ∧
        (1+1/200)^m*(1-f z) ≤ 1-f y := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul,pow_zero,one_mul]
    exact ⟨z,v,e,d,le_rfl⟩
  | succ m ih =>
    rw [pow_succ',mul_assoc] at len
    obtain ⟨x,p,q,l,h⟩ := ih (by omega)
    obtain ⟨y,b,i,j⟩ := step x (by omega) q
    obtain ⟨c,w⟩ := grow q l i j
    rw [pow_succ' _ m,mul_assoc,pow_succ' _ m,mul_assoc]
    exact ⟨y,by omega,none y (by omega) c,by linarith only [l,w],
      (mul_le_mul_of_nonneg_left h (by norm_num)).trans w⟩

theorem drop (m : ℕ) (hm : m = 200*150) :
    (10:ℝ)^45 < (1+1/200)^m := by
  have a := one_add_mul_le_pow (a:=(1:ℝ)/200) (by norm_num) 200
  have b : 2 ≤ ((1:ℝ)+1/200)^200 := by push_cast at a;linarith only [a]
  rw [hm,pow_mul]
  exact lt_of_lt_of_le (by norm_num : (10:ℝ)^45 < 2^150)
    (pow_le_pow_left₀ (by norm_num) b _)

theorem dip (step : Next L f M) (v : L z+4 ≤ r₀)
    (e : 1/100 < f z) (d : 1/10^45 ≤ 1-f z)
    (len : 2^(200*150)*r₀ ≤ M) :
    ∃ y, L y+4 ≤ M ∧ 1/20000 ≤ f y ∧ f y ≤ 1/100 := by
  by_contra! none
  obtain ⟨y,_,h,_,u⟩ := chain step v e d _ len none
  have p := mul_lt_mul_of_pos_right (drop _ rfl) (show 0 < (1:ℝ)-f z by linarith only [d])
  linarith only [p,d,h,u]
end Growth.BiasWalk
end
@[expose] public noncomputable section
namespace Growth.BiasWalk
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands BandErrors
variable {r₀ M : ℕ} {f : Λ → ℝ} {x₀ : Λ}
def radius (t : ℝ) (n : ℕ) := length n t 1

def room (n : ℕ) (t : ℝ) := 2^(200*150)*(2*large n t+4)

theorem rise (ht : 1000000000000 ≤ t) :
    4*(2^(200*150))*6 ≤ stride t := by
  have a : ((2^(30005:ℕ):ℕ):ℝ) ≤ scale t 2000000 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,scale,←Real.log_le_iff_le_exp (by positivity),
      Real.log_pow]
    push_cast
    linarith only [unit_log_two,ht]
  have h : 4*(2^(200*150))*6 ≤ 2^30005 := by
    rw [show 30005 = 200*150+5 by decide,pow_add]
    linarith only [Nat.zero_le (2^(200*150))]
  exact h.trans (by exact_mod_cast a.trans (Nat.le_ceil _))

theorem spacious (h : Clock t) (p : 0 < n) :
    4*room n t ≤ large (radius t n) t := by
  have big : 0 < large n t := initial h p
  have a := Nat.mul_le_mul_right (large n t) (rise h.high)
  have e : large (radius t n) t = stride t*large n t := by
    unfold large radius length
    rw [pow_one]
    ring
  rw [e]
  unfold room
  linarith only [a,Nat.mul_le_mul_left (2^(200*150)) (show 1 ≤ large n t from big)]

theorem fits : 2*large n t+4 ≤ room n t :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
end Growth.BiasWalk
end
@[expose] public noncomputable section
namespace Growth.BiasWalk
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands BandErrors
variable {r₀ M : ℕ} {f : Λ → ℝ} {x₀ : Λ}
structure Effects (L : Λ → ℕ) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (f : Λ → ℝ) (n : ℕ) (t : ℝ) : Prop where
  step : Next L f (room n t)
  push : ∀ z, L z ≤ room n t → 1/20000 ≤ f z → f z ≤ 1/100 →
    ∃ y, L y ≤ 2*L z+4 ∧ f y ≤ 1/50 ∧ f (y^2) ≤ 3/50 ∧ 1/10^10 ≤ |score P A y|
  spread : ∀ z, L z ≤ 2*room n t → f z ≤ 1/50 → f (z^2) ≤ 3/50 →
    scale t (-1000000) ≤ |score P A z| →
    ∃ y, L y ≤ 2*L z+4 ∧ Light A t y 445000 ∧ |score P A z|^2/2 ≤ |score P A y|

structure Gap (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (f : Λ → ℝ) (n : ℕ) (t : ℝ) : Prop where
  total : ∀ z, L z ≤ 2*large n t → |tau (op (A z))| ≤ f z
  projected : ∀ z, L z ≤ 2*large n t → |score P A z| ≤ f z+1/100
  deficit : ∀ z, L z ≤ 2*large n t → π z ≠ 1 → 1/10^45 ≤ 1-f z

theorem shift (ht : 1000000000000 ≤ t) :
    scale t (-1000000) ≤ 1/10^10 ∧ scale t (-4000000) ≤ 1/10^22 ∧
    1 < CapGrowth.pay t 590000 (1/10^22) := by
  have a (y : ℝ) (p : 1 ≤ y) : 10^90 ≤ scale t y :=
    (high_one ht).trans (scale_mono (positive ht).le p)
  rw [scale_neg,scale_neg]
  unfold CapGrowth.pay
  exact ⟨(inv_anti₀ (by norm_num) (a 1000000 (by norm_num))).trans (by norm_num),
    (inv_anti₀ (by norm_num) (a 4000000 (by norm_num))).trans (by norm_num),
    lt_of_lt_of_le (by norm_num : (1:ℝ) < 10^90 * (1/10^22)^2)
      (mul_le_mul_of_nonneg_right (a (590000-10) (by norm_num)) (sq_nonneg _))⟩

variable [Nontrivial E]

theorem small (s : Station L π A P (radius t n) t H m σ O μ)
    (a : Orbits L π (Light A t) (radius t n) t H)
    (l : L z ≤ large (radius t n) t) (lit : Light A t z 445000) :
    |score P A z| < 1/10^22 := by
  by_contra! h
  have p := shift s.clock.high
  obtain ⟨Y,_,_,v,b⟩ := s.amplify l
    (a z l 445000 (by norm_num) (by norm_num) lit)
    (by norm_num : (0:ℝ) ≤ 590000) (by norm_num) (by norm_num) p.2.1 h
  have k := level_le P (card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans_le v)))
  exact p.2.2.not_ge (b.trans k)

theorem bias (s : Station L π A P (radius t n) t H m σ O μ)
    (a : Orbits L π (Light A t) (radius t n) t H)
    (p : 0 < n) (e : Effects L A P f n t) (g : Gap L π A P f n t)
    (l : L z ≤ 2*large n t) (ne : π z ≠ 1) : f z ≤ 1/100 := by
  by_contra! bad
  obtain ⟨y,ly,i,j⟩ := dip e.step (by omega : L z+4 ≤ 2*large n t+4) bad
    (g.deficit _ l ne) (le_refl _)
  obtain ⟨x,lx,u,v,w⟩ := e.push y (by omega) i j
  obtain ⟨r,lr,h,b⟩ := e.spread x (by omega) u v ((shift s.clock.high).1.trans w)
  have k := small s a (z:=r) (by have := spacious s.clock p;omega) h
  linarith only [pow_le_pow_left₀ (by norm_num) w 2,b,k]
end Growth.BiasWalk
end
@[expose] public noncomputable section
namespace Growth.BiasWalk
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands BandErrors
variable {r₀ M : ℕ} {f : Λ → ℝ} {x₀ : Λ}
theorem large_mono (l : n ≤ k) : large n t ≤ large k t :=
  Nat.mul_le_mul_left _ l

theorem descend (s : Station L π A P k t H m σ O μ)
    (p : 0 < n) (l : n ≤ k) : Station L π A P n t H m σ O μ :=
  ⟨s.clock,p,s.lower,narrow s.action (initial s.clock p) (large_mono l),
    UsingOrbits.restrict s.law (large_mono l),s.strong,fun z u => s.control z (u.trans l)⟩

theorem World_shrink (s : World L π A k t) (l : n ≤ k) : World L π A n t := by
  have a : window n t ≤ window k t := by
    unfold BandErrors.window
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (large_mono l))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ l))
  exact ⟨s.law,s.size,fun x y i j => s.agree x y (i.trans a) (j.trans a),
    fun x y i j => s.separate x y (i.trans a) (j.trans a)⟩

theorem World_id (s : World L π A n t) (l : L z ≤ large n t) (eq : π z = 1) :
    ‖op (A z)-1‖ ≤ OrderSearch.precision t := by
  have h := s.agree z 1 (by linarith only [l,s.short]) (by rw [s.law.one];omega)
    (eq.trans (map_one π).symm)
  rw [map_one,map_one] at h
  exact h

variable [Nontrivial E]

theorem test_result (s : Station L π A P (radius t n) t H m σ O μ)
    (a : Orbits L π (Light A t) (radius t n) t H) (p : 0 < n)
    (world : World L π A n t)
    (e : Effects L A P f n t) (g : Gap L π A P f n t)
    (high : High P) (mass : 1/2 ≤ tau P.starProjection) :
    Tests L π A P (Light A t) n t := by
  refine ⟨world.size,mass,fun _ => World_id world,?_,?_,?_⟩
  · intro z l ne
    have b : L z ≤ 2*large n t := by omega
    have k := bias s a p e g b ne
    exact ⟨(g.total _ b).trans k,by linarith only [g.projected z b,k]⟩
  · intro z _ j lo hi q
    exact LightBands.test world.size high lo hi q
  intro z l fr h
  have ne : π z ≠ 1 := by simpa only [pow_one] using fr 1 (by decide) (by decide)
  have neq : π (z^2) ≠ 1 := by rw [map_pow];exact fr 2 (by decide) le_rfl
  have x := bias s a p e g (show L z ≤ 2*large n t by omega) ne
  have l₂ : L (z^2) ≤ 2*large n t := (length_pow world.law z 2).trans (Nat.mul_le_mul_left _ l)
  have y := bias s a p e g l₂ neq
  exact e.spread z (by have := fits (n:=n) (t:=t);omega) (by linarith only [x])
    (by linarith only [y]) h
end Growth.BiasWalk
end
@[expose] public noncomputable section
namespace Growth.BiasWalk
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Real (exp exp_pos exp_le_exp)
open LabelCaps LogCosts Module Finset OrderSum OrderSearch TraceWords
open WordContradiction (mark)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H σ a b x y u j : ℝ} {d k n q h m r i : ℕ}
  {Λ E G : Type} [Group Λ] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E}
  {S F : Finset (Rot E)} {A : Λ →* Rot E} {π : Λ →* G} {L : Λ → ℕ}
  {light : Λ → ℝ → Prop} {w : Rot E → Λ} {z : Λ}
open ProjectedFibre TraceInput
variable {O : Finset (Rot E)} {μ : Law E} {g D : ℝ}
open OrderWindow UsingOrbits
variable {X Y : Rot E} {c : ℝ}
open LightBands BandErrors
variable {r₀ M : ℕ} {f : Λ → ℝ} {x₀ : Λ}
structure Data (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (f : Λ → ℝ) (n : ℕ) (t H : ℝ) (m : ℕ) (σ : ℝ) (O : Finset (Rot E)) (μ : Law E) : Prop where
  pos : 0 < n
  station : Station L π A P (radius t n) t H m σ O μ
  world : World L π A (radius t n) t
  high : High P
  mass : 1/2 ≤ tau P.starProjection
  effect : Effects L A P f n t
  gap : Gap L π A P f n t

variable [Nontrivial E]

theorem Data.result (s : Data L π A P f n t H m σ O μ)
    (r : Plans t (finrank ℝ E)) (sec : Section L π A S w n) (vol : exp H ≤ (S.card:ℝ)) :
    Station L π A P n t H m σ O μ ∧ Tests L π A P (Light A t) n t ∧
      Orbits L π (Light A t) n t H := by
  have l : n ≤ radius t n := starts s.station.clock
  have h := World_shrink s.world l
  have a := counts s.world r (sec.mono l) vol
  exact ⟨descend s.station s.pos l,test_result s.station a s.pos h s.effect s.gap s.high s.mass,
    counts h r sec vol⟩
end Growth.BiasWalk
end
