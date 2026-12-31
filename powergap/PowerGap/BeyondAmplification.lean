/- Growth project. Amplification with the same system of short labels.
   Apache-2.0. -/
module
public import PowerGap.BeyondPolarization
public import PowerGap.UniformAscent
public import PowerGap.BeyondAffinePairs

@[expose] public noncomputable section
namespace Growth.RiseCore
open Real LabelCaps LogCosts Finset
set_option maxHeartbeats 730000
variable {t H g w p x y B : ℝ} {k : ℕ} {ι : Type*} {s f : Finset ι}
theorem precision (h : Range t H) :
    30*scale t (-100) ≤ 1 ∧ 30*scale t (-100)*(3000000*t) ≤ 1 := by
  have a : 1000000000*t ≤ scale t 100 :=
    (charge h.clock).trans (scale_mono h.ht.le (by norm_num))
  rw [scale_neg, mul_right_comm (30:ℝ) _ (3000000*t)]
  simp only [← div_eq_mul_inv,div_le_one (scale_pos ..)]
  constructor <;> linarith [h.clock]

theorem double (p0 : 0 < p) (cp : 30*p ≤ 1)
    (x0 : 0 ≤ x) (low : x ≤ p) (y0 : 0 ≤ y)
    (gain : 2*x*(1+x)-19*(x*p) < (1+x)^2*y) :
    x ≤ (2-30*p)*x ∧ (2-30*p)*x ≤ y := by
  have e : (1+x)^2 ≤ 1+3*p := by
    nlinarith only [low,mul_le_mul_of_nonneg_left
      (show x ≤ 1 by linarith) x0]
  refine ⟨by nlinarith,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 1+3*p by positivity)
  refine le_trans ?_ ((gain.le).trans (mul_le_mul_of_nonneg_right e y0))
  nlinarith only [mul_nonneg (sq_nonneg p) x0,mul_nonneg p0.le x0,sq_nonneg x]

theorem schedule (h : Range t H) (pos : 0 ≤ g) (up : g ≤ 999150) :
    ∃ k : ℕ, (2:ℝ)^k ≤ 2*scale t g ∧
      scale t g ≤ 2*(2-30*scale t (-100))^k := by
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
  let u := 30*scale t (-100)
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
end Growth.RiseCore
end
@[expose] public noncomputable section
namespace Growth.RiseCore
open Real LabelCaps LogCosts Finset
set_option maxHeartbeats 730000
variable {t H g w p x y B : ℝ} {k : ℕ} {ι : Type*} {s f : Finset ι}
def Small (s : Finset ι) (score : Finset ι → ℝ) (t H : ℝ) : Prop :=
  ∀ f ⊆ s, exp (H/2) ≤ (f.card:ℝ) → score f ≤ scale t (-997000)

def Turn (s : Finset ι) (score : Finset ι → ℝ) (B t : ℝ) : Prop :=
  ∀ f ⊆ s, f.Nonempty → ∀ w : ℝ, 0 ≤ w → B ≤ exp w*f.card →
    scale t (-10000000) ≤ score f → score f ≤ scale t (-100) →
    ∃ C ⊆ f, C.Nonempty ∧ B ≤ exp (2*w+40000000*t)*C.card ∧
      (2-30*scale t (-100))*score f ≤ score C

variable {score : Finset ι → ℝ}

theorem size (lo : exp H ≤ B) (room : w ≤ H/2) (card : B ≤ exp w*x) :
    exp (H/2) ≤ x := by
  apply le_of_mul_le_mul_left _ (exp_pos w)
  rw [← exp_add]
  exact (exp_le_exp.mpr (by linarith : w+H/2 ≤ H)).trans (lo.trans card)

theorem iterate (h : Range t H) (lo : exp H ≤ B) (cap : Small s score t H)
    (next : Turn s score B t)
    (k : ℕ) (sub : f ⊆ s) (ne : f.Nonempty)
    (wp : 0 ≤ w) (card : B ≤ exp w*f.card)
    (room : 2^k*(w+40000000*t) ≤ H/2) (high : scale t (-10000000) ≤ score f) :
    (2-30*scale t (-100))^k * score f ≤ scale t (-997000) := by
  induction k generalizing w f with
  | zero =>
    rw [pow_zero,one_mul] at room ⊢
    exact cap _ sub (size lo (by linarith [h.ht] : w ≤ H/2) card)
  | succ k ih =>
    have t0 := h.ht
    have cur : w ≤ H/2 := by
      have a : 1 ≤ (2:ℝ)^(k+1) := one_le_pow₀ (by norm_num)
      linarith only [room,t0,mul_le_mul_of_nonneg_right a
        (by positivity : 0 ≤ w+40000000*t)]
    have top := (cap _ sub (size lo cur card)).trans
      (scale_mono h.ht.le (by norm_num : (-997000:ℝ) ≤ -100))
    obtain ⟨C,cf,nc,cost,gain⟩ := next _ sub ne w wp card high top
    have p : 1 ≤ 2-30*scale t (-100) := by linarith [(precision h).1]
    have pos : 0 < score f := (scale_pos ..).trans_le high
    have c := high.trans ((le_mul_of_one_le_left pos.le p).trans gain)
    have b : 2^k*(2*w+40000000*t+40000000*t) ≤ H/2 := by
      rw [pow_succ] at room
      linarith only [room]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left gain (pow_nonneg (by linarith) k)).trans
      (ih (cf.trans sub) nc (by positivity) cost b c)
end Growth.RiseCore
end
@[expose] public noncomputable section
namespace Growth.RiseCore
open Real LabelCaps LogCosts Finset
set_option maxHeartbeats 730000
variable {t H g w p x y B : ℝ} {k : ℕ} {ι : Type*} {s f : Finset ι}
theorem bound (h : Range t H) (lo : exp H ≤ B) (cap : Small s score t H)
    (next : Turn s score B t)
    (sub : f ⊆ s) (ne : f.Nonempty) (wp : 0 ≤ w) (card : B ≤ exp w*f.card)
    (pos : 0 ≤ g) (up : g ≤ 999150)
    (room : 2*scale t g*(w+40000000*t) ≤ H/2) :
    score f ≤ 2*scale t (-(997000+g)) := by
  by_cases high : scale t (-10000000) ≤ score f
  · obtain ⟨k,m,l⟩ := schedule h pos up
    have b := iterate h lo cap next k sub ne wp card
      ((mul_le_mul_of_nonneg_right m (by have := h.ht; positivity)).trans room) high
    apply le_of_mul_le_mul_left _ (scale_pos t g)
    rw [mul_left_comm (scale t g),← scale_add,show g+ -(997000+g) = -997000 by ring]
    linarith only [b,mul_le_mul_of_nonneg_right l ((scale_pos ..).le.trans high)]
  · have y := scale_mono h.ht.le (show (-10000000:ℝ) ≤ -(997000+g) by linarith)
    linarith only [y,high,scale_pos t (-10000000)]
end Growth.RiseCore
end
@[expose] public noncomputable section
namespace Growth.FibreCost
open Real LabelCaps LogCosts RiseCore
set_option maxHeartbeats 650000
variable {t H w x : ℝ} {N B G : ℕ}
def fee (t w : ℝ) := ⌈exp (2*w)⌉₊ * ⌈scale t 20000000⌉₊

theorem fees (t w : ℝ) : 0 < fee t w :=
  Nat.mul_pos (Nat.one_le_ceil_iff.mpr (exp_pos _))
    (Nat.one_le_ceil_iff.mpr (scale_pos ..))

theorem size (w : ℝ) (b : (B:ℝ) ≤ exp w*N) : B^2 ≤ ⌈exp (2*w)⌉₊*(N*N) := by
  have a : (B:ℝ)^2 ≤ (⌈exp (2*w)⌉₊:ℝ)*(N*N:ℕ) := by
    push_cast
    rw [two_mul,exp_add,← sq,← sq (N:ℝ)]
    exact (pow_le_pow_left₀ (by positivity) b 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  exact_mod_cast a

theorem ratio (h : Range t H) (x0 : scale t (-10000000) ≤ x) (w : ℝ) :
    10*(⌈exp (2*w)⌉₊:ℝ)/(fee t w:ℝ) ≤ 10*(x*scale t (-100)) := by
  let a := (⌈exp (2*w)⌉₊:ℝ)
  let b := (⌈scale t 20000000⌉₊:ℝ)
  have l : 1 ≤ x*scale t (-100)*b := by
    have e := mul_le_mul (mul_le_mul_of_nonneg_right x0 (scale_pos t (-100)).le)
      (Nat.le_ceil (scale t 20000000)) (scale_pos ..).le
      (mul_nonneg ((scale_pos ..).le.trans x0) (scale_pos ..).le)
    rw [← scale_add,← scale_add] at e
    exact (one_scale h.ht.le (by norm_num)).trans e
  rw [div_le_iff₀ (by exact_mod_cast fees t w : 0 < (fee t w:ℝ)),fee,Nat.cast_mul]
  have j : 0 ≤ a := Nat.cast_nonneg _
  change 10*a ≤ 10*(x*scale t (-100))*(a*b)
  linarith only [mul_le_mul_of_nonneg_left l j]

theorem ceil (a : ℝ) (l : 1 ≤ a) : (⌈a⌉₊:ℝ) ≤ 2*a := by
  linarith [Nat.ceil_lt_add_one (show 0 ≤ a by linarith)]

theorem price (h : Range t H) (wp : 0 ≤ w) :
    (fee t w:ℝ) ≤ exp (2*w+40000000*t) := by
  have a := ceil _ (one_le_exp (show 0 ≤ 2*w by positivity))
  have b := ceil _ (one_scale h.ht.le (show (0:ℝ) ≤ 20000000 by norm_num))
  rw [fee,Nat.cast_mul]
  refine (mul_le_mul a b (by positivity) (by positivity)).trans ?_
  rw [exp_add,show 2*exp (2*w)*(2*scale t 20000000) =
    exp (2*w)*(4*scale t 20000000) by ring]
  exact mul_le_mul_of_nonneg_left
    (enlarge h.clock (b := 40000000) (by norm_num) (by norm_num)).le (exp_pos _).le
end Growth.FibreCost
end
@[expose] public noncomputable section
namespace Growth.FibreCost
open Real LabelCaps LogCosts RiseCore
set_option maxHeartbeats 650000
variable {t H w x : ℝ} {N B G : ℕ}
theorem loss (h : Range t H) (high : scale t (-10000000) ≤ x) :
    16*(scale t (-190)*x+scale t (-30000000)) ≤ x*scale t (-100) := by
  have xp := (scale_pos ..).trans_le high
  have a := enlarge h.clock (by norm_num : (32:ℝ) ≤ 1000000000000)
    (by norm_num : (-190:ℝ)+1 ≤ -100)
  have b : 32*scale t (-30000000) ≤ x*scale t (-100) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right high (scale_pos ..).le)
    rw [← scale_add]
    exact (enlarge h.clock (by norm_num) (by norm_num)).le
  linarith only [b,mul_le_mul_of_nonneg_left a.le xp.le]

theorem limits (h : Range t H) (high : scale t (-10000000) ≤ x) (one : x ≤ 1) :
    scale t (-30000000) ≤ x*scale t (-100) ∧
    x*scale t (-100) ≤ 1 ∧ 0 < x*scale t (-100) ∧ 10*(x*scale t (-100)) ≤ x := by
  have cp := (precision h).1
  have pos := scale_pos t (-100)
  have xp := (scale_pos ..).trans_le high
  refine ⟨?_,?_,mul_pos xp pos,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right high pos.le)
    rw [← scale_add]
    exact scale_mono h.ht.le (by norm_num)
  · linarith only [one,cp,xp,one_mul (scale t (-100)),mul_le_mul_of_nonneg_right one pos.le,pos]
  · linarith only [mul_le_mul_of_nonneg_left cp xp.le,xp]
end Growth.FibreCost
end
@[expose] public noncomputable section
namespace Growth.ProjectedFibre
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset Real LabelCaps LogCosts RiseCore TensorProduct
open scoped BigOperators Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
def Rounds (F O : Finset (Rot E)) (U : Rot E) (δ : ℝ) :=
  ∀ X ∈ F, ∀ Y ∈ F, ∃ Z ∈ O, ‖op (X*U*Y⁻¹)-op Z‖ ≤ δ

omit [FiniteDimensional ℝ E] in
theorem witnesses (c : Rounds F O U δ) :
    ∃ (D : Finset (Rot E)) (a : Rot E × Rot E → Rot E), D.card = O.card ∧
      (∀ x ∈ F ×ˢ F, a x ∈ D) ∧
      ∀ x ∈ F ×ˢ F, ‖op (x.1*U*x.2⁻¹)-op (a x*U)‖ ≤ δ := by
  have s (x : Rot E × Rot E) :
      ∃ Z, x ∈ F ×ˢ F → Z ∈ O ∧ ‖op (x.1*U*x.2⁻¹)-op Z‖ ≤ δ := by
    by_cases e : x ∈ F ×ˢ F
    · obtain ⟨p,q⟩ := mem_product.mp e
      obtain ⟨z,u,v⟩ := c _ p _ q
      exact ⟨z,fun _ => ⟨u,v⟩⟩
    exact ⟨1,fun t => (e t).elim⟩
  choose z hz using s
  refine ⟨O.image (fun Z => Z*U⁻¹),fun x => z x * U⁻¹,?_,?_,?_⟩
  · exact card_image_of_injective _ (fun _ _ e => mul_right_cancel e)
  · exact fun x p => mem_image.mpr ⟨_,(hz x p).1,rfl⟩
  · intro x p
    change ‖op (x.1*U*x.2⁻¹)-op (z x*U⁻¹*U)‖ ≤ δ
    rw [inv_mul_cancel_right]
    exact (hz x p).2

structure Survey (Y O : Finset (Rot E)) (P : Submodule ℝ E)
    (μ : Law E) (t σ : ℝ) : Prop where
  apart : HSSeparated Y σ
  precise : 2*scale t (-30000000) ≤ σ
  test : TraceFactors μ P (scale t (-190)) (scale t (-30000000))
  cover : ∀ i ∈ μ.atoms, ∀ j ∈ μ.atoms,
    Rounds Y O (i.2*j.2⁻¹) (scale t (-30000000))
end Growth.ProjectedFibre
end
@[expose] public noncomputable section
namespace Growth.ProjectedFibre
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset Real LabelCaps LogCosts RiseCore TensorProduct
open scoped BigOperators Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
theorem pick (h : Range t H) (s : Survey Y O P μ t σ)
    (sub : F ⊆ Y) (ne : F.Nonempty) (high : scale t (-10000000) ≤ level P F) :
    ∃ U : Rot E, Rounds F O U (scale t (-30000000)) ∧
      2*level P F*(1+level P F)-level P F*scale t (-100) ≤
        𝔼 x ∈ F ×ˢ F, forecast P F U x := by
  obtain ⟨i,a,j,b,m⟩ := max_pair μ (middleValue P F)
  refine ⟨i.2*j.2⁻¹,fun X p Z q => s.cover i a j b X (sub p) Z (sub q),?_⟩
  rw [forecast_exact P ne]
  exact (s.test.lower ne (scale_pos ..).le (scale_pos ..).le (FibreCost.loss h high)).trans m

theorem improve (h : Range t H) (s : Survey Y O P μ t σ) :
    Turn Y (level P) O.card t := by
  intro F sub ne w wp card high top
  obtain ⟨U,cont,mix⟩ := pick h s sub ne high
  obtain ⟨D,a,size,into,cl⟩ := witnesses cont
  have far : HSSeparated F σ := fun _ x _ z => s.apart _ (sub x) _ (sub z)
  obtain ⟨p,e,ep,st⟩ := FibreCost.limits h high (level_le P ne)
  have budget : D.card^2 ≤ ⌈exp (2*w)⌉₊ * (F ×ˢ F).card := by
    rw [size,card_product]
    exact FibreCost.size w card
  obtain ⟨C,v,m,c,g⟩ := forecast_gain ne far s.precise p e ep st cl into
    (FibreCost.fees t w) budget (FibreCost.ratio h high w) mix
  refine ⟨C,v,m,?_,(RiseCore.double (scale_pos ..) (precision h).1
    (level_nn _ _) top (level_nn _ _) g).2⟩
  rw [size] at c
  have a : (O.card:ℝ) ≤ (FibreCost.fee t w:ℝ)*C.card := by exact_mod_cast c
  exact a.trans (mul_le_mul_of_nonneg_right (FibreCost.price h wp) (by positivity))
end Growth.ProjectedFibre
end
@[expose] public noncomputable section
namespace Growth.ProjectedFibre
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset Real LabelCaps LogCosts RiseCore TensorProduct
open scoped BigOperators Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
def point (P : Submodule ℝ E) (X : Rot E) := frame (op X*P.starProjection)

theorem bounded (P : Submodule ℝ E) (X : Rot E) : ‖point P X‖ ≤ 1 := by
  rw [point,frame_left]
  exact (frame_small _).trans P.starProjection_norm_le

theorem pair (P : Submodule ℝ E) (X Y : Rot E) :
    ⟪point P X,point P Y⟫ = tau (P.starProjection*op (X⁻¹*Y)) := by
  rw [point,point,frame_inner,transpose_mul,proj_adj,adj_op_inv,
    ← mul_assoc,tau_comm _ P.starProjection,← mul_assoc,← mul_assoc,Moving.proj_sq,
    mul_assoc,map_mul op]

theorem total {ι : Type*} (f : ι → ℝ) (a : Finset ι) (ne : a.Nonempty) :
    ∑ i ∈ a, f i = (a.card:ℝ) * (𝔼 i ∈ a, f i) := by
  rw [expect_eq_sum_div_card, mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr ne).ne')]

theorem norm_sum (P : Submodule ℝ E) (F : Finset (Rot E)) (ne : F.Nonempty) :
    ‖∑ X ∈ F, point P X‖^2 = (F.card:ℝ)^2 * level P F := by
  have e (X : Rot E) :
      ∑ Z ∈ F, ⟪point P X,point P Z⟫ = (F.card:ℝ)*⟪point P X,frame (lead P F)⟫ := by
    rw [total _ F ne]
    congr 1
    simp_rw [real_inner_comm _ (point P X)]
    exact dot_mean P F (op X*P.starProjection)
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum,e]
  rw [← mul_sum,total _ F ne]
  unfold point
  rw [score_center,sq,mul_assoc]
end Growth.ProjectedFibre
end
@[expose] public noncomputable section
namespace Growth.CloudMean
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset Real LabelCaps LogCosts RiseCore TensorProduct
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
def vectors (P : Submodule ℝ E) (V : κ ↪ Rot E) := fun j => point P (V j)

structure Hyp (V : κ ↪ Rot E) (O : Finset (Rot E)) (P : Submodule ℝ E)
    (μ : Law E) (t H σ : ℝ) : Prop where
  survey : Survey (univ.map V) O P μ t σ
  small : Small (univ.map V) (level P) t H
  left : exp H ≤ (O.card:ℝ)
  right : (O.card:ℝ) ≤ exp (H+H*scale t (-999200))
  lower : exp H ≤ (Fintype.card κ:ℝ)
  upper : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200))

theorem deficit [Nonempty κ] (c : Hyp V O P μ t H σ)
    {s : Finset κ} (size : exp (-D) ≤ fraction s) :
    (O.card:ℝ) ≤ exp (H*scale t (-999200)+D)*(s.map V).card := by
  have p := (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card κ)).mp size
  have e := (mul_le_mul_of_nonneg_left c.lower (exp_pos (-D)).le).trans p
  have l := mul_le_mul_of_nonneg_left e (exp_pos (H*scale t (-999200)+D)).le
  rw [← exp_add,← exp_add,show H*scale t (-999200)+D+(-D+H) =
    H+H*scale t (-999200) by ring] at l
  rw [card_map]
  exact c.right.trans l

theorem score [Nonempty κ] (h : Range t H) (c : Hyp V O P μ t H σ)
    (gp : 0 ≤ g) (gc : g ≤ 999150) (dp : 0 ≤ D)
    (room : Permits t H g D) {s : Finset κ} (size : exp (-D) ≤ fraction s)
    (ne : s.Nonempty) :
    level P (s.map V) ≤ 2*scale t (-(997000+g)) := by
  have nn := mul_nonneg h.volume.le (scale_pos t (-999200)).le
  have sub : s.map V ⊆ univ.map V := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨_,mem_univ i,rfl⟩
  exact RiseCore.bound h c.left c.small (improve h c.survey) sub ne.map
    (add_nonneg nn dp) (deficit c size) gp gc room
end Growth.CloudMean
end
@[expose] public noncomputable section
namespace Growth.CloudMean
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset Real LabelCaps LogCosts RiseCore TensorProduct
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
theorem means [Nonempty κ] (h : Range t H) (c : Hyp V O P μ t H σ) :
    LargeMeans (vectors P V) t H := by
  intro g D gp gc dp room s size
  have ne : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,fraction,card_empty,Nat.cast_zero,zero_div] at size
    exact (exp_pos _).not_ge size
  let d := -(997000+g)/2
  have r : level P (s.map V) ≤ (2*scale t d)^2 := by
    refine (score h c gp gc dp room size ne).trans ?_
    rw [mul_pow,scale_mul,show d*((2:ℕ):ℝ) = -(997000+g) by unfold d; norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (scale_pos ..).le
  have n := ProjectedFibre.norm_sum P (s.map V) ne.map
  rw [card_map,sum_map] at n
  apply le_of_sq_le_sq _ (by have := scale_pos t d; change 0 ≤ (s.card:ℝ)*(2*scale t d); positivity)
  rw [mul_pow]
  exact n.le.trans (mul_le_mul_of_nonneg_left r (sq_nonneg _))

theorem enough (c : Hyp V O P μ t H σ)
    {s : Finset κ} (size : exp (H-D) ≤ (s.card:ℝ)) :
    exp (-(H*scale t (-999200)+D)) ≤ fraction s := by
  have ne : 0 < Fintype.card κ := by exact_mod_cast (exp_pos _).trans_le c.lower
  refine (le_div_iff₀ (by exact_mod_cast ne : (0:ℝ) < Fintype.card κ)).mpr ?_
  refine (mul_le_mul_of_nonneg_left c.upper (exp_pos _).le).trans ?_
  rw [← exp_add,show -(H*scale t (-999200)+D)+(H+H*scale t (-999200)) = H-D by ring]
  exact size
end Growth.CloudMean
end


/- Growth project. Applying the comparison of trace moments to the word systems.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.WordContradiction
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open WordPairs TerminalIncidence CloudMean
variable {z : Rot E} {a : ℝ}
def mark (P : Submodule ℝ E) (z : Rot E) := tau (P.starProjection*op z)

def hits (P : Submodule ℝ E) (X : ι → Rot E) (V : κ ↪ Rot E)
    (z : Rot E) (t : ℝ) (i : ι) :=
  univ.filter fun j =>
    ∃ U : Rot E, commError P.starProjection U ≤ scale t (-1100000) ∧
      ‖op ((X i)⁻¹*V j) - op (U*z*U⁻¹)‖ ≤ scale t (-1100000)

def Many (P : Submodule ℝ E) (X : ι → Rot E) (V : κ ↪ Rot E)
    (z : Rot E) (t H D : ℝ) : Prop :=
  ∀ i, exp (H-D) ≤ ((hits P X V z t i).card:ℝ)

theorem close (P : Submodule ℝ E) {B C : Rot E} :
    |mark P B - mark P C| ≤ ‖op B - op C‖ := by
  rw [mark,mark,← map_sub,← mul_sub]
  exact (tau_bound _).trans ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le))

omit [Fintype ι] in
theorem passes (h : Range t H) (lo : scale t (-1001000) ≤ a)
    (sig : a ≤ |mark P z|) {i : ι} {j : κ} (hit : j ∈ hits P X V z t i) :
    a/2 ≤ |⟪point P (X i),vectors P V j⟫| := by
  obtain ⟨u,p,q⟩ := (mem_filter.mp hit).2
  have l := (close P).trans q
  have m : |mark P (u*z*u⁻¹) - mark P z| ≤ scale t (-1100000) := projected_turn p z
  have b := abs_le.mp l
  have c := abs_le.mp m
  have d := enlarge h.clock (by norm_num : (4:ℝ) ≤ 1000000000000)
    (by norm_num : (-1100000:ℝ)+1 ≤ -1001000)
  rw [vectors,ProjectedFibre.pair]
  change a/2 ≤ |mark P ((X i)⁻¹*V j)|
  rcases le_abs.mp sig with e|e
  · exact le_trans (by linarith only [b.1,c.1,d,e,lo]) (le_abs_self _)
  · exact le_trans (by linarith only [b.2,c.2,d,e,lo]) (neg_le_abs _)

omit [Fintype ι] in
theorem translated (h : Range t H) (c : Hyp V O P μ t H σ)
    (lo : scale t (-1001000) ≤ a) (sig : a ≤ |mark P z|)
    (many : Many P X V z t H D) :
    Translates (fun i => point P (X i)) (vectors P V) a (H*scale t (-999200)+D) := by
  intro i
  refine enough c ((many i).trans ?_)
  exact Nat.cast_le.mpr (card_le_card fun j p =>
    mem_filter.mpr ⟨mem_univ j,passes h lo sig p⟩)
end Growth.WordContradiction
end
@[expose] public noncomputable section
namespace Growth.WordContradiction
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O F Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open WordPairs TerminalIncidence CloudMean
variable {z : Rot E} {a : ℝ}
variable {F Γ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Group Γ] [MulAction Γ F] {A : ℕ → Set Γ}
  {M : Submodule ℝ F} {G : Type*} [Group G] {π : Γ →* G} {T : Finset G}
  {J n m k : ℕ} {s : ι → Γ} {U₀ : Γ →* Rot F} {r R : ℝ}

theorem impossible [Nonempty ι] [Nonempty κ] (h : Range t H)
    (w : Data A U₀ M π s T J n m k t R r δ)
    (c : Hyp V O P μ t H σ) (X : ι → Rot E)
    (seed : scale t (-1001000) ≤ |mark P z|)
    (first : Many P X V z t H (scale t 3000100))
    (second : ∀ i j, late π s J i j → scale t (-772000) ≤ |mark P ((X i)⁻¹*X j)| →
      Many P X V ((X i)⁻¹*X j) t H (scale t 3408100)) : False := by
  refine WordPairs.impossible h w (fun i => point P (X i)) (vectors P V)
    (fun i => bounded P (X i)) (fun j => bounded P (V j)) (means h c)
    (translated h c le_rfl seed first) ?_
  intro i j late sig
  rw [ProjectedFibre.pair] at sig ⊢
  exact translated h c ((scale_mono h.ht.le (by norm_num : (-1001000:ℝ) ≤ -772000)).trans sig)
    le_rfl (second i j late sig)
end Growth.WordContradiction
end
@[expose] public noncomputable section
namespace Growth.TraceWords
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type*} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
structure Length (L : Λ → ℕ) : Prop where
  one : L 1 = 0
  mul : ∀ x y, L (x*y) ≤ L x + L y
  inv : ∀ x, L x⁻¹ = L x

structure Action (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E)
    (P : Submodule ℝ E) (n m : ℕ) (t σ : ℝ) : Prop where
  length : Length L
  pos : 1 ≤ n
  window : 20*n ≤ m
  scale_sep : 2*scale t (-30000000) ≤ σ
  distinct : ∀ x y, L x ≤ m → L y ≤ m → π x ≠ π y →
    σ < ‖frame (op (A x))-frame (op (A y))‖
  agree : ∀ x y, L x ≤ m → L y ≤ m → π x = π y →
    ‖op (A x)-op (A y)‖ ≤ scale t (-30000000)
  nearly : ∀ x, L x ≤ n → commError P.starProjection (A x) ≤ scale t (-1100000)

structure Pick (L : Λ → ℕ) (π : Λ →* G) (v : κ → Λ) (n : ℕ) : Prop where
  short : ∀ i, L (v i) ≤ n
  distinct : Function.Injective (π ∘ v)
  all : ∀ x, L x ≤ n → ∃ i, π (v i) = π x

theorem Action.faithful (a : Action L π A P n m t σ)
    {x y : Λ} (u : L x ≤ m) (w : L y ≤ m) (e : A x = A y) : π x = π y := by
  by_contra c
  have p := a.distinct _ _ u w c
  rw [e,sub_self,norm_zero] at p
  linarith only [p,a.scale_sep,scale_pos t (-30000000)]

def reps (a : Action L π A P n m t σ)
    (k : Pick L π v (10*n)) : κ ↪ Rot E where
  toFun i := A (v i)
  inj' := by
    have l : 10*n ≤ m := by linarith [a.window]
    exact fun i j e => k.distinct
      (a.faithful ((k.short i).trans l) ((k.short j).trans l) e)

theorem sep (a : Action L π A P n m t σ) (k : Pick L π v (10*n)) :
    HSSeparated (univ.map (reps a k)) σ := by
  intro X hx Y hy ne
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hy
  have l : 10*n ≤ m := by linarith [a.window]
  exact a.distinct _ _ ((k.short i).trans l) ((k.short j).trans l)
    (fun e => ne (congrArg (reps a k) (k.distinct e)))
end Growth.TraceWords
end
@[expose] public noncomputable section
namespace Growth.TraceWords
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type*} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
def Orbit (L : Λ → ℕ) (π : Λ →* G) (z : Λ) (n : ℕ) (H D : ℝ) :=
  ∃ C : Finset G, exp (H-D) ≤ (C.card:ℝ) ∧
    ∀ b ∈ C, ∃ u : Λ, L u ≤ n ∧ π (u*z*u⁻¹) = b

theorem len (a : Length L) {u : Λ} (ul : L u ≤ n) (zl : L z ≤ 2*n) :
    L (u*z*u⁻¹) ≤ 4*n := by
  linarith only [ul,zl,a.mul u z,a.mul (u*z) u⁻¹,a.inv u]

omit [Fintype ι] in
theorem realize (h : Range t H) (a : Action L π A P n m t σ)
    (k : Pick L π v (10*n)) (sl : ∀ i, L (s i) ≤ 1) (zl : L z ≤ 2*n)
    (i : ι) {u : Λ} (ul : L u ≤ n) :
    ∃ j ∈ hits P (A ∘ s) (reps a k) (A z) t i,
      (π (s i))⁻¹ * π (v j) = π (u*z*u⁻¹) := by
  have l := len a.length ul zl
  have short : L (s i*(u*z*u⁻¹)) ≤ 10*n := by
    linarith only [l,a.pos,sl i,a.length.mul (s i) (u*z*u⁻¹),Nat.zero_le n]
  obtain ⟨j,e⟩ := k.all _ short
  have b : π ((s i)⁻¹*v j) = π (u*z*u⁻¹) := by
    rw [map_mul,map_inv,e,map_mul,inv_mul_cancel_left]
  have cl : L ((s i)⁻¹*v j) ≤ m := by
    linarith only [a.window,a.pos,a.length.mul (s i)⁻¹ (v j),a.length.inv (s i),
      sl i,k.short j,Nat.zero_le n]
  have c := a.agree _ _ cl (l.trans (by linarith [a.window])) b
  simp only [map_mul,map_inv] at c
  rw [map_mul,map_inv] at b
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,A u,a.nearly u ul,
    c.trans (scale_mono h.ht.le (by norm_num))⟩,b⟩

omit [Fintype ι] in
theorem many (h : Range t H) (a : Action L π A P n m t σ)
    (k : Pick L π v (10*n)) (sl : ∀ i, L (s i) ≤ 1) (zl : L z ≤ 2*n)
    (c : Orbit L π z n H D) :
    Many P (A ∘ s) (reps a k) (A z) t H D := by
  obtain ⟨C,cost,prop⟩ := c
  intro i
  let f (j : κ) := (π (s i))⁻¹ * π (v j)
  have sub : C ⊆ (hits P (A ∘ s) (reps a k) (A z) t i).image f := by
    intro b hb
    obtain ⟨u,p,q⟩ := prop b hb
    obtain ⟨j,vj,wj⟩ := realize h a k sl zl i p
    exact mem_image.mpr ⟨j,vj,wj.trans q⟩
  exact cost.trans (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le))
end Growth.TraceWords
end
@[expose] public noncomputable section
namespace Growth.TraceWords
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type*} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
structure LawTest (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (O : Finset (Rot E)) (μ : Law E) (n m : ℕ) (t H : ℝ) : Prop where
  test : TraceFactors μ P (scale t (-190)) (scale t (-30000000))
  ratios : ∀ i ∈ μ.atoms, ∀ j ∈ μ.atoms,
    ∃ r : Λ, A r = i.2*j.2⁻¹ ∧ L r+20*n ≤ m
  cover : ∀ x, L x ≤ m → ∃ y : Λ, L y ≤ m ∧ π x = π y ∧ A y ∈ O
  left : exp H ≤ (O.card:ℝ)
  right : (O.card:ℝ) ≤ exp (H+H*scale t (-999200))

theorem rounds (a : Action L π A P n m t σ) (k : Pick L π v (10*n))
    (u : LawTest L π A P O μ n m t H) (j) (q : j ∈ μ.atoms) (l) (p : l ∈ μ.atoms) :
    Rounds (univ.map (reps a k)) O (j.2*l.2⁻¹) (scale t (-30000000)) := by
  intro X hx Y hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨i',_,rfl⟩ := mem_map.mp hy
  obtain ⟨r,e,f⟩ := u.ratios j q l p
  have m' : L (v i*r*(v i')⁻¹) ≤ m := by
    linarith only [a.length.mul (v i*r) (v i')⁻¹,a.length.mul (v i) r,
      a.length.inv (v i'),k.short i,k.short i',f]
  obtain ⟨y,b,c,d⟩ := u.cover _ m'
  have ep := a.agree _ _ m' b c
  rw [map_mul A,map_mul A,map_inv A,e] at ep
  exact ⟨_,d,ep⟩

theorem hyp (a : Action L π A P n m t σ) (k : Pick L π v (10*n))
    (u : LawTest L π A P O μ n m t H)
    (cap : Small (univ.map (reps a k)) (level P) t H)
    (lo : exp H ≤ (Fintype.card κ:ℝ)) (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200))) :
    Hyp (reps a k) O P μ t H σ :=
  ⟨⟨sep a k,a.scale_sep,u.test,rounds a k u⟩,cap,u.left,u.right,lo,up⟩
end Growth.TraceWords
end
@[expose] public noncomputable section
namespace Growth.JoinedWindows
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type*} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
open TraceWords
variable {F Γ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Group Γ] [MulAction Γ F] {B : ℕ → Set Γ}
  {M : Submodule ℝ F} {ν : Γ →* G} {T : Finset G}
  {J K b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
def Long (x : G) (j : ℕ) := ∀ q : ℕ, 0 < q → q ≤ j → x^q ≠ 1

structure Letters (L : Λ → ℕ) (π : Λ →* G) (s : ι → Λ) (ν : Γ →* G) (a : ι → Γ)
    : Prop where
  single : ∀ i, L (s i) ≤ 1
  labels : ∀ i j, π ((s i)⁻¹*s j) = (ν (a i))⁻¹ * ν (a j)

omit [Fintype ι] in
theorem match_at (L : Λ → ℕ) (π : Λ →* G) (s : ι → Λ) (ν : Γ →* G) (a : ι → Γ)
    (single : ∀ i, L (s i) ≤ 1) (g : G) (eq : ∀ i, π (s i) = g * ν (a i)) :
    Letters L π s ν a := by
  refine ⟨single,fun i j => ?_⟩
  rw [map_mul,map_inv,eq,eq,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

structure Bands (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (n J K : ℕ) (t H : ℝ) : Prop where
  first : ∀ z, L z ≤ 2*n → Long (π z) K → scale t (-1001000) ≤ |mark P (A z)| →
    Orbit L π z n H (scale t 3000100)
  second : ∀ z, L z ≤ 2*n → Long (π z) J → scale t (-772000) ≤ |mark P (A z)| →
    Orbit L π z n H (scale t 3408100)

def Seed (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P : Submodule ℝ E)
    (n K : ℕ) (t : ℝ) :=
  ∃ z, L z ≤ 2*n ∧ Long (π z) K ∧ scale t (-1001000) ≤ |mark P (A z)|
end Growth.JoinedWindows
end
@[expose] public noncomputable section
namespace Growth.JoinedWindows
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type*} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
open TraceWords
variable {F Γ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Group Γ] [MulAction Γ F] {B : ℕ → Set Γ}
  {M : Submodule ℝ F} {ν : Γ →* G} {T : Finset G}
  {J K b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
theorem impossible [Nonempty ι] (h : Range t H)
    (d : WordPairs.Data B U₀ M ν a T J b c k t R f δ)
    (w : TraceWords.Action L π A P n m t σ)
    (v₀ : Pick L π v (10*n)) (l : Letters L π s ν a)
    (u : LawTest L π A P O μ n m t H)
    (lo : exp H ≤ (Fintype.card κ:ℝ)) (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (cap : Small (univ.map (reps w v₀)) (level P) t H)
    (bands : Bands L π A P n J K t H) (seed : Seed L π A P n K t) :
    False := by
  let : Nonempty κ := Fintype.card_pos_iff.mp (by exact_mod_cast (exp_pos _).trans_le lo)
  obtain ⟨z,p,q,r⟩ := seed
  have m₁ := many h w v₀ l.single p (bands.first z p q r)
  refine WordContradiction.impossible h d (hyp w v₀ u cap lo up) (A ∘ s) r m₁ ?_
  intro i j late hi
  have y : L ((s i)⁻¹*s j) ≤ 2*n := by
    linarith only [w.length.mul (s i)⁻¹ (s j),w.length.inv (s i),l.single i,l.single j,w.pos]
  have a₁ : Long (π ((s i)⁻¹*s j)) J := by
    rw [l.labels]
    exact late
  have e : A ((s i)⁻¹*s j) = ((A ∘ s) i)⁻¹ * (A ∘ s) j := by
    simp [map_mul]
  rw [← e] at hi ⊢
  exact many h w v₀ l.single y (bands.second _ y a₁ hi)
end Growth.JoinedWindows
end

/- Growth project. Matching the linear and affine label systems.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.WindowScale
open Real LabelCaps LogCosts KernelPlan
set_option maxHeartbeats 740000
variable {t H : ℝ} {i J n k : ℕ}
def times (t : ℝ) := ⌈scale t 960000⌉₊
def r₀ (t : ℝ) := exp (80*scale t 976000)
def rad (t : ℝ) (i : ℕ) := exp (100*scale t 976000 + i*scale t 3000)
def len (n i : ℕ) := 3^i*n

theorem low (t : ℝ) : scale t 960000 ≤ (times t:ℝ) := Nat.le_ceil _

theorem limit (h : Range t H) (ih : i ≤ times t) :
    (i:ℝ)*scale t 3000 ≤ scale t 976000 := by
  have a : (times t:ℝ) ≤ 2*scale t 960000 := by
    unfold times
    linarith [Nat.ceil_lt_add_one (scale_pos t 960000).le,
      big h (by norm_num : (1:ℝ) ≤ 960000)]
  have p := mul_le_mul_of_nonneg_right
    (((Nat.cast_le (α := ℝ)).mpr ih).trans a) (scale_pos t 3000).le
  rw [mul_assoc,← scale_add] at p
  exact p.trans (enlarge h.clock (by norm_num) (by norm_num)).le

theorem consecutive (h : Range t H) (jc : (J:ℝ) ≤ scale t 444000) (i : ℕ) :
    16*(J:ℝ)*rad t i ≤ rad t (i+1) := by
  have a : 16*(J:ℝ) ≤ exp (scale t 3000) := by
    refine (mul_le_mul_of_nonneg_left jc (by norm_num)).trans ?_
    refine (enlarge h.clock (b := 444001) (by norm_num) (by norm_num)).le.trans ?_
    rw [scale,exp_le_exp]
    linarith only [charge h.clock,h.ht,scale_mono h.ht.le (by norm_num : (2:ℝ) ≤ 3000)]
  rw [rad,rad,Nat.cast_succ,add_mul,one_mul,← add_assoc,exp_add _ (scale t 3000),mul_comm]
  exact mul_le_mul_of_nonneg_left a (exp_pos _).le

theorem start (t : ℝ) (i : ℕ) :
    exp (20*scale t 976000)*r₀ t ≤ rad t i := by
  rw [rad,r₀,← exp_add,exp_le_exp]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (scale_pos t 3000).le]

theorem outside (h : Range t H) (ih : i ≤ times t) :
    rad t i ≤ exp (22*scale t 976000)*r₀ t := by
  rw [r₀,rad,← exp_add,exp_le_exp]
  linarith only [limit h ih,scale_pos t 976000]

theorem ordered (t : ℝ) (i : ℕ) : r₀ t ≤ rad t i := by
  exact (le_mul_of_one_le_left (exp_pos _).le
    (one_le_exp (mul_nonneg (by norm_num) (scale_pos ..).le))).trans (start t i)

theorem error (t : ℝ) (i : ℕ) :
    2*(1/2) ≤ rad t i * SlicePlan.tol t ∧ 1/2 ≤ r₀ t / 2 := by
  rw [SlicePlan.tol,r₀,rad,← exp_add]
  constructor
  · rw [show (2:ℝ)*(1/2) = 1 by norm_num]
    exact one_le_exp (by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (scale_pos t 3000).le])
  · linarith only [one_le_exp (mul_nonneg (by norm_num : (0:ℝ) ≤ 80)
      (scale_pos t 976000).le)]
end Growth.WindowScale
end
@[expose] public noncomputable section
namespace Growth.WindowScale
open Real LabelCaps LogCosts KernelPlan
set_option maxHeartbeats 740000
variable {t H : ℝ} {i J n k : ℕ}
theorem long (n i : ℕ) : n+(len n i+len n i) ≤ len n (i+1) := by
  have l : n ≤ 3^i*n :=
    Nat.le_mul_of_pos_left n (by positivity : 0 < 3^i)
  unfold len
  rw [pow_succ',mul_assoc]
  omega

theorem length_bound (h : Range t H) (ih : i ≤ times t)
    (nc : (n:ℝ) ≤ exp (240*scale t 976000)) :
    (len n i:ℝ) ≤ exp (241*scale t 976000) := by
  have a : (3:ℝ)^i ≤ exp (scale t 976000) := by
    refine (pow_le_pow_left₀ (by norm_num)
      (two_exp h (by norm_num : (1:ℝ) ≤ 3000)) i).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    exact limit h ih
  rw [len,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul a nc (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (le_of_eq (by ring))

theorem capacity (h : Range t H) (ih : i ≤ times t)
    (nc : (n:ℝ) ≤ exp (240*scale t 976000))
    (kc : exp (249*scale t 976000) ≤ (k:ℝ)) :
    len n i ≤ k := by
  have l := length_bound h ih nc
  have e := l.trans ((exp_le_exp.mpr (show 241*scale t 976000 ≤
    249*scale t 976000 by linarith [scale_pos t 976000])).trans kc)
  exact_mod_cast e

theorem returns (h : Range t H) (ih : i ≤ times t)
    (nc : (n:ℝ) ≤ exp (240*scale t 976000))
    (kc : exp (249*scale t 976000) ≤ (k:ℝ)) (jc : (J:ℝ) ≤ scale t 444000) :
    J*(len n i+len n i) ≤ k := by
  have a := length_bound h ih nc
  have b : 2*(J:ℝ) ≤ exp (scale t 976000) := by
    refine (mul_le_mul_of_nonneg_left jc (by norm_num)).trans ?_
    refine (enlarge h.clock (b := 444001) (by norm_num) (by norm_num)).le.trans ?_
    rw [scale,exp_le_exp]
    linarith only [charge h.clock,h.ht,scale_mono h.ht.le (by norm_num : (2:ℝ) ≤ 976000)]
  have e := mul_le_mul b a (by positivity) (exp_pos _).le
  rw [← exp_add] at e
  have m : (J:ℝ)*(len n i+len n i:ℕ) ≤ k := by
    push_cast
    linarith only [e,(exp_le_exp.mpr (show scale t 976000+241*scale t 976000 ≤
      249*scale t 976000 by linarith [scale_pos t 976000])).trans kc]
  exact_mod_cast m
end Growth.WindowScale
end
@[expose] public noncomputable section
namespace Growth.WindowScale
open Real LabelCaps LogCosts KernelPlan
set_option maxHeartbeats 740000
variable {t H : ℝ} {i J n k : ℕ}
theorem slow (h : Range t H) (u : ℕ → ℝ) (pos : 0 < u 0)
    (cost : u (times t) ≤ exp (scale t 4070000)*u 0) :
    ∃ i < times t, u (i+1) ≤ exp (scale t 3120000)*u i := by
  by_contra! step
  have e (i : ℕ) (hi : i ≤ times t) : exp (i*scale t 3120000)*u 0 ≤ u i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,exp_add,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans
        (step i hi).le
  have a := le_of_mul_le_mul_right ((e _ le_rfl).trans cost) pos
  rw [exp_le_exp] at a
  have b := (mul_le_mul_of_nonneg_right (low t) (scale_pos t 3120000).le).trans a
  rw [← scale_add] at b
  have c := enlarge h.clock (by norm_num : (1:ℝ) ≤ 1000000000000)
    (by norm_num : (4070000:ℝ)+1 ≤ 960000+3120000)
  linarith only [b,c]

theorem restrict (h : Range t H) {a b c : ℝ}
    (ca : c ≤ exp (scale t 3120000)*a)
    (ab : a ≤ exp (scale t 3500000)*b) (bp : 0 ≤ b) :
    c ≤ exp (scale t 3500500)*b := by
  have d := ca.trans (mul_le_mul_of_nonneg_left ab (exp_pos _).le)
  rw [← mul_assoc,← exp_add] at d
  apply d.trans
  apply mul_le_mul_of_nonneg_right _ bp
  apply exp_le_exp.mpr
  linarith only [scale_mono h.ht.le (by norm_num : (3120000:ℝ) ≤ 3500000),
    enlarge h.clock (by norm_num : (2:ℝ) ≤ 1000000000000)
      (by norm_num : (3500000:ℝ)+1 ≤ 3500500)]
end Growth.WindowScale
end
@[expose] public noncomputable section
namespace Growth.AffineWindow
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
open WindowScale WordPairs
variable {U₀ : Γ →* Rot E} {S : Finset G} {i : ℕ}
def pool (A : ℕ → Set Γ) (E : Type) [NormedAddCommGroup E] [MulAction Γ E]
    (π : Γ →* G) (T : Finset G) (n J : ℕ) (t : ℝ) (i : ℕ) :=
  T.filter fun y => ∃ g ∈ A (len n i), π g = y ∧ 4*(J:ℝ)*‖g • (0:E)‖ ≤ rad t i

structure Input (A : ℕ → Set Γ) (U₀ : Γ →* Rot E) (M : Submodule ℝ E)
    (π : Γ →* G) (S T : Finset G) (n k J : ℕ) (t : ℝ) : Prop where
  walk : Walk A E
  part : ∀ g, LinearPart g (U₀ g)
  lower : scale t 2980000 ≤ (finrank ℝ E:ℝ)
  upper : (finrank ℝ E:ℝ) ≤ scale t 3001000
  tube : (finrank ℝ M:ℝ) ≤ scale t 2500000
  order : 0 < J
  index : (J:ℝ) ≤ scale t 444000
  pos : 0 < n
  nc : (n:ℝ) ≤ exp (240*scale t 976000)
  kc : exp (249*scale t 976000) ≤ (k:ℝ)
  all : ∀ g ∈ A k, π g ∈ T
  first : ∀ y ∈ S, ∃ g ∈ A 1, π g = y ∧ 4*(J:ℝ)*‖g • (0:E)‖ ≤ rad t 0
  nonempty : S.Nonempty
  volume : (T.card:ℝ) ≤ exp (scale t 4070000)*S.card
  agree : ∀ g ∈ A k, ∀ g' ∈ A k, π g = π g' →
    ∀ x : E, ‖x‖ ≤ exp (22*scale t 976000)*r₀ t → dist (g • x) (g' • x) ≤ 1/2
  move : ∀ R, exp (20*scale t 976000)*r₀ t ≤ R → R ≤ exp (22*scale t 976000)*r₀ t →
    Steer A M n R (r₀ t)

theorem contains (h : Range t H) (w : Input A U₀ M π S T n k J t)
    (ih : i ≤ times t) : S ⊆ pool A E π T n J t i := by
  intro y hy
  obtain ⟨g,e,p,q⟩ := w.first y hy
  have one : 1 ≤ len n i := by change 0 < 3^i*n; have := w.pos; positivity
  have l := extends_to w.walk e one
  have hi := extends_to w.walk l (capacity h ih w.nc w.kc)
  have up : rad t 0 ≤ rad t i := by
    rw [rad,rad,exp_le_exp,Nat.cast_zero,zero_mul]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (scale_pos t 3000).le]
  exact mem_filter.mpr ⟨p ▸ w.all g hi,g,l,p,q.trans up⟩

theorem choose (h : Range t H) (w : Input A U₀ M π S T n k J t) :
    ∃ i < times t, ((pool A E π T n J t (i+1)).card:ℝ) ≤
      exp (scale t 3120000)*(pool A E π T n J t i).card := by
  have a := card_le_card (contains h w (Nat.zero_le _))
  have b : (pool A E π T n J t (times t)).card ≤ T.card :=
    card_le_card (filter_subset ..)
  apply slow h (fun i => (pool A E π T n J t i).card)
  · exact_mod_cast (card_pos.mpr w.nonempty).trans_le a
  · exact (Nat.cast_le.mpr b).trans
      (w.volume.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (exp_pos _).le))
end Growth.AffineWindow
end
@[expose] public noncomputable section
namespace Growth.AffineWindow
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
open WindowScale WordPairs
variable {U₀ : Γ →* Rot E} {S : Finset G} {i : ℕ}
theorem cover (h : Range t H) (w : Input A U₀ M π S T n k J t)
    (ih : i < times t) {g : Γ} (l : g ∈ A (n+(len n i+len n i)))
    (e : ‖g • (0:E)‖ ≤ 3*rad t i+r₀ t) :
    π g ∈ pool A E π T n J t (i+1) := by
  have l' := extends_to w.walk l (long n i)
  have p := w.all _ (extends_to w.walk l' (capacity h ih w.nc w.kc))
  refine mem_filter.mpr ⟨p,g,l',rfl,?_⟩
  have x : ‖g • (0:E)‖ ≤ 4*rad t i := by linarith only [ordered t i,e]
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) J),consecutive h w.index i]

omit [Fintype ι] in
theorem window (h : Range t H) (w : Input A U₀ M π S T n k J t)
    (ih : i < times t) (l : ∀ j, s j ∈ A (len n i))
    (inj : Function.Injective (π ∘ s))
    (small : ∀ j, 4*(J:ℝ)*‖s j • (0:E)‖ ≤ rad t i) :
    Window A E π s (pool A E π T n J t (i+1)) J n (len n i) k (rad t i) (r₀ t) (1/2) := by
  refine ⟨w.order,l,inj,small,fun _ y z => cover h w ih y z,
    (long n i).trans (capacity h ih w.nc w.kc),
    WindowScale.returns h ih.le w.nc w.kc w.index,(error t i).2,?_⟩
  exact fun _ a _ b e x hx => w.agree _ a _ b e x (hx.trans (outside h ih.le))

theorem take (h : Range t H) (w : Input A U₀ M π S T n k J t)
    (ih : i < times t)
    (slow : ((pool A E π T n J t (i+1)).card:ℝ) ≤
      exp (scale t 3120000)*(pool A E π T n J t i).card)
    (u : ι ↪ G) (inC : ∀ j, u j ∈ pool A E π T n J t i)
    (density : ((pool A E π T n J t i).card:ℝ) ≤ exp (scale t 3500000)*Fintype.card ι) :
    ∃ s : ι → Γ, (∀ j, π (s j) = u j) ∧
      Data A U₀ M π s (pool A E π T n J t (i+1)) J n (len n i) k t (rad t i) (r₀ t) (1/2) := by
  have p (j) : ∃ g ∈ A (len n i), π g = u j ∧
      4*(J:ℝ)*‖g • (0:E)‖ ≤ rad t i := (mem_filter.mp (inC j)).2
  choose s l y r using p
  have e : π ∘ s = u := funext y
  have inj : Function.Injective (π ∘ s) := by rw [e]; exact u.injective
  have lo := start t i
  have up := outside h ih.le
  refine ⟨s,y,w.walk,w.part,window h w ih l inj r,w.move _ lo up,exp_pos _,lo,up,
    (error t i).1,w.lower,w.upper,w.tube,w.index,?_⟩
  exact WindowScale.restrict h slow density (by positivity)
end Growth.AffineWindow
end
@[expose] public noncomputable section
namespace Growth.AffineWindow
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
open WindowScale WordPairs
variable {U₀ : Γ →* Rot E} {S : Finset G} {i : ℕ}
def Available (A : ℕ → Set Γ) (U₀ : Γ →* Rot E) (M : Submodule ℝ E) (π : Γ →* G)
    (C : Finset G) (J k : ℕ) (t : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι ↪ G), (∀ j, u j ∈ C) →
    (C.card:ℝ) ≤ exp (scale t 3500000)*Fintype.card ι →
    ∃ (s : ι → Γ) (T : Finset G) (n m : ℕ) (R r : ℝ), (∀ j, π (s j) = u j) ∧
      Data A U₀ M π s T J n m k t R r (1/2)

theorem available (h : Range t H) (w : Input A U₀ M π S T n k J t) :
    ∃ C : Finset G, S ⊆ C ∧ C.Nonempty ∧
      Available A U₀ M π C J k t := by
  obtain ⟨i,ih,p⟩ := choose h w
  have sub := contains h w ih.le
  refine ⟨_,sub,w.nonempty.mono sub,?_⟩
  intro ι f u l d
  obtain ⟨s,y,b⟩ := take h w ih p u l d
  exact ⟨s,_,_,_,_,_,y,b⟩
end Growth.AffineWindow
end
@[expose] public noncomputable section
namespace Growth.MatchedLabels
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type*} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
open TraceWords
variable {F Γ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Group Γ] [MulAction Γ F] {B : ℕ → Set Γ}
  {M : Submodule ℝ F} {ν : Γ →* G} {T : Finset G}
  {J K b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
open JoinedWindows
variable {C S : Finset G}
theorem obstruction [Nonempty ι] (h : Range t H)
    (c₀ : AffineWindow.Available B U₀ M ν C J k t)
    (labels : ι ↪ G) (inc : ∀ i, labels i ∈ C)
    (portion : (C.card:ℝ) ≤ exp (scale t 3500000)*Fintype.card ι)
    (g : G) (single : ∀ i, L (s i) ≤ 1)
    (matchLabels : ∀ i, π (s i) = g * labels i)
    (w : TraceWords.Action L π A P n m t σ)
    (v₀ : Pick L π v (10*n))
    (u : LawTest L π A P O μ n m t H)
    (lo : exp H ≤ (Fintype.card κ:ℝ)) (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (cap : Small (univ.map (reps w v₀)) (level P) t H)
    (bands : Bands L π A P n J K t H) (seed : Seed L π A P n K t) :
    False := by
  obtain ⟨a,T',n',m',R',r',ag,d⟩ := c₀ ι labels inc portion
  have l := match_at L π s ν a single g (fun i => (matchLabels i).trans
    (congrArg (fun z => g*z) (ag i).symm))
  exact JoinedWindows.impossible h d w v₀ l u lo up cap bands seed

def Compatible (C : Finset G) (L : Λ → ℕ) (π : Λ →* G)
    (t : ℝ) : Prop :=
  ∃ (ι : Type) (d : Fintype ι) (_ : Nonempty ι) (labels : ι ↪ G) (s : ι → Λ) (g : G),
    (∀ i, labels i ∈ C) ∧ (C.card:ℝ) ≤ exp (scale t 3500000)*(@Fintype.card ι d) ∧
    (∀ i, L (s i) ≤ 1) ∧ ∀ i, π (s i) = g * labels i
end Growth.MatchedLabels
end
@[expose] public noncomputable section
namespace Growth.MatchedLabels
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Front.Moving
open Finset LabelCaps LogCosts RiseCore TensorProduct
open Real (exp exp_pos exp_le_exp)
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Law E} {P : Submodule ℝ E}
  {O Y : Finset (Rot E)} {U : Rot E} {t H σ δ w : ℝ}
open ProjectedFibre
variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : κ ↪ Rot E}
  {D g : ℝ} {X : ι → Rot E}
open CloudMean WordContradiction
variable {Λ : Type} [Group Λ] {G : Type*} [Group G]
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E}
  {v : κ → Λ} {s : ι → Λ} {z : Λ} {n m r : ℕ}
open TraceWords
variable {F Γ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Group Γ] [MulAction Γ F] {B : ℕ → Set Γ}
  {M : Submodule ℝ F} {ν : Γ →* G} {T : Finset G}
  {J K b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
open JoinedWindows
variable {C S : Finset G}
theorem excludes (h : Range t H)
    (c₀ : AffineWindow.Available B U₀ M ν C J k t)
    (w : TraceWords.Action L π A P n m t σ)
    (v₀ : Pick L π v (10*n))
    (u : LawTest L π A P O μ n m t H)
    (lo : exp H ≤ (Fintype.card κ:ℝ)) (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (cap : Small (univ.map (reps w v₀)) (level P) t H)
    (bands : Bands L π A P n J K t H) (seed : Seed L π A P n K t) :
    ¬ Compatible C L π t := by
  rintro ⟨ι,fi,ne,labels,s,g,inc,portion,single,m⟩
  let := fi
  let := ne
  exact obstruction h c₀ labels inc portion g single m w v₀ u lo up cap bands seed

omit [FiniteDimensional ℝ F] in
theorem choose (h : Range t H) (w : AffineWindow.Input B U₀ M ν S T b k J t) :
    ∃ C : Finset G, S ⊆ C ∧ C.Nonempty ∧ AffineWindow.Available B U₀ M ν C J k t :=
  AffineWindow.available h w
end Growth.MatchedLabels
end
