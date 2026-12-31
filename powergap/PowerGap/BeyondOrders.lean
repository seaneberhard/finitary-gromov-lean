/- Growth project. A projection test for orders up to N to the power 3/4.
   Apache-2.0. -/
module
public import PowerGap.BeyondPolarization
public import PowerGap.UniformDigit
public import PowerGap.FrontDetectDecay
public import PowerGap.FrontReturnPoint
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public noncomputable section
namespace Growth.OrderWindow
open Real LabelCaps LogCosts Module Finset
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 820000
set_option exponentiation.threshold 2000000000
variable {t H a b c x y : ℝ} {d k n q h : ℕ}
def width (t : ℝ) := ⌈scale t 187500⌉₊
def layers (t : ℝ) := ⌈scale t 30⌉₊
def depth (t : ℝ) := ⌈scale t 2050000⌉₊
def orders (t : ℝ) := ⌊scale t 750000⌋₊
def eps (t : ℝ) := exp (-scale t 970000)

structure Size (t : ℝ) (d : ℕ) : Prop where
  clock : 1000000000000 ≤ t
  lower : scale t 2999999 ≤ d
  upper : (d:ℝ) ≤ scale t 3000001

theorem positive (ht : 1000000000000 ≤ t) : 0 < t := by linarith

theorem wide (ht : 1000000000000 ≤ t) (ha : 1 ≤ a) :
    1000000000000 ≤ scale t a :=
  (scale_one ht).le.trans (scale_mono (positive ht).le ha)

theorem times (a₁ : x ≤ scale t a) (b₀ : 0 ≤ y) (b₁ : y ≤ scale t b) :
    x*y ≤ scale t (a+b) := by
  rw [scale_add]
  exact mul_le_mul a₁ b₁ b₀ (scale_pos ..).le

theorem ceil_le (ht : 1000000000000 ≤ t) (ha : 0 ≤ a) (e : a+1 ≤ b) :
    (⌈scale t a⌉₊:ℝ) ≤ scale t b := by
  have : (⌈scale t a⌉₊:ℝ) < scale t a+1 := Nat.ceil_lt_add_one (scale_pos ..).le
  linarith only [this,one_scale (positive ht).le ha,
    double_scale (by linarith : 2 ≤ t) e]

theorem log_size (ht : 1000000000000 ≤ t) (hh : x ≤ scale t a) (hx : 0 < x)
    (ha : a ≤ 100000000) :
    log x ≤ scale t 2 := by
  have v := log_le_log hx hh
  rw [scale,log_exp] at v
  nlinarith only [v,charge ht,positive ht,ha]

theorem log_ord (ht : 1000000000000 ≤ t) :
    (Nat.log 2 (orders t):ℝ) ≤ scale t 2 := by
  have hs : 2 ≤ orders t := Nat.le_floor (by norm_num; linarith [wide ht (a:=750000) (by norm_num)])
  have ll : (2:ℝ)^Nat.log 2 (orders t) ≤ scale t 750000 := by
    have l : 2^Nat.log 2 (orders t) ≤ orders t := Nat.pow_log_le_self _ (by omega)
    exact le_trans (by exact_mod_cast l : (2:ℝ)^Nat.log 2 (orders t) ≤ orders t)
      (Nat.floor_le (scale_pos ..).le)
  have z := log_le_log (by positivity) ll
  rw [log_pow,scale,log_exp] at z
  nlinarith only [z,half_log_two,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (orders t)),positive ht,charge ht]
end Growth.OrderWindow
end
@[expose] public noncomputable section
namespace Growth.OrderWindow
open Real LabelCaps LogCosts Module Finset
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 820000
set_option exponentiation.threshold 2000000000
variable {t H a b c x y : ℝ} {d k n q h : ℕ}
theorem work_size (ht : 1000000000000 ≤ t) :
    ((depth t+1 : ℕ):ℝ) * DigitTest.work (width t) ≤ scale t 2987520 := by
  have u : (width t:ℝ) ≤ scale t 187501 := ceil_le ht (a:=187500) (by norm_num) (by norm_num)
  have v : (depth t:ℝ) ≤ scale t 2050001 := ceil_le ht (a:=2050000) (by norm_num) (by norm_num)
  have b : 1 ≤ (width t:ℝ) :=
    (one_scale (positive ht).le (by norm_num : (0:ℝ) ≤ 187500)).trans (Nat.le_ceil _)
  have w : 1 ≤ (depth t:ℝ) :=
    (one_scale (positive ht).le (by norm_num : (0:ℝ) ≤ 2050000)).trans (Nat.le_ceil _)
  have p : 6*(width t:ℝ)+1 ≤ scale t 187502 :=
    le_trans (by linarith only [u,b] : _ ≤ 7*scale t 187501)
      (enlarge ht (by norm_num) (by norm_num)).le
  have q : 4*(6*(width t:ℝ)) ≤ scale t 187502 :=
    le_trans (by linarith only [u] : _ ≤ 24*scale t 187501)
      (enlarge ht (by norm_num) (by norm_num)).le
  have r : (depth t:ℝ)+1 ≤ scale t 2050002 :=
    le_trans (by linarith only [v,w] : _ ≤ 2*scale t 2050001)
      (enlarge ht (by norm_num) (by norm_num)).le
  have p4 := pow_le_pow_left₀ (by positivity) p 4
  rw [scale_mul] at p4
  unfold DigitTest.work
  push_cast
  exact (times r (by positivity) (times p4 (by positivity) q)).trans
    (scale_mono (positive ht).le (by norm_num))

theorem room (s : Size t d) (lo : d ≤ 4*n) :
    DigitTest.Room (n-1) (width t) (orders t) (depth t) ∧ 4*orders t ≤ n ∧
      4 ≤ n-1 ∧ depth t ≤ n-1 := by
  have ht := s.clock
  have hp := (positive ht).le
  have b : (4:ℝ)*scale t 2999998 < scale t 2999999 :=
    enlarge ht (by norm_num) (by norm_num)
  have l : scale t 2999998 ≤ n := by
    have ll : (d:ℝ) ≤ 4*n := by exact_mod_cast lo
    linarith only [s.lower,b,ll]
  have o : (orders t:ℝ) ≤ scale t 750000 := Nat.floor_le (scale_pos ..).le
  have f : 4*orders t ≤ n := by
    have r := (enlarge ht (x:=4) (a:=750000) (b:=2999998) (by norm_num) (by norm_num)).le
    exact_mod_cast (show 4*(orders t:ℝ) ≤ n from by linarith only [o,l,r])
  have g : 2 ≤ orders t := Nat.le_floor (by norm_num; linarith [wide ht (a:=750000) (by norm_num)])
  have w : orders t ≤ width t^4 := by
    have p := pow_le_pow_left₀ (scale_pos t 187500).le (Nat.le_ceil _) 4
    rw [scale_mul,show (187500:ℝ)*(4:ℕ)=750000 by norm_num] at p
    exact_mod_cast o.trans p
  have use : 2*scale t 2987520 < scale t 2999998 :=
    double_scale (by linarith) (by norm_num)
  have k : (depth t+1)*DigitTest.work (width t) < n := by
    have z := work_size ht
    exact_mod_cast (show ((depth t+1 : ℕ):ℝ) * DigitTest.work (width t) < n from by
      linarith only [use,z,l,scale_pos t 2987520])
  have m : depth t < n := by
    have c : (depth t:ℝ) ≤ scale t 2050001 := ceil_le ht (a:=2050000) (by norm_num) (by norm_num)
    exact_mod_cast (show (depth t:ℝ) < n from by
      linarith only [l,c,use,scale_pos t 2987520,scale_mono hp (by norm_num : (2050001:ℝ) ≤ 2987520)])
  exact ⟨⟨Nat.ceil_pos.mpr (scale_pos ..),g,by omega,w,by omega⟩,f,by omega,by omega⟩
end Growth.OrderWindow
end
@[expose] public noncomputable section
namespace Growth.OrderWindow
open Real LabelCaps LogCosts Module Finset
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 820000
set_option exponentiation.threshold 2000000000
variable {t H a b c x y : ℝ} {d k n q h : ℕ}
theorem bill (ht : 1000000000000 ≤ t) (bound : (k:ℝ) ≤ scale t 3000001) :
    64*k*Nat.log 2 (orders t) ≤ 132489*(k*layers t) ∧
      DigitTest.scale k^(109*k*Nat.log 2 (orders t)) ≤ exp (8300*(↑(k*layers t):ℝ)) := by
  have big : scale t 4 ≤ layers t :=
    (scale_mono (positive ht).le (by norm_num : (4:ℝ) ≤ 30)).trans (Nat.le_ceil _)
  have lo := log_ord ht
  have g : Nat.log 2 (orders t) ≤ layers t := by
    exact_mod_cast lo.trans ((scale_mono (positive ht).le (by norm_num : (2:ℝ) ≤ 4)).trans big)
  refine ⟨by rw [mul_assoc]; exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _ g),?_⟩
  have w : DigitTest.scale k ≤ scale t 3000002 := by
    unfold DigitTest.scale
    have x := wide ht (a:=3000001) (by norm_num)
    exact le_trans (by linarith only [x,bound] : _ ≤ 12*scale t 3000001)
      (enlarge ht (by norm_num) (by norm_num)).le
  have p : 0 < DigitTest.scale k := by unfold DigitTest.scale;positivity
  have f := log_size ht w p (by norm_num)
  have z : (Nat.log 2 (orders t):ℝ)*log (DigitTest.scale k) ≤ layers t := by
    apply le_trans _ big
    rw [show (4:ℝ)=2+2 by norm_num,scale_add]
    rw [mul_comm (_:ℝ) (log _)]
    exact mul_le_mul f lo (Nat.cast_nonneg _) (scale_pos ..).le
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_exp,log_pow]
  push_cast
  calc
    _ = 109*k*((Nat.log 2 (orders t):ℝ)*log (DigitTest.scale k)) := by ring
    _ ≤ 109*k*(layers t:ℝ) := mul_le_mul_of_nonneg_left z (by positivity)
    _ ≤ _ := by nlinarith [show 0 ≤ (k:ℝ)*layers t by positivity]

theorem fit (s : Size t d) (lo : d ≤ 4*n) (hi : n ≤ d) :
    DigitTest.Parameters n (n-1) (orders t) (layers t) (depth t) := by
  obtain ⟨a,b,c,e⟩ := room s lo
  have d' : ((n-1:ℕ):ℝ) ≤ scale t 3000001 :=
    (Nat.cast_le.mpr (show n-1 ≤ d by omega)).trans s.upper
  have f := bill s.clock d'
  exact ⟨⟨_,a⟩,by omega,b,c,Nat.ceil_pos.mpr (scale_pos ..),e,f.1,f.2⟩
end Growth.OrderWindow
end


/- Growth project. A large family must contain a pair outside the projected return tests.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.OrderWindow
open BGT.Gap.Power.Rotations.Front Growth.ScalarGrid.Compression
open Real LabelCaps LogCosts Module Finset
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 820000
set_option exponentiation.threshold 2000000000
variable {t H a b c x y : ℝ} {d k n q h : ℕ}
theorem eps_small (ht : 1000000000000 ≤ t) (ha : a ≤ 9000000) :
    scale t a*eps t ≤ exp (-scale t 969999) := by
  have e : a*t ≤ scale t 969999 :=
    (le_trans (mul_le_mul_of_nonneg_right ha (positive ht).le)
      (show 9000000*t ≤ scale t 2 by linarith [charge ht,positive ht])).trans
        (scale_mono (positive ht).le (by norm_num))
  rw [scale,eps,←exp_add,exp_le_exp]
  linarith only [e,double_scale (by linarith : 2 ≤ t) (by norm_num : (969999:ℝ)+1 ≤ 970000)]

theorem tick (ht : 1000000000000 ≤ t) :
    4*((orders t:ℝ)*eps t+eps t) ≤ exp (-scale t 969999) ∧
      (orders t:ℝ)*(orders t*(orders t*eps t+eps t)) ≤ 1/1000 := by
  have a : (orders t:ℝ) ≤ scale t 750000 := Nat.floor_le (scale_pos ..).le
  have e : 0 < eps t := exp_pos _
  have b := wide ht (a:=750000) (by norm_num)
  have c : 4*((orders t:ℝ)+1) ≤ scale t 750001 :=
    le_trans (by linarith only [a,b] : _ ≤ 8*scale t 750000)
      (enlarge ht (by norm_num) (by norm_num)).le
  have u : (orders t:ℝ)+1 ≤ scale t 750001 := by linarith only [c,Nat.cast_nonneg (α:=ℝ) (orders t)]
  have g := times a (by positivity) (times a (by positivity) u)
  have h : exp (-scale t 969999) ≤ 1/1000 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith [add_one_le_exp (scale t 969999),wide ht (a:=969999) (by norm_num)])
  constructor
  · convert (mul_le_mul_of_nonneg_right c e.le).trans (eps_small ht (by norm_num)) using 1
    ring
  · convert (mul_le_mul_of_nonneg_right g e.le).trans ((eps_small ht (by norm_num)).trans h) using 1
    ring

theorem cost (s : Size t d) :
    DigitCost d d (orders t) (layers t) (depth t) (eps t) := by
  have e := tick s.clock
  have f : exp (-scale t 969999) ≤ 1 := exp_le_one_iff.mpr (by linarith [scale_pos t 969999])
  exact ⟨fun _ l u => ⟨fit s l u,u⟩,(exp_pos _).le,by linarith only [e.1,f],e.2⟩
end Growth.OrderWindow
end
@[expose] public noncomputable section
namespace Growth.OrderWindow
open BGT.Gap.Power.Rotations.Front Growth.ScalarGrid.Compression
open Real LabelCaps LogCosts Module Finset
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 820000
set_option exponentiation.threshold 2000000000
variable {t H a b c x y : ℝ} {d k n q h : ℕ}
def degree (t : ℝ) (d : ℕ) := 264980*(d*layers t)

theorem charge_terms (s : Size t d) :
    (degree t d:ℝ) ≤ scale t 3000033 ∧
      273282*(↑(d*layers t):ℝ) ≤ scale t 3000033 := by
  have h := ceil_le s.clock (by norm_num : (0:ℝ) ≤ 30) (b:=31) (by norm_num)
  have u : (layers t:ℝ) ≤ scale t 31 := h
  have a : ((d*layers t:ℕ):ℝ) ≤ scale t 3000032 := by
    rw [Nat.cast_mul, show (3000032:ℝ)=3000001+31 by norm_num]
    exact times s.upper (Nat.cast_nonneg _) u
  have b := (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 273282)).trans
    (enlarge s.clock (b:=3000033) (by norm_num) (by norm_num)).le
  refine ⟨?_,b⟩
  unfold degree
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [b,Nat.cast_nonneg (α:=ℝ) (d*layers t)]

theorem loss (s : Size t d) :
    digitLoss d (orders t) (layers t) (depth t) (eps t) ≤ exp (-scale t 3015000) := by
  have u := (charge_terms s).2
  have h := (tick s.clock).1
  have e : 0 < eps t := exp_pos _
  have b : scale t 2050000 ≤ ((depth t+1:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have g : scale t 3019999 ≤ ((depth t+1:ℕ):ℝ)*scale t 969999 := by
    rw [show (3019999:ℝ)=2050000+969999 by norm_num,scale_add]
    exact mul_le_mul_of_nonneg_right b (scale_pos ..).le
  unfold digitLoss ceilingCost
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (exp_pos _).le).trans ?_
  rw [←exp_nat_mul,←exp_add,exp_le_exp]
  linarith only [g,u,scale_mono (positive s.clock).le (by norm_num : (3000033:ℝ) ≤ 3015000),
    double_scale (by linarith [s.clock] : 2 ≤ t) (by norm_num : (3015000:ℝ)+1 ≤ 3019999)]

theorem row_price (s : Size t d) :
    2*(filterRank d (finrank ℝ ℝ) 1 (degree t d):ℝ) < exp (scale t 3000100) := by
  have ht := s.clock
  have b : (d:ℝ)^2+1 ≤ scale t 6000003 := by
    have c := pow_le_pow_left₀ (Nat.cast_nonneg _) s.upper 2
    rw [scale_mul,show (3000001:ℝ)*(2:ℕ)=6000002 by norm_num] at c
    exact le_trans (by linarith only [c,wide ht (a:=6000002) (by norm_num)] :
      _ ≤ 2*scale t 6000002) (double_scale (by linarith) (by norm_num)).le
  have c := log_size ht b (by positivity) (by norm_num)
  have e := times (charge_terms s).1 (show 0 ≤ log ((d:ℝ)^2+1) from log_nonneg (by nlinarith)) c
  simp only [filterRank,Module.finrank_self,show 1+1-1=1 by decide,Nat.choose_self,
    one_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  apply (log_lt_log_iff (by positivity) (exp_pos _)).mp
  rw [log_mul (by norm_num) (by positivity),log_exp,log_pow]
  linarith only [unit_log_two,e,wide ht (a:=3000033+2) (by norm_num),
    double_scale (by linarith : 2 ≤ t) (by norm_num : (3000033:ℝ)+2+1 ≤ 3000100)]

theorem small (s : Size t d) :
    2*(filterRank d (finrank ℝ ℝ) 1 (degree t d):ℝ)*(exp (-scale t 3015000)^1)^2 ≤ 1 := by
  rw [pow_one]
  refine (mul_le_mul_of_nonneg_right (row_price s).le (by positivity)).trans ?_
  rw [←exp_nat_mul,←exp_add,exp_le_one_iff]
  push_cast
  linarith only [scale_pos t 3015000,scale_mono (positive s.clock).le
    (by norm_num : (3000100:ℝ) ≤ 3015000)]
end Growth.OrderWindow
end
@[expose] public noncomputable section
namespace Growth.OrderWindow
open BGT.Gap.Power.Rotations.Front Growth.ScalarGrid.Compression
open Real LabelCaps LogCosts Module Finset
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 820000
set_option exponentiation.threshold 2000000000
variable {t H a b c x y : ℝ} {d k n q h : ℕ}
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P : Submodule ℝ E} {X : Rot E}

def Returns (P : Submodule ℝ E) (X : Rot E) (t : ℝ) : Prop :=
  ∃ r : ℕ, 1 < r ∧ r ≤ orders t ∧ commError P.starProjection X ≤ eps t ∧
    ‖op (X^r)-1‖ ≤ eps t ∧
    (∑ j ∈ range (r-1), |tau (P.starProjection*op (X^(j+1)))|) ≤ 1/40

omit [Nontrivial E] in
theorem near (h : Returns P X t) :
    DigitNear P 0 X (orders t) (eps t) := by
  obtain ⟨r,a,b,c,v,e⟩ := h
  refine ⟨r,a,b,c,⟨1,norm_one,fun _ => Complex.one_im,fun x => ?_⟩,
    (fun j => |tau (P.starProjection*op (X^j))|),fun j _ _ => ⟨le_rfl,?_⟩,e⟩
  · have m := (op (X^r)-1).le_of_opNorm_le v (x:E)
    simpa using m
  · simp only [zero_mul,map_zero,abs_zero]
    exact abs_nonneg _

theorem count [Fintype I] (s : Size t (finrank ℝ E)) (p : finrank ℝ E ≤ 2*finrank ℝ P)
    (f : I → Rot E) (all : ∀ i j, i ≠ j → Returns P ((f i)⁻¹*f j) t) :
    (Fintype.card I:ℝ) < exp (scale t 3000100) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  have : Nontrivial P := finrank_pos_iff.mp (show 0 < finrank ℝ P by omega)
  have sz : Fintype.card I ≤ 2*filterRank (finrank ℝ E) (finrank ℝ ℝ) 1 (degree t (finrank ℝ E)) := by
    apply row_rank f _ (small s)
    intro W one rows
    have u : ScalarList (0 : E →L[ℝ] E) 0 := Or.inl ⟨rfl,rfl⟩
    have h : Preserves P 0 := by intro x;simp
    obtain ⟨T,mem,diag,_,hit⟩ :=
      digit_matrix u h f (fun _ _ => Commute.zero_left _) one rows p (cost s)
    refine ⟨T,mem,diag,fun i j ne => ?_⟩
    rw [pow_one]
    exact (hit i j (near (all i j ne))).trans (loss s)
  exact lt_of_le_of_lt (by exact_mod_cast sz :
    (Fintype.card I:ℝ) ≤ 2*(filterRank (finrank ℝ E) (finrank ℝ ℝ) 1 (degree t (finrank ℝ E)):ℝ))
      (row_price s)

theorem pair (s : Size t (finrank ℝ E)) (p : finrank ℝ E ≤ 2*finrank ℝ P)
    (F : Finset I) (f : I → Rot E) (huge : exp (scale t 3000100) ≤ (F.card:ℝ)) :
    ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ ¬ Returns P ((f i)⁻¹*f j) t := by
  by_contra! h
  have m := count s p (fun i : F => f i)
    (fun i j ne => h i i.property j j.property (fun e => ne (Subtype.ext e)))
  rw [Fintype.card_coe] at m
  exact m.not_ge huge
end Growth.OrderWindow
end

/- Growth project. Order and trace at three different cardinality thresholds.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.OrderSearch
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Sketch.Spectrum
open LabelCaps LogCosts Module Finset
open Real (exp exp_pos exp_lt_exp exp_le_exp log)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H x u σ : ℝ} {d k n q h m r v i j l : ℕ}
  {E I G F : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {X : Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Finset I} {f : I → Rot E} {g : I → G}
def precision (t : ℝ) := exp (-scale t 999400)

def Works (A : Finset I) (g : I → G) (f : I → Rot E) (q : ℕ) (t : ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ n : ℕ, 0 < n → n ≤ q →
    let X := (f a)⁻¹*f b
    (((g a)⁻¹*g b)^n = 1 → ‖op (X^n)-1‖ ≤ precision t) ∧
    (((g a)⁻¹*g b)^n ≠ 1 → |tau (op (X^n))| ≤ 1/100)

def Free (x : G) (q : ℕ) := ∀ n : ℕ, 0 < n → n ≤ q → x^n ≠ 1

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem power_dist (X : Rot E) (n : ℕ) :
    ‖op (X^n)-1‖ ≤ (n:ℝ)*‖op X-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,map_mul,Nat.cast_succ,add_mul,one_mul,add_comm]
    have e : op (X^n)*op X-1 = op (X^n)*(op X-1)+(op (X^n)-1) := by noncomm_ring
    rw [e]
    refine (norm_add_le ..).trans (add_le_add ?_ ih)
    exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_op _))

omit [Nontrivial E] in
theorem bias_eq (X : Rot E) : bias 0 X = |tau (op X)| := by
  simp only [bias,ctau_zero,Complex.norm_real,Real.norm_eq_abs]

theorem bias_loss (X : Rot E) : 1-bias 0 X ≤ ‖op X-1‖ := by
  have e := tau_norm (op X-1)
  rw [map_sub,tau_one,Real.norm_eq_abs] at e
  rw [bias_eq]
  linarith only [e,neg_le_abs (tau (op X)-1),le_abs_self (tau (op X))]

theorem flat (h : ‖op X-1‖ ≤ precision t) (fit : (m:ℝ)*precision t ≤ σ^2) :
    FlatPowers 0 X m σ := by
  intro i hi
  exact (bias_loss _).trans ((power_dist X i).trans ((mul_le_mul (Nat.cast_le.mpr hi)
    h (norm_nonneg _) (Nat.cast_nonneg _)).trans fit))

theorem at_one (m : ℕ) (σ : ℝ) : FlatPowers (0:E →L[ℝ] E) 1 m σ := by
  intro j _
  rw [one_pow,bias_eq,map_one,tau_one,abs_one,sub_self]
  exact sq_nonneg _
end Growth.OrderSearch
end
@[expose] public noncomputable section
namespace Growth.OrderSearch
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Sketch.Spectrum
open LabelCaps LogCosts Module Finset
open Real (exp exp_pos exp_lt_exp exp_le_exp log)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H x u σ : ℝ} {d k n q h m r v i j l : ℕ}
  {E I G F : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {X : Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Finset I} {f : I → Rot E} {g : I → G}
theorem protect (a : Works S g f q t) (fit : (m:ℝ)*precision t ≤ σ^2) :
    ReturnFamily 0 m q σ S f := by
  intro u hu v hv
  refine ⟨Commute.zero_left _,fun j cap high => ?_⟩
  by_cases eq : u = v
  · subst v
    rw [inv_mul_cancel,one_pow]
    exact at_one m σ
  by_cases jp : 0 < j
  · obtain ⟨c,e⟩ := a u hu v hv eq j jp cap
    apply flat _ fit
    apply c
    by_contra bad
    rw [bias_eq] at high
    exact high.not_ge (e bad)
  rw [show j=0 by omega,pow_zero]
  exact at_one m σ

omit [Nontrivial E] in
theorem quiet (a : Works S g f q t) (qp : 0 < q) (inj : Set.InjOn g ↑S) :
    ThinFamily S f 0 := by
  intro u hu v hv ne
  have e : ((g u)⁻¹*g v)^1 ≠ 1 := by
    rw [pow_one]
    exact fun h => ne (inj hu hv (inv_mul_eq_one.mp h))
  rw [bias_eq]
  simpa only [pow_one] using (a u hu v hv ne 1 (by decide) qp).2 e

theorem longer (a : Works S g f q t) (tiny : precision t ≤ 1/2)
    {u v : I} (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
    (avoid : ¬ Resonance 0 q ((f u)⁻¹*f v)) :
    Free ((g u)⁻¹*g v) q := by
  intro j jp cap eq
  have e := (bias_loss _).trans (((a u hu v hv ne j jp cap).1 eq).trans tiny)
  exact avoid ⟨j,mem_Icc.mpr ⟨jp,cap⟩,by linarith only [e]⟩
end Growth.OrderSearch
end
@[expose] public noncomputable section
namespace Growth.OrderSearch
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Sketch.Spectrum
open LabelCaps LogCosts Module Finset
open Real (exp exp_pos exp_lt_exp exp_le_exp log)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H x u σ : ℝ} {d k n q h m r v i j l : ℕ}
  {E I G F : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {X : Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Finset I} {f : I → Rot E} {g : I → G}
structure Cost (v q d k h j l i : ℕ) (t : ℝ) : Prop where
  big : 6000001 ≤ v
  bound : d ≤ v^3000001
  pos : 0 < q
  top : q ≤ v^k
  low : 3 ≤ h
  high : h ≤ 2000000
  span : k ≤ 757761
  room : 2+(h+k+19) ≤ j
  space : j ≤ l
  limit : l ≤ 3000001
  angle : l < j+(i+i)
  phase : 3+j ≤ 999000+h
  small : i+1 ≤ 10000000
  fit : ((2^(v^999100):ℕ):ℝ)*precision t ≤ invPower v 4^2
  tiny : precision t ≤ 1/2

theorem extract (b : Cost v q (finrank ℝ E) k h j l i t) (a : Works S g f q t)
    (inj : Set.InjOn g ↑S) (z : I → F) (unit : ∀ u ∈ S, ‖z u‖ = 1)
    (size : finrank ℝ F ≤ finrank ℝ E*v^l) (large : 2^(finrank ℝ E*v^(j+4)) < S.card) :
    ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ Free ((g u)⁻¹*g w) q ∧ invPower v (i+2) < |⟪z u,z w⟫| := by
  obtain ⟨p⟩ := build_screen (labels_card (E:=E)) b.big finrank_pos b.bound b.pos
    (b.top.trans (Nat.pow_le_pow_right (by have := b.big;omega) b.span))
    b.low b.high (by decide : 4 ≤ 4) (by decide : 3 < 999000) (by decide : 999000 < 999100)
  have f0 : ScalarList (0:E →L[ℝ] E) 0 := Or.inl ⟨rfl,rfl⟩
  by_contra! bad
  refine large.not_ge (detect_card b.big p f0 S f (protect a b.fit) (quiet a b.pos inj)
    z unit b.bound size b.room b.space b.limit b.angle (degree_price b.big b.top _ _)
      (detect_decay b.big b.phase b.small _) ?_)
  intro u hu w hw ne
  exact or_iff_not_imp_right.mpr fun avoid => bad u hu w hw ne (longer a b.tiny hu hw ne avoid)
end Growth.OrderSearch
end
@[expose] public noncomputable section
namespace Growth.OrderSearch
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Sketch.Spectrum
open LabelCaps LogCosts Module Finset
open Real (exp exp_pos exp_lt_exp exp_le_exp log)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H x u σ : ℝ} {d k n q h m r v i j l : ℕ}
  {E I G F : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {X : Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Finset I} {f : I → Rot E} {g : I → G}
def base (t : ℝ) := ⌈scale t 1⌉₊

theorem size_base (ht : 1000000000000 ≤ t) : 6000001 ≤ base t :=
  by
  exact_mod_cast (show (6000001:ℝ) ≤ base t from (le_trans (by linarith only [scale_one ht] :
    (6000001:ℝ) ≤ scale t 1) (Nat.le_ceil _)))

theorem low_base (t : ℝ) (m : ℕ) : scale t m ≤ ((base t^m:ℕ):ℝ) := by
  rw [Nat.cast_pow,show (m:ℝ)=1*m by ring,←scale_mul]
  exact pow_le_pow_left₀ (scale_pos ..).le (Nat.le_ceil _) _

theorem high_base (ht : 1000000000000 ≤ t) (m : ℕ) (hm : m ≤ 100000000) :
    ((base t^m:ℕ):ℝ) ≤ scale t (m+1) := by
  have z := Nat.ceil_lt_add_one (scale_pos t 1).le
  have h : (base t:ℝ) ≤ scale t (1+1/100000000) := by
    rw [scale_add]
    have big : 2 ≤ scale t (1/100000000) := by
      unfold scale
      linarith only [ht,Real.add_one_le_exp (1/100000000*t)]
    have hp := one_scale (OrderWindow.positive ht).le (by norm_num : (0:ℝ) ≤ 1)
    exact le_trans (by unfold base;linarith only [hp,z] : _ ≤ scale t 1*2)
      (mul_le_mul_of_nonneg_left big (scale_pos ..).le)
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h m).trans ?_
  rw [scale_mul]
  apply scale_mono (OrderWindow.positive ht).le
  have c : (m:ℝ) ≤ 100000000 := by exact_mod_cast hm
  linarith only [c]

theorem precision_small (ht : 1000000000000 ≤ t) : precision t ≤ 1/2 := by
  rw [precision,Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by
    linarith [Real.add_one_le_exp (scale t 999400),OrderWindow.wide ht (a:=999400) (by norm_num)])
end Growth.OrderSearch
end
@[expose] public noncomputable section
namespace Growth.OrderSearch
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Sketch.Spectrum
open LabelCaps LogCosts Module Finset
open Real (exp exp_pos exp_lt_exp exp_le_exp log)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H x u σ : ℝ} {d k n q h m r v i j l : ℕ}
  {E I G F : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {X : Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Finset I} {f : I → Rot E} {g : I → G}
theorem precision_fit (ht : 1000000000000 ≤ t) :
    ((2^(base t^999100):ℕ):ℝ)*precision t ≤ invPower (base t) 4^2 := by
  have hp := OrderWindow.positive ht
  have vp : 0 < base t := by have := size_base ht;omega
  rw [invPower,power,inv_pow,←Nat.cast_pow,←pow_mul,← one_div,le_div_iff₀ (by positivity)]
  have p : ((base t^(4*2):ℕ):ℝ) ≤ scale t 9 := by
    have u := high_base ht (4*2) (by decide)
    norm_num at u ⊢; exact u
  have q : ((base t^999100:ℕ):ℝ) ≤ scale t 999101 := by
    have u := high_base ht 999100 (by decide)
    norm_num at u ⊢; exact u
  have x : (2:ℝ)^(base t^999100) ≤ exp (scale t 999101) := by
    apply (Real.log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [Real.log_pow,Real.log_exp]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) unit_log_two).trans q
  unfold precision
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right x (exp_pos _).le) p
    (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [←Real.exp_add,show scale t 9=exp (9*t) from rfl,←Real.exp_add,Real.exp_le_one_iff]
  have a : 9*t ≤ scale t 999101 :=
    le_trans (by linarith [charge ht] : 9*t ≤ scale t 2)
      (scale_mono hp.le (by norm_num))
  linarith only [a,double_scale (by linarith : 2 ≤ t) (by norm_num : (999101:ℝ)+1 ≤ 999400)]

theorem enough (w : OrderWindow.Size t d) (room : j+4 ≤ 100000000)
    (cost : 3000007+j ≤ x) {n : ℕ} (large : exp (scale t x) ≤ (n:ℝ)) :
    2^(d*base t^(j+4)) < n := by
  have a : (2:ℝ)^(d*base t^(j+4)) ≤ exp (↑(d*base t^(j+4):ℕ)) := by
    apply (Real.log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [Real.log_pow,Real.log_exp]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) unit_log_two
  have z : ((d*base t^(j+4):ℕ):ℝ) < scale t x := by
    rw [Nat.cast_mul]
    refine lt_of_le_of_lt (OrderWindow.times w.upper (Nat.cast_nonneg _)
      (high_base w.clock _ room)) (exp_lt_exp.mpr ?_)
    apply mul_lt_mul_of_pos_right _ (OrderWindow.positive w.clock)
    push_cast
    linarith only [cost]
  exact_mod_cast (lt_of_le_of_lt a (lt_of_lt_of_le (exp_lt_exp.mpr z) large))

theorem gain (ht : 1000000000000 ≤ t) (lim : i+2 ≤ 100000000) (cost : i+4 ≤ x) :
    2*scale t (-x) ≤ invPower (base t) (i+2) := by
  have b := high_base ht _ lim
  have vp : 0 < base t := by have := size_base ht;omega
  rw [invPower,power,scale_neg,←div_eq_mul_inv,←one_div,
    div_le_div_iff₀ (scale_pos ..) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left b (by norm_num)).trans
    (double_scale (by linarith) (by push_cast;linarith only [cost])).le
end Growth.OrderSearch
end
@[expose] public noncomputable section
namespace Growth.OrderSearch
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Sketch.Spectrum
open LabelCaps LogCosts Module Finset
open Real (exp exp_pos exp_lt_exp exp_le_exp log)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H x u σ : ℝ} {d k n q h m r v i j l : ℕ}
  {E I G F : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {X : Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Finset I} {f : I → Rot E} {g : I → G}
theorem choose (s : OrderWindow.Size t (finrank ℝ E)) (a : Works S g f q t)
    (inj : Set.InjOn g ↑S) (z : I → F) (unit : ∀ u ∈ S, ‖z u‖ = 1)
    (size : finrank ℝ F ≤ finrank ℝ E*base t^l)
    (qpos : 0 < q) (top : (q:ℝ) ≤ scale t k) (large : exp (scale t x) ≤ (S.card:ℝ))
    (low : 3 ≤ h) (high : h ≤ 2000000) (span : k ≤ 757761)
    (room : 2+(h+k+19) ≤ j) (space : j ≤ l) (limit : l ≤ 3000001)
    (angle : l < j+(i+i)) (phase : 3+j ≤ 999000+h) (small : i+1 ≤ 10000000)
    (cost : 3000007+j ≤ x) :
    ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ Free ((g u)⁻¹*g w) q ∧
      invPower (base t) (i+2) < |⟪z u,z w⟫| := by
  have bound : finrank ℝ E ≤ base t^3000001 := by
    have r : scale t 3000001 ≤ ((base t^3000001:ℕ):ℝ) := by simpa using low_base t 3000001
    exact_mod_cast s.upper.trans r
  have e : q ≤ base t^k := by exact_mod_cast top.trans (low_base t _)
  have b : Cost (base t) q (finrank ℝ E) k h j l i t :=
    ⟨size_base s.clock,bound,qpos,e,low,high,span,room,space,limit,angle,phase,small,
      precision_fit s.clock,precision_small s.clock⟩
  exact extract b a inj z unit size (enough s (by omega) cost large)

def mid (t : ℝ) := ⌊scale t 445000⌋₊

theorem floor_pos (ht : 1000000000000 ≤ t) (hz : 1 ≤ x) : 0 < ⌊scale t x⌋₊ :=
  Nat.le_floor (by norm_num;linarith [OrderWindow.wide ht hz])

theorem free (s : OrderWindow.Size t (finrank ℝ E))
    (a : Works S g f (mid t) t) (inj : Set.InjOn g ↑S)
    (large : exp (scale t 3448000) ≤ (S.card:ℝ)) :
    ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ Free ((g u)⁻¹*g w) (mid t) := by
  have vp : 0 < base t := by have := size_base s.clock;omega
  have z : finrank ℝ ℝ ≤ finrank ℝ E*base t^447000 := by
    rw [finrank_self]
    exact Nat.mul_pos finrank_pos (by positivity)
  have r : (mid t:ℝ) ≤ scale t (445000:ℕ) := by
    push_cast
    exact Nat.floor_le (scale_pos ..).le
  obtain ⟨u,hu,w,hw,ne,long,_⟩ :=
    choose (i:=10) (h:=1000) (j:=447000) s a inj (fun _ => (1:ℝ))
      (fun _ _ => norm_one) z (floor_pos s.clock (x:=445000) (by norm_num)) r large
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num)
  exact ⟨u,hu,w,hw,ne,long⟩
end Growth.OrderSearch
end
@[expose] public noncomputable section
namespace Growth.OrderSearch
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front BGT.Gap.Power.Rotations.Sketch.Spectrum
open LabelCaps LogCosts Module Finset
open Real (exp exp_pos exp_lt_exp exp_le_exp log)
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 960000
set_option exponentiation.threshold 2000000000
variable {t H x u σ : ℝ} {d k n q h m r v i j l : ℕ}
  {E I G F : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {X : Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Finset I} {f : I → Rot E} {g : I → G}
open TensorProduct
variable {P : Submodule ℝ E}

def Signal (S : Finset I) (g : I → G) (f : I → Rot E) (P : Submodule ℝ E)
    (t b : ℝ) :=
  ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ Free ((g u)⁻¹*g w) (OrderWindow.orders t) ∧
    scale t (-b) ≤ |tau (P.starProjection*op ((f u)⁻¹*f w))|

theorem signal (s : OrderWindow.Size t (finrank ℝ E))
    (a : Works S g f (OrderWindow.orders t) t) (inj : Set.InjOn g ↑S)
    (p : 1/2 ≤ tau P.starProjection) (large : exp (scale t x) ≤ (S.card:ℝ))
    (room : 2+(20000+750000+19) ≤ j) (space : j ≤ 3000001)
    (angle : 3000001 < j+(i+i)) (phase : 3+j ≤ 999000+20000)
    (small : i+1 ≤ 10000000) (cost : 3000007+j ≤ x) (pay : i+4 ≤ u) :
    Signal S g f P t u := by
  have r : (OrderWindow.orders t:ℝ) ≤ scale t (750000:ℕ) := by
    push_cast
    exact Nat.floor_le (scale_pos ..).le
  have rank : finrank ℝ (E ⊗[ℝ] E) ≤ finrank ℝ E*base t^3000001 := by
    rw [finrank_tensorProduct]
    apply Nat.mul_le_mul_left
    have l : scale t 3000001 ≤ ((base t^3000001:ℕ):ℝ) := by simpa using low_base t 3000001
    exact_mod_cast s.upper.trans l
  let z := fun w => scaledPoint P (op (f w)*P.starProjection)
  have pp : 0 < tau P.starProjection := by linarith only [p]
  obtain ⟨y,hy,w,hw,ne,h,e⟩ :=
    choose (i:=i) (h:=20000) (j:=j) s a inj z (fun _ _ => scaled_unit pp _) rank
      (floor_pos s.clock (x:=750000) (by norm_num)) r large
      (by decide) (by decide) (by decide) room space (by decide) angle phase small cost
  refine ⟨y,hy,w,hw,ne,h,?_⟩
  unfold z at e
  rw [scaled_pair,abs_mul,abs_inv,abs_of_pos pp] at e
  have y0 := (gain s.clock (by omega) pay).trans e.le
  rw [le_inv_mul_iff₀ pp] at y0
  exact le_trans (by nlinarith only [p,scale_pos t (-u)] :
    scale t (-u) ≤ tau P.starProjection*(2*scale t (-u))) y0

theorem ordinary (s : OrderWindow.Size t (finrank ℝ E))
    (a : Works S g f (OrderWindow.orders t) t) (inj : Set.InjOn g ↑S)
    (p : 1/2 ≤ tau P.starProjection) (large : exp (scale t 3999999) ≤ (S.card:ℝ)) :
    Signal S g f P t 1001000 :=
  signal (j:=999000) (i:=1000900) s a inj p large (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

theorem excess (s : OrderWindow.Size t (finrank ℝ E))
    (a : Works S g f (OrderWindow.orders t) t) (inj : Set.InjOn g ↑S)
    (p : 1/2 ≤ tau P.starProjection) (large : exp (scale t 4008500) ≤ (S.card:ℝ)) :
    Signal S g f P t 996500 :=
  signal (j:=1008000) (i:=996300) s a inj p large (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
end Growth.OrderSearch
end

/- Growth project. Clique selection, then two estimates for sums over powers of a fixed word.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MeanSelection
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real LabelCaps LogCosts Module Finset
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 900000
set_option exponentiation.threshold 2000000000
variable {t H b x y a : ℝ} {d k n q h m r : ℕ}
  {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P : Submodule ℝ E}
  {S : Finset (Rot E)} {g : Rot E → G}
theorem cost (ht : 1000000000000 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (room : x+y+8 ≤ 3999999) (lo : scale t 3999999 ≤ H)
    (haveS : exp (H/2) ≤ (d:ℝ)) :
    ∃ n r : ℕ, 0 < n ∧ 8*(n:ℝ)⁻¹ < scale t (-y) ∧
      exp (scale t x) < (r:ℝ)+1 ∧ n*(n*(r+1)^n) ≤ d := by
  let n := ⌈scale t (y+1)⌉₊
  let r := ⌊exp (scale t x)⌋₊
  have np : 0 < n := Nat.ceil_pos.mpr (scale_pos ..)
  have nr : 0 < (n:ℝ) := by positivity
  have p := (OrderWindow.positive ht).le
  have l := one_scale p hx
  have a : (n:ℝ) ≤ scale t (y+2) :=
    OrderWindow.ceil_le ht (by linarith) (by linarith)
  have b : 8*(n:ℝ)⁻¹ < scale t (-y) := by
    rw [scale_neg,←div_eq_mul_inv,←one_div,div_lt_div_iff₀ nr (scale_pos ..),one_mul]
    exact (LogCosts.enlarge ht (by norm_num) (le_refl _)).trans_le (Nat.le_ceil _)
  refine ⟨n,r,np,b,Nat.lt_floor_add_one _,?_⟩
  have e : log ((r:ℝ)+1) ≤ 2*scale t x := by
    have rx : (r:ℝ) ≤ exp (scale t x) := Nat.floor_le (exp_pos _).le
    have c : (r:ℝ)+1 ≤ 2*exp (scale t x) := by linarith only [rx,l,add_one_le_exp (scale t x)]
    have le := log_le_log (by positivity) c
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at le
    linarith only [le,l,unit_log_two]
  have z := mul_le_mul_of_nonneg_left e nr.le
  have u : (n:ℝ)*scale t x ≤ scale t (y+2+x) := OrderWindow.times a (scale_pos ..).le le_rfl
  have v : 8*scale t (y+2+x) ≤ H := (LogCosts.enlarge ht (by norm_num) (by linarith only [room])).le.trans lo
  have w : (n:ℝ) ≤ n*scale t x := le_mul_of_one_le_right nr.le l
  have f : (n:ℝ)*(n*((r:ℝ)+1)^n) ≤ exp (H/2) := by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_mul nr.ne' (by positivity),log_mul nr.ne' (by positivity),log_pow,log_exp]
    linarith only [z,u,v,w,log_le_sub_one_of_pos nr]
  exact_mod_cast f.trans haveS
end Growth.MeanSelection
end
@[expose] public noncomputable section
namespace Growth.MeanSelection
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front
open Real LabelCaps LogCosts Module Finset
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 900000
set_option exponentiation.threshold 2000000000
variable {t H b x y a : ℝ} {d k n q h m r : ℕ}
  {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {P : Submodule ℝ E}
  {S : Finset (Rot E)} {g : Rot E → G}
theorem clique (sz : OrderWindow.Size t (finrank ℝ E)) (p : 1/2 ≤ tau P.starProjection)
    (lo : scale t 3999999 ≤ H) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (room : x+y+8 ≤ 3999999)
    (haveS : exp (H/2) ≤ (S.card:ℝ)) (a : scale t (-y) ≤ level P S) :
    ∃ F ⊆ S, exp (scale t x) ≤ (F.card:ℝ) ∧ ∀ U ∈ F, ∀ V ∈ F, U ≠ V →
        level P S/8 ≤ |tau (P.starProjection*op (U⁻¹*V))| := by
  obtain ⟨n,r,np,small,costly,enough⟩ := cost sz.clock hx hy room lo haveS
  have pp : 0 < tau P.starProjection := by linarith only [p]
  have ne : S.Nonempty := card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans_le haveS))
  have up := (le_abs_self _).trans ((tau_bound _).trans P.starProjection_norm_le)
  have e : 8*(n:ℝ)⁻¹ < ‖scaledPoint P (lead P S)‖^2 := by
    rw [scaled_square]
    exact (small.trans_le a).trans_le
      (le_mul_of_one_le_left (level_nn _ _) (one_le_inv₀ pp |>.mpr up))
  obtain ⟨F,o,m,b⟩ := rich_clique ne np
    (fun X _ => scaled_unit pp X) (scaled_mean P S) e enough
  have rle : (r:ℝ)+1 ≤ F.card := by exact_mod_cast (Nat.succ_le_of_lt m)
  refine ⟨F,o,costly.le.trans rle,?_⟩
  intro U hu V hv diff
  have s := b U hu V hv diff
  rw [scaled_square,scaled_pair,mul_div_assoc] at s
  exact (lt_of_mul_lt_mul_left s (inv_pos.mpr pp).le).le.trans (le_abs_self _)

theorem medium (sz : OrderWindow.Size t (finrank ℝ E)) (p : 1/2 ≤ tau P.starProjection)
    (lo : scale t 3999999 ≤ H) (haveS : exp (H/2) ≤ (S.card:ℝ))
    (a : scale t (-540000) ≤ level P S)
    (h : OrderSearch.Works S g id (OrderSearch.mid t) t) (inj : Set.InjOn g ↑S) :
    ∃ U ∈ S, ∃ V ∈ S, U ≠ V ∧ OrderSearch.Free ((g U)⁻¹*g V) (OrderSearch.mid t) ∧
      level P S/8 ≤ |tau (P.starProjection*op (U⁻¹*V))| := by
  obtain ⟨F,f,l,b⟩ := clique sz p lo (by norm_num : (0:ℝ) ≤ 3448000)
    (by norm_num : (0:ℝ) ≤ 540000) (by norm_num) haveS a
  obtain ⟨U,z,V,u,n,q⟩ := OrderSearch.free sz (g:=g) (f:=id)
    (fun i v j w => h i (f v) j (f w)) (inj.mono f) l
  exact ⟨U,f z,V,f u,n,q,b U z V u n⟩

theorem strong (sz : OrderWindow.Size t (finrank ℝ E)) (p : 1/2 ≤ tau P.starProjection)
    (lo : scale t 3999999 ≤ H) (haveS : exp (H/2) ≤ (S.card:ℝ))
    (a : scale t (-997000) ≤ level P S)
    {Q : Submodule ℝ E} (q : finrank ℝ E ≤ 2*finrank ℝ Q)
    (h : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ¬ OrderSearch.Free ((g U)⁻¹*g V) (OrderWindow.orders t) →
      OrderWindow.Returns Q (U⁻¹*V) t) :
    ∃ U ∈ S, ∃ V ∈ S, U ≠ V ∧ OrderSearch.Free ((g U)⁻¹*g V) (OrderWindow.orders t) ∧
      level P S/8 ≤ |tau (P.starProjection*op (U⁻¹*V))| := by
  obtain ⟨F,f,l,b⟩ := clique sz p lo (by norm_num : (0:ℝ) ≤ 3000100)
    (by norm_num : (0:ℝ) ≤ 997000) (by norm_num) haveS a
  obtain ⟨U,z,V,u,n,y⟩ := OrderWindow.pair sz q F id l
  exact ⟨U,f z,V,f u,n,Classical.byContradiction fun bad => y (h U (f z) V (f u) n bad),b U z V u n⟩
end Growth.MeanSelection
end
@[expose] public noncomputable section
namespace Growth.OrderSum
open BGT.Gap.Power.Rotations.Sketch
open Real LabelCaps LogCosts Finset OrderSearch
open DigitTest (period period_test period_large)
open scoped Classical
set_option maxHeartbeats 860000
set_option exponentiation.threshold 2000000000
variable {t a b c x y u H : ℝ} {q n r m i k : ℕ} {G : Type} [Group G] {g : G}
  {w : ℕ → ℝ}
def testBase (t : ℝ) := ⌈scale t (1/10)⌉₊

structure Clock (t : ℝ) : Prop where
  high : 1000000000000 ≤ t
  large : divisorBase ≤ testBase t

theorem bound (h : Clock t) :
    scale t 1500000 ≤ ((testBase t^19710000:ℕ):ℝ) ∧
      (testBase t:ℝ)^5000 ≤ scale t 600 := by
  have a := h.high
  have p := (OrderWindow.positive a).le
  constructor
  · rw [Nat.cast_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (scale_pos t (1/10)).le (Nat.le_ceil _) _)
    rw [scale_mul]
    exact scale_mono p (by norm_num)
  have v : (testBase t:ℝ) ≤ scale t (1/10+1/100) := by
    have z := Nat.ceil_lt_add_one (scale_pos t (1/10)).le
    rw [scale_add]
    have big : 2 ≤ scale t (1/100) := by unfold scale;linarith only [a,add_one_le_exp (1/100*t)]
    have hp := one_scale p (by norm_num : (0:ℝ) ≤ 1/10)
    exact le_trans (by unfold testBase;linarith only [hp,z] : _ ≤ scale t (1/10)*2)
      (mul_le_mul_of_nonneg_left big (scale_pos ..).le)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) v _).trans ?_
  rw [scale_mul]
  exact scale_mono p (by norm_num)

theorem count (h : Clock t) (small : (r:ℝ) ≤ scale t 1500000)
    (less : n < r) (zero : 0 ≤ a)
    (pos : ∀ i, 0 < i → i ≤ n → 0 ≤ w i)
    (exc : ∀ i, 0 < i → i ≤ n → 2*i=r → w i ≤ a)
    (top : ∀ i, 0 < i → i ≤ n → 2*i≠r →
      (min (period r i) n:ℕ)*w i ≤ scale t (-1000)) :
    ∑ i ∈ range n, w (i+1) ≤ a+1/1000 := by
  let f := fun i : ℕ => if 2*(i+1) = r then 0 else w (i+1)
  let z := fun i : ℕ => if i = r/2-1 then a else 0
  have lim : r ≤ testBase t^19710000 := by exact_mod_cast small.trans (bound h).1
  have u : ∑ i ∈ range n, f i ≤ 1/1000 := by
    have y : (testBase t:ℝ)^5000*scale t (-1000) ≤ 1/1000 := by
      rw [scale_neg,←div_eq_mul_inv,div_le_div_iff₀ (scale_pos ..) (by norm_num),one_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left (bound h).2 (by norm_num)).trans
        (enlarge h.high (by norm_num) (by norm_num)).le
    refine le_trans (DigitTest.divisor_sum h.large lim less (scale_pos t (-1000)).le ?_ ?_) y
    · intro i hi
      unfold f
      split
      · exact le_rfl
      exact pos _ (by omega) hi
    · intro i hi
      unfold f
      split
      · rw [mul_zero];exact (scale_pos ..).le
      next ne => exact top _ (by omega) hi ne
  have d : ∑ i ∈ range n, z i ≤ a := by
    simp only [z,sum_ite_eq']
    split
    · exact le_rfl
    exact zero
  have j : ∑ i ∈ range n, w (i+1) ≤ ∑ i ∈ range n, (f i+z i) := by
    refine sum_le_sum fun i hi => ?_
    have e := mem_range.mp hi
    by_cases v : 2*(i+1) = r
    · have s : i = r/2-1 := by omega
      simpa only [f,z,ite_eq_left v,ite_eq_left s,zero_add] using exc (i+1) (by omega) e v
    have l : 0 ≤ z i := by unfold z;split <;> first | exact zero | exact le_rfl
    simp only [f,ite_eq_right v]
    exact le_add_of_nonneg_right l
  rw [sum_add_distrib] at j
  linarith only [u,d,j]
end Growth.OrderSum
end
@[expose] public noncomputable section
namespace Growth.OrderSum
open BGT.Gap.Power.Rotations.Sketch
open Real LabelCaps LogCosts Finset OrderSearch
open DigitTest (period period_test period_large)
open scoped Classical
set_option maxHeartbeats 860000
set_option exponentiation.threshold 2000000000
variable {t a b c x y u H : ℝ} {q n r m i k : ℕ} {G : Type} [Group G] {g : G}
  {w : ℕ → ℝ}
theorem period_free (rpos : 0 < orderOf g) (i : ℕ) :
    Free (g^i) q ↔ q < period (orderOf g) i := by
  have p := DigitTest.period_pos rpos i
  constructor
  · intro h
    by_contra! bad
    apply h _ p bad
    rw [←pow_mul,← orderOf_dvd_iff_pow_eq_one,←period_test rpos]
  · intro h j jp jq he
    rw [←pow_mul,←orderOf_dvd_iff_pow_eq_one,←period_test rpos] at he
    exact h.not_ge ((Nat.le_of_dvd jp he).trans jq)

theorem ordered (h : Free g q) (rp : 0 < orderOf g) : q < orderOf g :=
  lt_of_not_ge (fun x => h _ rp x (pow_orderOf_eq_one _))

theorem low_order (ip : 0 < i) (bound : ¬Free (g^i) q) :
    0 < orderOf g ∧ orderOf g ≤ i*q := by
  unfold Free at bound
  push Not at bound
  obtain ⟨k,hk,b,a⟩ := bound
  rw [←pow_mul] at a
  exact ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.mul_pos ip hk,a⟩),
    (orderOf_le_of_pow_eq_one (Nat.mul_pos ip hk) a).trans (Nat.mul_le_mul_left i b)⟩

theorem weighted (ht : 1000000000000 ≤ t) (price : (n:ℝ) ≤ scale t a)
    (top : |w i| ≤ scale t (-b)) (slack : a+1000 ≤ 2*b) :
    (n:ℝ) * (w i)^2 ≤ scale t (-1000) := by
  have p := OrderWindow.positive ht
  have e := pow_le_pow_left₀ (abs_nonneg _) top 2
  rw [sq_abs,scale_mul] at e
  exact (OrderWindow.times price (sq_nonneg _) e).trans
    (scale_mono p.le (by push_cast;linarith only [slack]))

theorem energy (h : Clock t) (span : Free g n)
    (sz : (n:ℝ) ≤ scale t x) (rangeQ : (q:ℝ) ≤ scale t y) (budget : x+y ≤ 1500000)
    (bound : ∀ i, 0 < i → i ≤ n → |w i| ≤ 1)
    (rough : ∀ i, 0 < i → i ≤ n → Free (g^i) 2 → |w i| ≤ scale t (-a))
    (fine : ∀ i, 0 < i → i ≤ n → Free (g^i) q → |w i| ≤ scale t (-b))
    (small : y+1000 ≤ 2*a) (large : x+1000 ≤ 2*b) :
    (∑ i ∈ range n, (w (i+1))^2) ≤ 2 := by
  have sc (i : ℕ) (ip : 0 < i) (il : i ≤ n) (f : Free (g^i) q) :
      (n:ℝ)*(w i)^2 ≤ scale t (-1000) :=
    weighted h.high sz (fine i ip il f) large
  by_cases all : ∀ i, 0 < i → i ≤ n → Free (g^i) q
  · by_cases p : 0 < n
    · have rp : 0 < (n:ℝ) := Nat.cast_pos.mpr p
      have bnd : (∑ i ∈ range n, (w (i+1))^2) ≤ ∑ _ ∈ range n, scale t (-1000)/n := by
        refine sum_le_sum fun i hi => (le_div_iff₀' rp).mpr ?_
        have l := mem_range.mp hi
        exact sc _ (by omega) l (all _ (by omega) l)
      rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ rp.ne'] at bnd
      exact bnd.trans ((scale_mono (OrderWindow.positive h.high).le
        (by norm_num : (-1000:ℝ) ≤ 0)).trans (by norm_num [scale]))
    simp [show n=0 by omega]
  push Not at all
  obtain ⟨i,ip,il,c⟩ := all
  obtain ⟨p,o⟩ := low_order ip c
  have sz' : (orderOf g:ℝ) ≤ scale t 1500000 := by
    have e : orderOf g ≤ n*q := o.trans (Nat.mul_le_mul_right _ il)
    apply (Nat.cast_le.mpr e).trans
    rw [Nat.cast_mul]
    exact (OrderWindow.times sz (Nat.cast_nonneg _) rangeQ).trans
      (scale_mono (OrderWindow.positive h.high).le budget)
  have l := ordered span p
  refine le_trans (count (w:=fun i => (w i)^2) h sz' l (by norm_num : (0:ℝ) ≤ 1)
    (fun _ _ _ => sq_nonneg _) ?_ ?_) (by norm_num)
  · intro i ip il _
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bound i ip il) 2
  · intro i ip il nh
    by_cases c : Free (g^i) q
    · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right ..))
        (sq_nonneg _)) (sc i ip il c)
    have p₀ := period_large ip (il.trans_lt l) nh
    have q₀ := le_of_not_gt (mt (period_free p i).mpr c)
    exact weighted h.high ((Nat.cast_le.mpr ((min_le_left _ _).trans q₀)).trans rangeQ)
      (rough i ip il ((period_free p i).mpr p₀)) small
end Growth.OrderSum
end
@[expose] public noncomputable section
namespace Growth.OrderSum
open BGT.Gap.Power.Rotations.Sketch
open Real LabelCaps LogCosts Finset OrderSearch
open DigitTest (period period_test period_large)
open scoped Classical
set_option maxHeartbeats 860000
set_option exponentiation.threshold 2000000000
variable {t a b c x y u H : ℝ} {q n r m i k : ℕ} {G : Type} [Group G] {g : G}
  {w : ℕ → ℝ}
theorem absord (h : Clock t) (p : 0 < q) (large : (q:ℝ) ≤ scale t 750000)
    (rough : |b| ≤ scale t (-270000))
    (fine : ∀ j : ℝ, 250000 ≤ j → j ≤ 750000 → ⌊scale t j⌋₊ < q →
      |b| ≤ scale t (-(260000+2*j/3))) :
    (q:ℝ)*|b| ≤ scale t (-1000) := by
  have ht := OrderWindow.positive h.high
  by_cases hi : (q:ℝ) ≤ 2*scale t 250000
  · have e := OrderWindow.times (hi.trans (double_scale
      (by linarith [h.high] : 2 ≤ t) (by norm_num : (250000:ℝ)+1 ≤ 250001)).le)
        (abs_nonneg _) rough
    exact e.trans (scale_mono ht.le (by norm_num))
  let j := log ((q:ℝ)/2)/t
  have eq : scale t j = (q:ℝ)/2 := by
    rw [scale,show j*t=log ((q:ℝ)/2) from div_mul_cancel₀ _ ht.ne',exp_log (by positivity)]
  have lo : 250000 ≤ j := by
    apply le_of_mul_le_mul_right _ ht
    apply exp_le_exp.mp
    change scale t _ ≤ scale t j
    linarith only [eq,hi]
  have up : j ≤ 750000 := by
    apply le_of_mul_le_mul_right _ ht
    apply exp_le_exp.mp
    change scale t j ≤ scale t _
    linarith only [eq,large,scale_pos t j]
  have room : ⌊scale t j⌋₊ < q :=
    Nat.floor_lt (scale_pos ..).le |>.mpr (by linarith only [eq,scale_pos t j])
  have e := OrderWindow.times (le_refl (scale t j)) (abs_nonneg _) (fine j lo up room)
  rw [eq,div_mul_eq_mul_div] at e
  exact le_trans (by linarith only [e] : _ ≤ 2*scale t (j+ -(260000+2*j/3)))
    (double_scale (by linarith [h.high]) (by linarith only [up])).le

theorem absolute (h : Clock t) (p : 0 < orderOf g) (large : (orderOf g:ℝ) ≤ scale t 750000)
    (half : ∀ i, 0 < i → i < orderOf g → |w i| ≤ 1/50)
    (rough : ∀ i, 0 < i → i < orderOf g → Free (g^i) 2 → |w i| ≤ scale t (-270000))
    (fine : ∀ i, 0 < i → i < orderOf g → ∀ j : ℝ, 250000 ≤ j → j ≤ 750000 →
      Free (g^i) ⌊scale t j⌋₊ → |w i| ≤ scale t (-(260000+2*j/3))) :
    ∑ i ∈ range (orderOf g-1), |w (i+1)| ≤ 1/40 := by
  have s := large.trans (scale_mono (OrderWindow.positive h.high).le
    (by norm_num : (750000:ℝ) ≤ 1500000))
  refine (count (w:=fun i => |w i|) h s (by omega : orderOf g-1 < orderOf g)
    (by norm_num : (0:ℝ) ≤ 1/50) (fun _ _ _ => abs_nonneg _)
    (fun i ip _ _ => half i ip (by omega)) ?_).trans (by norm_num)
  intro i ip lim nh
  have b := period_large ip (by omega : i < orderOf g) nh
  have u : (period (orderOf g) i:ℝ) ≤ scale t 750000 :=
    (Nat.cast_le.mpr (Nat.le_of_dvd p (DigitTest.period_dvd _ _))).trans large
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) (abs_nonneg _))
    (absord h (by omega) u (rough i ip (by omega) ((period_free p i).mpr b))
      (fun j lo hi o => fine i ip (by omega) j lo hi ((period_free p i).mpr o)))
end Growth.OrderSum
end
@[expose] public noncomputable section
namespace Growth.OrderSum
open BGT.Gap.Power.Rotations.Sketch
open Real LabelCaps LogCosts Finset OrderSearch
open DigitTest (period period_test period_large)
open scoped Classical
set_option maxHeartbeats 860000
set_option exponentiation.threshold 2000000000
variable {t a b c x y u H : ℝ} {q n r m i k : ℕ} {G : Type} [Group G] {g : G}
  {w : ℕ → ℝ}
def Steps (t b : ℝ) := ⌊scale t b⌋₊

def Clean (w : ℕ → ℝ) (k : ℕ) : Prop :=
  (∑ i ∈ range k, w (i+1)^2) ≤ 2

theorem only_rough (h : Clock t) (sz : (n:ℝ) ≤ scale t x) (up : x ≤ 750000)
    (pos : 1 ≤ x) (gap : x+1000 ≤ 2*a)
    (span : Free g n)
    (bound : ∀ i, 0 < i → i ≤ n → |w i| ≤ 1)
    (rough : ∀ i, 0 < i → i ≤ n → Free (g^i) 2 → |w i| ≤ scale t (-a)) :
    Clean w n := by
  exact energy h span sz (show ((2:ℕ):ℝ) ≤ scale t 1 by norm_num;linarith [scale_one h.high])
    (by linarith) bound rough rough (by linarith) gap

theorem step_two (h : Clock t) (span : Free g (mid t))
    (bound : ∀ i, 0 < i → i ≤ mid t^2 → |w i| ≤ 1)
    (rough : ∀ i, 0 < i → i ≤ mid t^2 → Free (g^i) 2 → |w i| ≤ scale t (-170000))
    (bad : ¬Clean w (mid t)) :
    ∃ i, 0 < i ∧ i ≤ mid t ∧ Free (g^i) (Steps t 339000) ∧
      scale t (-223000) < |w i| ∧ Clean (fun j => w (i*j)) (Steps t 339000) := by
  have top : (mid t:ℝ) ≤ scale t 445000 := Nat.floor_le (scale_pos ..).le
  have sub : (Steps t 339000:ℝ) ≤ scale t 339000 := Nat.floor_le (scale_pos ..).le
  have sh : Steps t 339000 ≤ mid t :=
    Nat.floor_mono (scale_mono (OrderWindow.positive h.high).le (by norm_num))
  have cap : mid t ≤ mid t^2 := Nat.le_self_pow (by decide) _
  by_contra! all
  apply bad
  refine energy (a:=170000) (b:=223000) h span top sub (by norm_num)
    (fun i p l => bound i p (l.trans cap)) (fun i p l => rough i p (l.trans cap)) ?_
      (by norm_num) (by norm_num)
  intro i ip im hs
  have fit (j : ℕ) (le : j ≤ Steps t 339000) : i*j ≤ mid t^2 :=
    by rw [sq];exact Nat.mul_le_mul im (le.trans sh)
  have c : Clean (fun j => w (i*j)) (Steps t 339000) :=
    only_rough (a:=170000) h sub (by norm_num) (by norm_num) (by norm_num) hs
      (fun j jp jl => bound _ (Nat.mul_pos ip jp) (fit j jl))
      (fun j jp jl f => rough _ (Nat.mul_pos ip jp) (fit j jl) (by rwa [pow_mul]))
  exact le_of_not_gt (fun e => all i ip im hs e c)
end Growth.OrderSum
end
@[expose] public noncomputable section
namespace Growth.OrderSum
open BGT.Gap.Power.Rotations.Sketch
open Real LabelCaps LogCosts Finset OrderSearch
open DigitTest (period period_test period_large)
open scoped Classical
set_option maxHeartbeats 860000
set_option exponentiation.threshold 2000000000
variable {t a b c x y u H : ℝ} {q n r m i k : ℕ} {G : Type} [Group G] {g : G}
  {w : ℕ → ℝ}
theorem short_part (h : Clock t) (span : Free g (Steps t x))
    (lo : 250000 ≤ x) (up : x ≤ 500000)
    (bound : ∀ i, 0 < i → i ≤ Steps t x → |w i| ≤ 1)
    (rough : ∀ i, 0 < i → i ≤ Steps t x → Free (g^i) 2 → |w i| ≤ scale t (-270000)) :
    Clean w (Steps t x) :=
  only_rough (x:=x) (a:=270000) h (Nat.floor_le (scale_pos ..).le)
    (by linarith) (by linarith) (by linarith) span bound rough

theorem full_part (h : Clock t) (span : Free g (Steps t x))
    (up : x ≤ 750000)
    (bound : ∀ i, 0 < i → i ≤ Steps t x → |w i| ≤ 1)
    (rough : ∀ i, 0 < i → i ≤ Steps t x → Free (g^i) 2 → |w i| ≤ scale t (-270000))
    (fine : ∀ i, 0 < i → i ≤ Steps t x → Free (g^i) (Steps t 500000) →
      |w i| ≤ scale t (-590000)) :
    Clean w (Steps t x) :=
  energy (a:=270000) (b:=590000) (x:=x) (y:=500000) h span
    (Nat.floor_le (scale_pos ..).le) (Nat.floor_le (scale_pos ..).le)
    (by linarith) bound rough fine (by norm_num) (by linarith)

theorem clean_start (c : Clean w n) (zero : |w 0| ≤ 1) :
    (∑ i ∈ range n, w i ^ 2) ≤ 3 := by
  have b : w 0^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) zero 2
  have p := sum_range_succ (fun i => w i ^ 2) n
  rw [sum_range_succ'] at p
  unfold Clean at c
  linarith only [p,b,c,sq_nonneg (w n)]
end Growth.OrderSum
end
