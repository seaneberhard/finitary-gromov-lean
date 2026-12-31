/- Growth project. A schedule for the output test at arbitrary orders up to N^.45.
   Apache-2.0. -/
module
public import PowerGap.BeyondTensor
public import PowerGap.BeyondCutoffs
public import PowerGap.PathMotion
public import PowerGap.FrontMomentTest

@[expose] public noncomputable section
namespace Growth.IterationScales
open BGT.Gap BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
def tests (c : Window) := ⌈scale c.t 450005⌉₊
def depth (c : Window) := 4*rounds c
def factor (c : Window) := 10*depth c+310
def coeff (c : Window) := scale c.t 225001
def size (c : Window) := scale c.t (-225002)
def angle (d i : ℕ) (c : Window) (t : ℝ) := (d:ℝ)^(factor c*i)*t

theorem trials (c : Window) :
    scale c.t 450005 ≤ (tests c:ℝ) ∧ (tests c:ℝ) ≤ 2*scale c.t 450005 :=
  RecordScale.ceil _ (by norm_num)

theorem repeats (p : Layer c d) :
    3*(((d^10:ℕ):ℝ)⁻¹+((d^10:ℕ):ℝ)⁻¹)+(2/3)^depth c ≤ 1/(d:ℝ) := by
  have v := MeshCount.repeats p
  have t := p.dp
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity),←pow_mul,←pow_succ'] at v
  have a : (2/3:ℝ)^depth c ≤ ((d:ℝ)^5)⁻¹ := by
    rw [show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num,depth,pow_mul,inv_pow,inv_pow]
    exact inv_anti₀ (by positivity) (v.trans (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (4:ℝ) ≤ (3/2)^4) _))
  have g : (d:ℝ)^5 ≤ (d:ℝ)^10 := pow_le_pow_right₀ p.one (by decide)
  have h : 7*((d:ℝ)^5)⁻¹ ≤ 1/(d:ℝ) := by
    have y : (7:ℝ) ≤ (d:ℝ)^4 :=
      (show (7:ℝ) ≤ d by linarith only [p.big]).trans (le_self_pow₀ p.one (by decide))
    field_simp
    exact y
  rw [Nat.cast_pow]
  linarith only [h,a,inv_anti₀ (pow_pos t 5) g]

theorem total (p : Layer c d) (dim : (k:ℝ) ≤ 4*scale c.t 450000) :
    2*(k:ℝ) ≤ Real.sqrt d ∧ 8*(4*(thresholdRank c:ℝ)+k) ≤ d ∧
    2*(k:ℝ) ≤ (coeff c)^2 ∧ 2*(252:ℝ) ≤ Real.sqrt d ∧
    8192*(4*(thresholdRank c:ℝ)+252) ≤ d := by
  have t := p.dp
  have s := p.sized.high
  have h : 2*(k:ℝ) ≤ scale c.t 450001 := by
    refine (mul_le_mul_of_nonneg_left dim (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [←mul_assoc]
    exact NumericalWindow.more s (by norm_num) (by norm_num)
  have y : 10^90 * (k:ℝ) ≤ d := by
    refine (mul_le_mul_of_nonneg_left (by linarith only [h,Nat.cast_nonneg (α:=ℝ) k] :
      (k:ℝ) ≤ scale c.t 450001) (by norm_num : (0:ℝ) ≤ 10^90)).trans ?_
    exact (NumericalWindow.more s le_rfl (by norm_num)).trans p.low
  have v : (0:ℝ) ≤ thresholdRank c := Nat.cast_nonneg _
  have z := (NumericalWindow.positive c.time).le
  refine ⟨?_,by linarith only [p.room,y,v,t],?_,?_,by linarith only [p.big,p.room,v]⟩
  · refine (Real.le_sqrt (by positivity) t.le).mpr ((pow_le_pow_left₀ (by positivity) h _).trans ?_)
    rw [scale_mul]
    exact (scale_mono z (by norm_num)).trans p.low
  · rw [coeff,scale_mul]
    exact h.trans (scale_mono z (by norm_num))
  · exact (Real.le_sqrt (by norm_num) t.le).mpr (by linarith only [p.big])
end Growth.IterationScales
end
@[expose] public noncomputable section
namespace Growth.IterationScales
open BGT.Gap BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
theorem decrease (p : Layer c d) :
    1 < (tests c:ℝ)*((size c)^2-4*(((d^10:ℕ):ℝ)⁻¹+((d^10:ℕ):ℝ)⁻¹)) ∧
    size c ≤ 1/16 ∧ 2*coeff c*size c ≤ 1 := by
  have t := p.dp
  have v := trials c
  have a : 10^90 ≤ (tests c:ℝ)*(size c)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right v.1 (sq_nonneg _))
    rw [size,scale_mul,←scale_add]
    exact NumericalWindow.large p.sized.high (by norm_num)
  have h : 8*(tests c:ℝ) ≤ (d:ℝ)^10 := by
    refine (mul_le_mul_of_nonneg_left v.2 (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    rw [←mul_assoc]
    exact ((NumericalWindow.more p.sized.high (by norm_num)
      (by norm_num)).trans p.low).trans (le_self_pow₀ p.one (by decide))
  have y : (tests c:ℝ)*(4*(((d^10:ℕ):ℝ)⁻¹+((d^10:ℕ):ℝ)⁻¹)) ≤ 1 := by
    rw [Nat.cast_pow]
    field_simp
    linarith only [h]
  refine ⟨by rw [mul_sub];linarith only [a,y],?_,?_⟩
  · rw [le_div_iff₀ (by norm_num),mul_comm]
    exact SampleScales.shrink p.sized _ (by norm_num) _ (by norm_num)
  · rw [coeff,size,mul_assoc,←scale_add]
    exact SampleScales.shrink p.sized _ (by norm_num) _ (by norm_num)

theorem rankcost (p : Layer c d) :
    Real.sqrt (thresholdRank c) * flat d ≤ 1/64 ∧ 3/2 ≤ Real.sqrt d * flat d := by
  have v := Real.sqrt_pos_of_pos p.dp
  rw [flat,←mul_div_assoc,div_le_iff₀ v,mul_div_cancel₀ _ v.ne']
  refine ⟨le_of_sq_le_sq ?_ (by positivity),by norm_num⟩
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,Real.sq_sqrt p.dp.le]
  linarith only [p.room,Nat.cast_nonneg (α:=ℝ) (thresholdRank c)]

theorem height (p : Layer c d) (e : j ≤ tests c) :
    (d:ℝ)^(factor c*j) ≤ c.B := by
  have s := p.sized
  have b := (MeshCount.slope s).2.1
  have u : (factor c:ℝ) ≤ scale c.t 3 := by
    rw [factor,depth,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    norm_num
    linarith only [b,NumericalWindow.more s.high (by norm_num : (400:ℝ) ≤ 10^90)
      (by norm_num : (2:ℝ)+1 ≤ 3),NumericalWindow.large s.high (by norm_num : (1:ℝ) ≤ 2)]
  apply MeshCount.expand p
  rw [Nat.cast_mul]
  refine (mul_le_mul u ((Nat.cast_le.mpr e).trans (trials c).2) (Nat.cast_nonneg _)
    (scale_pos ..).le).trans ?_
  rw [mul_left_comm,←scale_add]
  exact NumericalWindow.more s.high (by norm_num) (by norm_num)
end Growth.IterationScales
end
@[expose] public noncomputable section
namespace Growth.IterationScales
open BGT.Gap BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
def schedule (c : Window) (i h d j : ℕ) :=
  angle d j c (tolAt c i (level h+116))

theorem size_schedule (p : Layer c d) (i h) (e : j ≤ tests c) :
    tolAt c i (level h+116) ≤ schedule c i h d j ∧
    schedule c i h d j ≤ tolAt c i (level h+117) ∧
    ((d^10:ℕ):ℝ)^30 * schedule c i h d j ≤ tolAt c i (level h+118) := by
  have y : schedule c i h d j ≤ tolAt c i (level h+117) := by
    rw [←ScalarPrices.next c i (level h+116)]
    exact mul_le_mul_of_nonneg_right (height p e) (ep ..).le
  refine ⟨le_mul_of_one_le_left (ep ..).le (one_le_pow₀ p.one),y,?_⟩
  rw [Nat.cast_pow,←pow_mul,←ScalarPrices.next c i (level h+117)]
  exact mul_le_mul (p.poly (by decide)) y (mul_nonneg (by positivity) (ep ..).le) (bp _).le

theorem positive (p : Layer c d) (i h j) : 0 ≤ schedule c i h d j :=
  mul_nonneg (pow_pos p.dp _).le (ep ..).le

theorem grow (p : Layer c d) (i h j) :
    ((d^10:ℕ):ℝ)^30 * schedule c i h d j ≤ schedule c i h d (j+1) ∧
    ((d:ℝ)^10)^depth c * (2*(tolAt c i (level h+116) +
      4*(((d^10:ℕ):ℝ)^30 * schedule c i h d j))) ≤ schedule c i h d (j+1) := by
  have t := p.dp
  have n := positive p i h j
  have e : schedule c i h d (j+1) = (d:ℝ)^(factor c)*schedule c i h d j := by
    simp only [schedule,angle,mul_add,mul_one,add_comm (factor c*j),pow_add,mul_assoc]
  rw [e,Nat.cast_pow,←pow_mul]
  have a : tolAt c i (level h+116) ≤ (d:ℝ)^(10*30)*schedule c i h d j :=
    (le_mul_of_one_le_left (ep ..).le (one_le_pow₀ p.one) :
      tolAt c i (level h+116) ≤ schedule c i h d j).trans
        (le_mul_of_one_le_left n (one_le_pow₀ p.one))
  refine ⟨mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.one (by unfold factor;omega)) n,?_⟩
  have z : (10:ℝ) ≤ (d:ℝ)^10 :=
    (by linarith only [p.big] : (10:ℝ) ≤ d).trans (le_self_pow₀ p.one (by decide))
  rw [←pow_mul]
  calc
    _ ≤ (d:ℝ)^(10*depth c)*(10*((d:ℝ)^(10*30)*schedule c i h d j)) :=
      mul_le_mul_of_nonneg_left (by linarith only [a]) (by positivity)
    _ ≤ (d:ℝ)^(10*depth c)*((d:ℝ)^10*((d:ℝ)^(10*30)*schedule c i h d j)) := by gcongr
    _ = _ := by rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add,factor]

theorem factor_bound (p : Layer c d) : 4*(1+8*(d:ℝ)^4) ≤ (d:ℝ)^10 := by
  have t := p.dp
  have z : (36:ℝ) ≤ (d:ℝ)^6 :=
    (by linarith only [p.big] : (36:ℝ) ≤ d).trans (le_self_pow₀ p.one (by decide))
  have a := one_le_pow₀ p.one (n:=4)
  refine le_trans ?_ (show 36*(d:ℝ)^4 ≤ (d:ℝ)^10 from
    (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (d:ℝ)^4)).trans_eq
      (by rw [←pow_add]))
  linarith only [a]
end Growth.IterationScales
end
@[expose] public noncomputable section
namespace Growth.IterationScales
open BGT.Gap BGT.Gap.Power.Rotations
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
def extra (c : Window) (i h d j : ℕ) :=
  tolAt c i (level h+116) + 4*(((d^10:ℕ):ℝ)^30 * schedule c i h d j) +
      4*(((d^10:ℕ):ℝ)^30 * schedule c i h d (j+1))

theorem bill (p : Layer c d) (i h) (e : j < tests c) :
    8*(d:ℝ)^4 * extra c i h d j ≤ tolAt c i (level h+160) ∧
    2*((1+8*(d:ℝ)^4)*extra c i h d j) ≤ tolAt c i (level h+140) := by
  have v : 0 ≤ extra c i h d j := by
    unfold extra
    have a := positive p i h j
    have b := positive p i h (j+1)
    have y := ep c i (level h+116)
    positivity
  have z : extra c i h d j ≤ tolAt c i (level h+119) := by
    have x := ScalarPrices.step c i (by norm_num : (9:ℝ) ≤ 10^15)
      (le_refl (level h+118+1))
    unfold extra
    linarith only [x,(size_schedule p i h e.le).2.2,(size_schedule p i h e).2.2,
      monotone c i (by omega : level h+116 ≤ level h+118)]
  have r := (factor_bound p).trans (p.poly (by decide))
  have b := (mul_le_mul r z v (bp c).le).trans_eq (ScalarPrices.next c i (level h+119))
  have y := mul_le_mul_of_nonneg_right
    (by nlinarith only [show 0 ≤ (d:ℝ)^4 by positivity] : 8*(d:ℝ)^4 ≤ 4*(1+8*(d:ℝ)^4)) v
  refine ⟨y.trans (b.trans (monotone c i (by omega))),?_⟩
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (2:ℝ) ≤ 4) (by positivity)) v).trans (b.trans (monotone c i (by omega)))

theorem fit (p : Layer c d) (dim : (k:ℝ) ≤ 4*scale c.t 450000) (i h) :
    CutSample.Steps d (thresholdRank c) (depth c) (tests c) (d^10) k
      (tolAt c i (level h+160)) (coeff c) (size c) ((d:ℝ)^10)
      (tolAt c i (level h+116)) (flat d) (tolAt c i (level h+121))
      (tolAt c i (level h+140)) (schedule c i h d) := by
  obtain ⟨t,r,u,v,w⟩ := total p dim
  obtain ⟨g,a,b⟩ := decrease p
  have y : (d:ℝ) ≤ ((d^10:ℕ):ℝ) := by rw [Nat.cast_pow];exact le_self_pow₀ p.one (by decide)
  refine ⟨p.pos,t,r,scale_pos ..,u,(scale_pos ..).le,g,a,b,p.margin (by decide),
    le_trans (by linarith only [p.big]) y,y,fun j _ => positive p i h j,
    fun _ e => (size_schedule p i h e).2.2.trans (monotone c i (by omega)),
    fun _ _ => (grow p i h _).1,fun _ e => (bill p i h e).1,?_,fun _ _ => (grow p i h _).2,
    fun _ e => (bill p i h e).2,fun _ e => (size_schedule p i h e).2.1.trans
      (monotone c i (by omega)),fun _ e => (size_schedule p i h e).2.1.trans
      (monotone c i (by omega)),repeats p,v,w,(rankcost p).2,factor_bound p⟩
  intro j _
  have x := positive p i h j
  have b := ep c i (level h+116)
  positivity
end Growth.IterationScales
end


/- Growth project. Output test through N^.45 on three successive alphabets.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.GrowingOrders
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open IterationScales TensorWindows TensorCoordinates
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
def columns (c : Window) := ⌈scale c.t 545000⌉₊
def step (c : Window) := scale c.t (-450010)
def weight (c : Window) := scale c.t (-94500)

theorem count (p : Layer c d) (m : Fintype.card M = columns c)
    (g : (Fintype.card I:ℝ) ≤ scale c.t 450000) :
    MeshCount.Size c d I M ∧
    (Fintype.card I:ℝ)*step c ≤ 1/2 ∧ 2/(Fintype.card M:ℝ) ≤ step c*weight c := by
  have v : (Fintype.card M:ℝ) ≤ 2*scale c.t 545000 := by
    rw [m];exact (RecordScale.ceil _ (by norm_num)).2
  have y : scale c.t 545000 ≤ (Fintype.card M:ℝ) := by rw [m];exact Nat.le_ceil _
  have t := (NumericalWindow.positive c.time).le
  refine ⟨⟨p,v.trans ((NumericalWindow.more p.sized.high (by norm_num)
    (by norm_num)).trans p.low),g.trans (scale_mono t (by norm_num)),?_⟩,?_,?_⟩
  · refine (mul_le_mul g v (Nat.cast_nonneg _) (scale_pos ..).le).trans ?_
    rw [mul_left_comm,←scale_add]
    exact NumericalWindow.more p.sized.high (by norm_num) (by norm_num)
  · rw [le_div_iff₀ (by norm_num),mul_comm _ (2:ℝ),step]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g (scale_pos ..).le)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [←scale_add]
    exact SampleScales.shrink p.sized _ (by norm_num) _ (by norm_num)
  rw [div_le_iff₀ ((scale_pos ..).trans_le y),step,weight,←scale_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left y (scale_pos ..).le)
  rw [←scale_add]
  exact le_trans (by norm_num : (2:ℝ) ≤ 10^90) (NumericalWindow.large p.sized.high (by norm_num))

theorem error (p : Layer c d) :
    (d:ℝ)*(weight c*(16*(2784^2/(d:ℝ)))+(weight c)^32) ≤ MeshTests.mass^2 := by
  have d₀ := p.dp
  have b := scale_pos c.t (-94500)
  have h : (d:ℝ)*(weight c*(16*(2784^2/(d:ℝ)))) = 16*2784^2*weight c := by
    field_simp
  have n : (d:ℝ)*weight c^32 ≤ scale c.t (-4) := by
    refine (mul_le_mul_of_nonneg_right p.high (pow_pos b 32).le).trans ?_
    rw [scale_mul,←scale_add]
    exact scale_mono (NumericalWindow.positive c.time).le (by norm_num)
  rw [mul_add,h,MeshTests.mass]
  have k : (10:ℝ)^25 * weight c ≤ 1 :=
    SampleScales.shrink p.sized _ (by norm_num) _ (by norm_num)
  linarith only [k,n,b,SampleScales.shrink p.sized ((10:ℝ)^25) (by norm_num) (-4) (by norm_num)]
end Growth.GrowingOrders
end
@[expose] public noncomputable section
namespace Growth.GrowingOrders
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j a b k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K T : E →L[ℝ] E}
open LayerCosts
variable {I M D : Type} [Fintype I] [Fintype M] [Fintype D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open IterationScales TensorWindows TensorCoordinates
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
theorem rates (p : Layer c d) (m : Fintype.card M = columns c)
    (w : Fintype.card D = d) (g : (Fintype.card I:ℝ) ≤ scale c.t 450000) :
    CutSample.Price I M D d (step c) (weight c) MeshTests.mass 2 (d:ℝ)⁻¹ := by
  obtain ⟨s,u,v⟩ := count p m g
  refine ⟨(scale_pos ..).le,(scale_pos ..).le,?_,u,v,by unfold MeshTests.mass;norm_num,
    by norm_num,by rw [w];exact error p,SampleScales.pad p (Nat.cast_le.mp s.order)⟩
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (NumericalWindow.positive c.time).le)

theorem entries (g : (Fintype.card I:ℝ) ≤ scale c.t 450000) (J K : E →L[ℝ] E) :
    (Fintype.card (I × UnitIndex J K):ℝ) ≤ 4*scale c.t 450000 := by
  have v : Fintype.card (UnitIndex J K) ≤ 4 := by
    change Fintype.card (Fin (finrank ℝ (pairSpace J K))) ≤ 4
    rw [Fintype.card_fin]
    exact pair_dim J K
  rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
  exact mul_le_mul (by exact_mod_cast v) g (Nat.cast_nonneg _) (by norm_num)

variable [DecidableEq I] [DecidableEq D] [Nonempty D]

theorem bound (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (I → D) ℝ F)
    (u : Valid c i h X J K) (v : Valid c i h Y J K) (z : Valid c i h Z J K)
    (f : Follows c i h X Y) (e : Follows c i h Y Z)
    (g : (Fintype.card I:ℝ) ≤ scale c.t 450000) :
    Bound d a X J K (flat (finrank ℝ E)) (tolAt c i (level h+116)) := by
  let M := Fin (columns c)
  have m : Fintype.card M = columns c := Fintype.card_fin _
  have : Nonempty M := Fintype.card_pos_iff.mp (by rw [m];exact Nat.ceil_pos.mpr (scale_pos ..))
  have p := u.layer
  have jp := p.dp
  have w := (finrank_eq_card_basis d.toBasis).symm
  have t := MeshTests.test (count p m g).1 w u.strict u.age u.spread
    (by positivity : 0 ≤ 9/(finrank ℝ E:ℝ))
    (div_le_div_of_nonneg_right (le_trans (by norm_num : (9:ℝ) ≤ 10^90)
      (NumericalWindow.large p.sized.high (by norm_num))) jp.le)
  refine CutSample.assemble d a M u.field (fun _ x => (u.linear _ x).1.eq)
    (fun _ x => (u.linear _ x).2.eq) u.strict.1
    (fit p (entries g J K) i h) ?_ (rates p m w g) (ep ..).le t (rankcost p).1
  intro s t
  exact SampleConflict.bound d (CutMotion.frame s D) u v z f e (by rw [Fintype.card_sum,Fintype.card_option,Fintype.card_coe];omega)
end Growth.GrowingOrders
end

/- Growth project. The order induction with the new small-output estimates.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MomentPaths
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m n₀ i j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K : E →L[ℝ] E}
open LayerCosts
variable {D : Type} [Fintype D] [DecidableEq D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open TensorWindows Submodule TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
variable (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {B : ℝ} {q : ℕ}
open FirstApprox (Moves)
open FieldCapture (Caught)
open scoped RealInnerProductSpace
def loss (B δ : ℝ) (q r : ℕ) := B^q*(δ+(5/6)^r)

theorem floor (a : 1 ≤ B) (y : 0 ≤ δ) (q r : ℕ) : δ ≤ loss B δ q r :=
  (le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 5/6) r)).trans
    (le_mul_of_one_le_left (add_nonneg y (pow_nonneg (by norm_num) r)) (one_le_pow₀ a))

theorem pay (a : 1 ≤ B) (y : 0 ≤ δ) (q r m : ℕ) :
    2*δ+(m:ℝ)*(6*loss B δ q (r+1))+2/3*(slotCost m*loss B δ q r) ≤
      slotCost m*loss B δ q (r+1) := by
  have u : 0 ≤ slotCost m := by unfold slotCost;positivity
  have t : (5/6:ℝ)*loss B δ q r ≤ loss B δ q (r+1) := by
    rw [loss,loss,mul_left_comm,pow_succ' (5/6:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (one_le_pow₀ a))
    linarith only [y]
  have x := mul_le_mul_of_nonneg_left t u
  have h := floor a y q (r+1)
  unfold slotCost at x ⊢
  linarith only [x,h,y,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (y.trans h)]

theorem start (a : 1 ≤ B) (y : 0 ≤ δ) (q m : ℕ) :
    2 ≤ slotCost m*loss B δ q 0 := by
  have v : 1 ≤ loss B δ q 0 := by
    rw [loss,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) (le_add_of_nonneg_left y)
  have t : 2 ≤ slotCost m := by unfold slotCost;linarith only [Nat.cast_nonneg (α:=ℝ) m]
  exact t.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 2).trans t) v)

def amp (n : ℕ) := (n:ℝ)^10

theorem high (p : Layer c n) : 1 ≤ amp n := one_le_pow₀ p.one

theorem spend (p : Layer c n) (t : (k:ℝ) ≤ scale c.t 450000)
    (u : (m:ℝ) ≤ 4*scale c.t 450000) (v : 0 ≤ δ) (q r : ℕ) :
    k*(slotCost m*loss (amp n) δ q r) ≤ loss (amp n) δ (q+1) r := by
  have x := (scale_mono (NumericalWindow.positive c.time).le
    (by norm_num : (450000:ℝ) ≤ 2999999)).trans p.low
  have y : slotCost m ≤ 160*n := by
    unfold slotCost
    linarith only [u,x,p.big]
  have z : (k:ℝ)*slotCost m ≤ amp n := by
    refine (mul_le_mul (t.trans x) y (by unfold slotCost;positivity) (Nat.cast_nonneg _)).trans ?_
    have e : (160:ℝ) ≤ (n:ℝ)^8 :=
      (by linarith only [p.big] : (160:ℝ) ≤ n).trans (le_self_pow₀ p.one (by decide))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans_eq (by unfold amp;ring)
  rw [←mul_assoc,show loss (amp n) δ (q+1) r = amp n*loss (amp n) δ q r by
    rw [loss,loss,pow_succ',mul_assoc]]
  exact mul_le_mul_of_nonneg_right z (v.trans (floor (high p) v q r))
end Growth.MomentPaths
end
@[expose] public noncomputable section
namespace Growth.MomentPaths
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m n₀ i j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K : E →L[ℝ] E}
open LayerCosts
variable {D : Type} [Fintype D] [DecidableEq D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open TensorWindows Submodule TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
variable (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {B : ℝ} {q : ℕ}
open FirstApprox (Moves)
open FieldCapture (Caught)
open scoped RealInnerProductSpace
structure Scene (c : Window) (i h : ℕ) (S : Finset (Rot E))
    (J K : E →L[ℝ] E) (Q : Submodule ℝ E) : Prop where
  initial : Valid c i h S J K
  cap : Caught c i (level h+115) S J K Q
  spread : ∀ {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (I → D) ℝ F),
    (Fintype.card I:ℝ) ≤ scale c.t 450000 →
      TensorCoordinates.Bound b a S J K (flat (finrank ℝ E)) (tolAt c i (level h+116))

theorem scene (u : Valid c i h X J K) (v : Valid c i h Y J K) (z : Valid c i h Z J K)
    (f : Follows c i h X Y) (e : Follows c i h Y Z) :
    ∃ Q, Scene c i h X J K Q := by
  have p := u.layer
  have n : (finrank ℝ E:ℝ) ≤ c.B := by simpa using p.poly (by decide : 1 ≤ 300)
  have hard : BGT.Gap.Power.Rotations.Rigid X op (thresholdRank c)
      (tolAt c i (level h+115+22)) :=
    fun P k => u.strict.1 P (fun _ a => (k _ a).trans (monotone c i (by omega)))
  obtain ⟨Q,t⟩ := FieldCapture.choose u.field u.linear n (p.margin (by decide)) hard
  exact ⟨Q,u,t,fun b a k => GrowingOrders.bound b a u v z f e k⟩

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty D]
  (a : OrthonormalBasis (I → D) ℝ F)

theorem plan (u : Scene c i h S J K Q)
    (ord : (Fintype.card I:ℝ) ≤ scale c.t 450000) :
    FirstApprox.Plan b a S J K Q (thresholdRank c)
      (flat (finrank ℝ E)) (tolAt c i (level h+116)) (tolAt c i (level h+160))
      (tolAt c i (level h+115)) (2*err c 1) (amp (finrank ℝ E)) := by
  have o := u.initial
  have p := o.layer
  have x := GrowingOrders.entries ord J K
  have z := IterationScales.total p x
  refine ⟨o.field,fun _ k => (o.linear _ k).1.eq,fun _ k => (o.linear _ k).2.eq,
    o.strict.1,p.pos,p.margin (by decide),z.1,?_,(IterationScales.rankcost p).2,
    IterationScales.factor_bound p,mul_nonneg (by norm_num) (rp ..).le,
    monotone _ _ (by omega),monotone _ _ (by omega),u.cap.covers,u.spread b a ord⟩
  have e : 10^90*(Fintype.card (I × UnitIndex J K):ℝ) ≤ finrank ℝ E := by
    have y : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ scale c.t 450001 := by
      refine (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [←mul_assoc]
      exact NumericalWindow.more p.sized.high (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (by linarith only [y,Nat.cast_nonneg (α:=ℝ) (Fintype.card (I × UnitIndex J K))] : (Fintype.card
        (I × UnitIndex J K):ℝ) ≤ scale c.t 450001) (by norm_num : (0:ℝ) ≤ 10^90)).trans
        ((NumericalWindow.more p.sized.high le_rfl (by norm_num)).trans p.low)
  linarith only [p.room,e,p.dp,Nat.cast_nonneg (α:=ℝ) (thresholdRank c)]
end Growth.MomentPaths
end
@[expose] public noncomputable section
namespace Growth.MomentPaths
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m n₀ i j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K : E →L[ℝ] E}
open LayerCosts
variable {D : Type} [Fintype D] [DecidableEq D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open TensorWindows Submodule TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
variable (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {B : ℝ} {q : ℕ}
open FirstApprox (Moves)
open FieldCapture (Caught)
open scoped RealInnerProductSpace
def Along (b : OrthonormalBasis D ℝ E) (S : Finset (Rot E)) (V : Rot E)
    (q : ℕ) (B δ η : ℝ) :=
  ∀ {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (a : OrthonormalBasis (I → D) ℝ F), Fintype.card I ≤ q →
    ∀ (r : ℕ) (X : F), ‖X‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε →
    B^r*ε ≤ η → (∀ W ∈ S, ‖X - liftRot b a W X‖ ≤ ε) →
    ‖X - liftRot b a V X‖ ≤ loss B δ q r

omit [FiniteDimensional ℝ E] in
theorem Along.six (prev : Along b S V q B δ η)
    {I : Type} [Fintype I] [DecidableEq I]
    (a : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ q)
    (r : ℕ) (X : F) (n : ‖X‖ ≤ 6) {ε : ℝ} (ep : 0 ≤ ε)
    (cost : B^r*ε ≤ η) (fix : ∀ W ∈ S, ‖X - liftRot b a W X‖ ≤ 2*ε) :
    ‖X - liftRot b a V X‖ ≤ 6*loss B δ q r := by
  have y : ‖(1/6:ℝ) • X‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)];linarith
  have e := prev a ord r _ y ε ep cost fun W hW => by
    rw [map_smul,←smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
    linarith only [fix W hW,ep]
  rw [map_smul,←smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)] at e
  linarith only [e]

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty D]
  (a : OrthonormalBasis (I → D) ℝ F) {T : E ⊗[ℝ] F}

theorem branch (u : Scene c i h S J K Q) (v : Admissible Q J K V)
    (ord : Fintype.card I ≤ q) (size : (q:ℝ) ≤ scale c.t 450000)
    (prev : Along b S V q (amp (finrank ℝ E)) (2*err c 1) (tolAt c i (level h+115)))
    (n : ‖T‖ ≤ 1) (fix : Moves b a S T ε) (p : 0 ≤ ε) (r : ℕ)
    (cost : (amp (finrank ℝ E))^r*ε ≤ tolAt c i (level h+115)) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b a V T)‖ ≤
      slotCost (Fintype.card (I × UnitIndex J K))*loss (amp (finrank ℝ E)) (2*err c 1) q r := by
  have one := high u.initial.layer
  have nn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (rp c 1).le
  have g := plan b a u ((Nat.cast_le.mpr ord).trans size)
  induction r generalizing T ε with
  | zero =>
    have f := norm_sub_le T (rotateFirst b a V T)
    rw [LinearIsometryEquiv.norm_map] at f
    exact (first_contract _ _).trans (f.trans ((by linarith only [n] : ‖T‖+‖T‖ ≤ 2).trans
      (start one nn _ _)))
  | succ r ih =>
    have ep := mul_nonneg (zero_le_one.trans one) p
    have y := cost
    rw [pow_succ,mul_assoc] at y
    have lo := le_mul_of_one_le_left ep (one_le_pow₀ one (n:=r))
    obtain ⟨H,W,⟨X,rfl⟩,bound,move,m,f,e⟩ := FirstApprox.step b a g n fix p (lo.trans y)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [m]
    have wf : Moves b a S ((3/2:ℝ) • W) (amp (finrank ℝ E)*ε) := by
      intro R hR
      rw [map_smul,←smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [f R hR,ep]
    have tail := ih wn wf ep y
    have part (j : I × UnitIndex J K) (U : Rot E) (t : U ∈ S) :
        ‖X j-liftRot b (tails j.1 D) U (X j)‖ ≤ 2*ε := by
      have z := part_norm b a g.jk (X-rotatedParts b U X) g.dim g.count j
      rw [map_sub,←assembly_rotate b a (g.cj U t) (g.ck U t)] at z
      exact z.trans (mul_le_mul_of_nonneg_left (move U t) (by norm_num))
    have u₁ (j : I × UnitIndex J K) : ‖X j‖ ≤ 6 :=
      (part_norm b a g.jk X g.dim g.count j).trans (by linarith only [bound])
    have y₁ := assembly_motion b a v.left v.right X
      (r:=6*loss (amp (finrank ℝ E)) (2*err c 1) q (r+1))
      (fun j => prev.six b _ ((tail_card j.1).le.trans ord) _ _ (u₁ j) p cost (part j))
    exact (branch_motion b a v.fix e y₁ tail).trans (pay one nn _ _ _)
end Growth.MomentPaths
end
@[expose] public noncomputable section
namespace Growth.MomentPaths
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m n₀ i j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K : E →L[ℝ] E}
open LayerCosts
variable {D : Type} [Fintype D] [DecidableEq D]
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open TensorWindows Submodule TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
variable (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {B : ℝ} {q : ℕ}
open FirstApprox (Moves)
open FieldCapture (Caught)
open scoped RealInnerProductSpace
variable [Nonempty D]

theorem path (u : Scene c i h S J K Q) (v : Admissible Q J K V)
    (size : (q:ℝ) ≤ scale c.t 450000) :
    Along b S V q (amp (finrank ℝ E)) (2*err c 1) (tolAt c i (level h+115)) := by
  have p := u.initial.layer
  have y := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (rp c 1).le
  induction q with
  | zero =>
    intro I F _ _ _ _ _ a ord r X _ _ _ _ _
    have z : (univ : Finset I) = ∅ := Finset.card_eq_zero.mp (by rw [card_univ];omega)
    apply (telescope_slots b a Q v.fix X).trans
    rw [z,sum_empty]
    exact y.trans (floor (high p) y _ _)
  | succ q ih =>
    have under : (q:ℝ) ≤ scale c.t 450000 := (Nat.cast_le.mpr (Nat.le_succ _)).trans size
    intro I F _ _ _ _ _ a ord r X n ε ep cost fix
    have k := (Nat.cast_le.mpr ord).trans size
    apply (telescope_slots b a Q v.fix X).trans
    apply le_trans _ (spend p k (GrowingOrders.entries k J K) y q r)
    rw [←nsmul_eq_mul,←card_univ,←sum_const]
    refine sum_le_sum fun j _ => ?_
    rw [map_sub,focus_rotate]
    have d := tail_card j
    have t : Fintype.card {l // l ≠ j} ≤ q := by omega
    have place : Moves b (tails j D) S (focusAt b a j X) ε := by
      intro W hW
      rw [←focus_rotate,←map_sub,LinearIsometryEquiv.norm_map]
      exact fix W hW
    apply (branch b (tails j D) u v t under (ih under)
      (by rwa [LinearIsometryEquiv.norm_map]) place ep r cost).trans
    refine mul_le_mul_of_nonneg_right ?_ (y.trans (floor (high p) y _ _))
    rw [slotCost,slotCost,Fintype.card_prod,Fintype.card_prod]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ d.le)) (by norm_num))
end Growth.MomentPaths
end

/- Growth project. Left invariance through growing orders on the common space.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MomentConclusion
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K : E →L[ℝ] E}
open LayerCosts
variable
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open TensorWindows Submodule TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
variable {Q : Submodule ℝ E} {V : Rot E}
  {B : ℝ} {q : ℕ}
open FirstApprox (Moves)
open FieldCapture (Caught)
open scoped RealInnerProductSpace
open MomentPaths MatchingAlphabet
open BGT.Gap.Power.Rotations.Front (LeftMoments)
variable {μ : Law E} {I : Type} [Fintype I]
def times (c : Window) := ⌈scale c.t 999500⌉₊

theorem travel (p : Layer c d) (i h) :
    (amp d)^times c * tolAt c i (level h+113) ≤ tolAt c i (level h+115) := by
  have y : (amp d)^times c ≤ c.B := by
    rw [amp,←pow_mul]
    apply MeshCount.expand p
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left (RecordScale.ceil c (by norm_num : (0:ℝ) ≤ 999500)).2
      (by norm_num : (0:ℝ) ≤ 10)).trans ?_
    rw [←mul_assoc]
    exact NumericalWindow.more p.sized.high (by norm_num) (by norm_num)
  refine (mul_le_mul_of_nonneg_right y (ep ..).le).trans ?_
  rw [ScalarPrices.next]
  exact monotone _ _ (by omega)

theorem decay (s : Sized c) : (5/6:ℝ)^times c ≤ exp (-scale c.t 999450) := by
  have v : (5/6:ℝ) ≤ exp (-(1/6:ℝ)) := by linarith only [Real.add_one_le_exp (-(1/6:ℝ))]
  have h : 6*scale c.t 999450 ≤ (times c:ℝ) :=
    (NumericalWindow.more s.high (by norm_num) (by norm_num : (999450:ℝ)+1 ≤ 999500)).trans
      (Nat.le_ceil _)
  refine (pow_le_pow_left₀ (by norm_num) v (times c)).trans ?_
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [h]

theorem multiplier (p : Layer c d) (v : (q:ℝ) ≤ scale c.t 450000) :
    (amp d)^q ≤ exp (scale c.t 450003) := by
  rw [amp,←pow_mul,←Real.log_le_iff_le_exp (pow_pos p.dp _),Real.log_pow,
    Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (MeshCount.log_high p) (by positivity : 0 ≤ 10*(q:ℝ))).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 10))
    (scale_pos ..).le).trans ?_
  rw [mul_assoc,←scale_add]
  exact NumericalWindow.more p.sized.high (by norm_num) (by norm_num)

theorem precision (p : Layer c d) (v : (q:ℝ) ≤ scale c.t 450000) :
    loss (amp d) (2*err c 1) q (times c) ≤ OrderSearch.precision c.t := by
  have ht := (NumericalWindow.positive c.time).le
  have a : err c 1 ≤ exp (-scale c.t 999450) := by
    rw [err,pow_one,p.sized.medium]
    exact (WordScales.eu ..).trans
      (Real.exp_le_exp.mpr (neg_le_neg (scale_mono ht (by norm_num))))
  have y : 2*err c 1+(5/6:ℝ)^times c ≤ exp 2*exp (-scale c.t 999450) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp 2) (Real.exp_pos _).le)
    linarith only [a,decay p.sized]
  have np := rp c 1
  refine (mul_le_mul (multiplier p v) y (by positivity) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,OrderSearch.precision,Real.exp_le_exp]
  linarith only [scale_mono ht (by norm_num : (450003:ℝ) ≤ 999400),
    NumericalWindow.more p.sized.high (by norm_num : (4:ℝ) ≤ 10^90)
      (by norm_num : (999400:ℝ)+1 ≤ 999450),
    NumericalWindow.large p.sized.high (by norm_num : (1:ℝ) ≤ 999400)]
end Growth.MomentConclusion
end
@[expose] public noncomputable section
namespace Growth.MomentConclusion
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K : E →L[ℝ] E}
open LayerCosts
variable
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open TensorWindows Submodule TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
variable {Q : Submodule ℝ E} {V : Rot E}
  {B : ℝ} {q : ℕ}
open FirstApprox (Moves)
open FieldCapture (Caught)
open scoped RealInnerProductSpace
open MomentPaths MatchingAlphabet
open BGT.Gap.Power.Rotations.Front (LeftMoments)
variable {μ : Law E} {I : Type} [Fintype I]
theorem columns (p : Layer c d) (g : (k:ℝ) ≤ scale c.t 450000)
    (n : 0 ≤ ε) (t : ε ≤ 1) :
    2*ε+(1+ε)*((d:ℝ)^k*(k*ε))+2*ε ≤ c.B*(c.B*ε) := by
  have y : (k:ℝ) ≤ d := g.trans
    ((scale_mono (NumericalWindow.positive c.time).le (by norm_num)).trans p.low)
  have u : (d:ℝ)^(k+1) ≤ c.B := by
    apply MeshCount.expand p
    rw [Nat.cast_add,Nat.cast_one]
    have h := NumericalWindow.large p.sized.high (by norm_num : (1:ℝ) ≤ 450000)
    exact (show (k:ℝ)+1 ≤ 2*scale c.t 450000 by linarith only [g,h]).trans
      (NumericalWindow.more p.sized.high (by norm_num) (by norm_num))
  rw [pow_succ] at u
  have e : (d:ℝ)^k*(k*ε) ≤ c.B*ε := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (d:ℝ)^k)).trans u) n
  have a := mul_le_mul (show 1+ε ≤ 2 by linarith only [t]) e (by positivity) (by norm_num)
  have b := le_mul_of_one_le_left n (ScalarPrices.unit c)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by linarith only [base c] : (6:ℝ) ≤ c.B) (mul_nonneg (bp c).le n))
  linarith only [a,b]

theorem moments [Nontrivial E] (u : Scene c i h S J K Q)
    (test : μ.Compares S (tolAt c i (level h+111))
      (tolAt c i (level h+111)) (tolAt c i (level h+111))) :
    LeftMoments μ Q J K (Steps c.t 450000) (OrderSearch.precision c.t) := by
  intro V v I _ ord z w n m
  let D := Fin (finrank ℝ E)
  have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.mp u.initial.layer.pos
  let F := EuclideanSpace ℝ (I → D)
  let b := stdOrthonormalBasis ℝ E
  let a : OrthonormalBasis (I → D) ℝ F := EuclideanSpace.basisFun _ _
  have p := u.initial.layer
  have j : (Fintype.card I:ℝ) ≤ scale c.t 450000 :=
    (Nat.cast_le.mpr ord).trans (Nat.floor_le (scale_pos ..).le)
  have o := u.initial.age
  have r : tolAt c i (level h+111) ≤ 1 :=
    (tiny _ _ (by unfold level;omega)).trans (by norm_num)
  have y := (ep c i (level h+111)).le
  apply testProd_displace b a w m
  refine le_trans ?_ (precision p j)
  refine MomentPaths.path b u v j a le_rfl (times c) _ (mean_norm _ (productAt_bound b a n))
    _ (ep ..).le (travel p i h) ?_
  intro W hW
  refine (productAt_fixed b a n hW y y test).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact (columns p j y r).trans_eq (by rw [ScalarPrices.next,ScalarPrices.next])
end Growth.MomentConclusion
end
@[expose] public noncomputable section
namespace Growth.MomentConclusion
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K : E →L[ℝ] E}
open LayerCosts
variable
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open TensorWindows Submodule TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
variable {Q : Submodule ℝ E} {V : Rot E}
  {B : ℝ} {q : ℕ}
open FirstApprox (Moves)
open FieldCapture (Caught)
open scoped RealInnerProductSpace
open MomentPaths MatchingAlphabet
open BGT.Gap.Power.Rotations.Front (LeftMoments)
variable {μ : Law E} {I : Type} [Fintype I]
open BGT.Gap.Power hiding level
theorem solved [Nontrivial E] (u : Scene c i h S J K Q) : Solved c i h S J K := by
  have p := u.initial.layer
  have k := u.initial.age
  have v : Fixed S id Q.starProjection (tolAt c i (level h+160)) :=
    fun U e => (u.cap.fixed U e).trans (monotone c i (by omega))
  have w := MeshTests.rank p u.initial.strict u.cap.rank v
  obtain ⟨μ,s,y⟩ := p.make S i (by unfold level;omega : level h+110+1 ≤ 100000000)
  refine ⟨Q,μ,⟨⟨c.time,p.low,p.high⟩,p.sized.high,w,u.initial.field,?_,moments u y,u.cap.field⟩,v⟩
  intro a ha
  obtain ⟨lo,g⟩ := mem_marks.mp (s ha)
  exact pow_subset_pow_right u.initial.alpha.unit lo g

theorem goal : Goal := by
  intro c i h E _ _ _ _ J K X Y Z u v z f e
  obtain ⟨Q,s⟩ := MomentPaths.scene u v z f e
  exact solved s
end Growth.MomentConclusion
end
@[expose] public noncomputable section
namespace Growth.MomentConclusion
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OrbitWindow SplittingTimes ScalarPrices TrackedBlocks
open NumericalWindow (Sized)
open LabelCaps LogCosts OrderSum Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp)
open scoped Pointwise Classical
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t x y z v u : ℝ} {m d i j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset (Rot E)} {J K : E →L[ℝ] E}
open LayerCosts
variable
  {W : Submodule ℝ E} {h r : ℕ} {ε δ η ρ τ ξ ζ α β : ℝ}
open FieldWindow (level)
open MeshCount (rounds)
open SampleConflict (flat)
variable {n o : ℕ}
open TensorWindows Submodule TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y Z : Finset (Rot E)}
variable {Q : Submodule ℝ E} {V : Rot E}
  {B : ℝ} {q : ℕ}
open FirstApprox (Moves)
open FieldCapture (Caught)
open scoped RealInnerProductSpace
open MomentPaths MatchingAlphabet
open BGT.Gap.Power.Rotations.Front (LeftMoments)
variable {μ : Law E} {I : Type} [Fintype I]
open StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion MarkedWindows
open scoped LabelledMotion
variable {G Γ : Type} [Group G] [Group Γ] [MulAction Γ F] {A : Finset (Word G E)}
  {S₀ T₀ T₁ : Finset G} {ν : Γ →* G} {U₀ : Γ →* Rot F} {M : Submodule ℝ F}
  {L : ℕ → Set Γ}

theorem exclude (model : Model c S₀ n k m j E A)
    (w : AffineWindow.Input L U₀ M ν T₀ T₁ d l (Steps c.t 444000) c.t)
    (sub : T₁ ⊆ S₀^(c.z^10)) : False := by
  obtain ⟨C,_,e,y,_,r⟩ := model.ready.choose w
  exact TensorWindows.no_model model r (e.trans sub) y goal
end Growth.MomentConclusion
end
