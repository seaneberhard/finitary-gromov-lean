/- Growth project. Passage to the next alphabet in spectral coordinates.
   Apache-2.0. -/
module
public import PowerGap.BeyondCoding
public import PowerGap.BeyondNested

@[expose] public noncomputable section
namespace Growth.RowMotion
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq Ω] [DecidableEq D]
  (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
variable [FiniteDimensional ℝ W]

theorem lifted (U : Rot E) :
    matrix a (liftRot d a U) = box Ω (matrix d U) := by
  funext i j
  change ⟪a i,liftRot d a U (a j)⟫ = _
  rw [lift_basis,←mono_basis d a i,mono_inner]
  rfl

omit [DecidableEq D] in
theorem size (T : (Ω → D) → ℝ) : normSq T = ∑ i : Ω → D, T i^2 := by
  unfold normSq
  congr 2
  exact Subsingleton.elim _ _

omit [DecidableEq D] [FiniteDimensional ℝ W] in
theorem sub {x y : (Ω → D) → ℝ} :
    normSq (fun i => x i-y i) = ‖coord a x-coord a y‖^2 := by
  have v : coord a x-coord a y = coord a (fun i => x i-y i) := by
    simp [TwoFrames.coord,sub_smul,sum_sub_distrib]
  rw [v,Coordinates.dot,size]

theorem adapt {A : Type} (f g : Fintype A) (R : A → A → ℝ) (z : A → ℝ) :
    @act A A f R z = @act A A g R z := by rw [Subsingleton.elim f g]

theorem movement (U : Rot E) :
    Shift (matrix d U) T δ ↔ ‖coord a T - liftRot d a U (coord a T)‖^2 ≤ δ^2 := by
  rw [Shift,sub a,←lifted d a]
  rw [adapt _ (inferInstance : Fintype (Ω → D)),funext (TwoFrames.read a (liftRot d a U) T),TwoFrames.expand]

omit [DecidableEq D] [FiniteDimensional ℝ W] in
theorem inside {V : (Ω → D) → (Ω → D) → ℝ} {s : Finset (Ω → D)}
    (b : OrthonormalBasis (Ω → D) ℝ W) (r : ∀ j, b j = coord a (V j))
    (w : InSpace V s T) : coord a T ∈ axis b s := by
  rw [←b.sum_repr' (coord a T)]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases u : j ∈ s
  · exact (axis b s).smul_mem _ (Submodule.subset_span ⟨⟨j,u⟩,rfl⟩)
  have p : ⟪b j,coord a T⟫ = 0 := by rw [r,TwoFrames.dot];exact w.2 j u
  simp [p]
end Growth.RowMotion
end
@[expose] public noncomputable section
namespace Growth.RowMotion
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq Ω] [DecidableEq D]
  (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
variable [FiniteDimensional ℝ W]

include a in
theorem freeze (f : Follows c i h X Y) (k : Fintype.card Ω ≤ 4)
    (p : level h+100 ≤ l) (q : l ≤ 90000000)
    {V : (Ω → D) → (Ω → D) → ℝ} {s : Finset (Ω → D)}
    (b : Dot (swap V)) (w : (s.card:ℝ) ≤ scale c.t 2500000)
    (u : 0 ≤ ε) (rate : (Fintype.card (Ω → D):ℝ)^2*ε ≤ tolAt c i l)
    (st : ∀ U ∈ X, Stable V s (box Ω (matrix d U)) ε)
    (v : InSpace V s T) : ∀ U ∈ Y, Shift (matrix d U) T (tolAt c i (l+3)) := by
  obtain ⟨a₀,r⟩ := reframe a b
  have z : Fixed X (liftRot d a) (axis a₀ s).starProjection (tolAt c i l) := by
    intro U hU
    refine (TwoFrames.stable a _ r u ?_).trans rate
    rw [lifted]
    exact st _ hU
  intro U hU
  have m := f.tensor d a k l p q _ (by rw [axis_rank];exact w) z U hU _ (inside a a₀ r v)
  have t : ‖coord a T‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [Coordinates.dot,one_pow]
    exact v.1
  rw [movement d a,norm_sub_rev]
  exact pow_le_pow_left₀ (norm_nonneg _) (m.trans (mul_le_of_le_one_right (ep ..).le t)) _

include a in
theorem words (f : Follows c i h X Y) (k : Fintype.card Ω ≤ 64)
    (p : Layer c (Fintype.card D)) (u : level h+101 ≤ l)
    (n : normSq T ≤ 1) (s : ∀ U ∈ X, Shift (matrix d U) T (tolAt c i l)) :
    ∀ U ∈ Y, Shift (matrix d U) T (tolAt c i (l+2)) := by
  intro U hU
  obtain ⟨V,w,e⟩ := f.words _ hU
  have v := (movement d a V).mp (SampleWords.word (ep ..).le s w)
  have y := le_of_sq_le_sq v (mul_nonneg (bp c).le (ep ..).le)
  have t : ‖coord a T‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [Coordinates.dot,one_pow]
    rw [←size]
    exact n
  have a₀ : (Fintype.card (Ω → D):ℝ)*Fintype.card Ω ≤ c.B := by
    rw [Fintype.card_fun,Nat.cast_pow]
    have j : (Fintype.card Ω:ℝ) ≤ Fintype.card D :=
      (show (Fintype.card Ω:ℝ) ≤ 64 by exact_mod_cast k).trans (by linarith only [p.big])
    exact (mul_le_mul_of_nonneg_left j (by positivity)).trans (by
      rw [←pow_succ];exact p.poly (by omega))
  have m := PowerTracking.close d a U V e
  rw [←mul_assoc] at m
  have g := m.trans (mul_le_mul a₀ (monotone c i u) (ep ..).le (bp c).le)
  have z := (op (liftRot d a U)-op (liftRot d a V)).le_opNorm (coord a T)
  have b := z.trans ((mul_le_of_le_one_right (norm_nonneg _) t).trans g)
  have w₀ : ‖liftRot d a V (coord a T)-liftRot d a U (coord a T)‖ ≤ c.B*tolAt c i l := by
    rw [norm_sub_rev]
    exact b
  rw [movement d a]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (liftRot d a V (coord a T)) _).trans
    ((add_le_add y w₀).trans ?_)
  rw [ScalarPrices.next,←two_mul]
  exact ScalarPrices.step c i (by norm_num) le_rfl
end Growth.RowMotion
end
@[expose] public noncomputable section
namespace Growth.RowMotion
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq Ω] [DecidableEq D]
  (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open SlotSpectrum MovingChoice
variable {τ : (Option I → D) → ℝ} {s : Finset I}

def gap (d : ℕ) := ((d:ℝ)^20)⁻¹

omit [DecidableEq D] in
theorem price (p : Layer c (Fintype.card D)) (u : Fintype.card Ω ≤ 4) (i l) :
    (Fintype.card (Ω → D):ℝ)^2*(2*|tolAt c i l|/gap (Fintype.card D)) ≤ tolAt c i (l+1) := by
  have b := p.dp
  have y : (Fintype.card (Ω → D):ℝ) ≤ (Fintype.card D:ℝ)^4 := by
    rw [Fintype.card_fun,Nat.cast_pow]
    exact pow_le_pow_right₀ p.one u
  rw [gap,div_inv_eq_mul,abs_of_pos (ep ..),←ScalarPrices.next]
  have h : (Fintype.card (Ω → D):ℝ)^2*2*(Fintype.card D:ℝ)^20 ≤ c.B := by
    have t : (2:ℝ) ≤ Fintype.card D := by linarith only [p.big]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (by positivity) y 2) t (by norm_num) (by positivity)) (pow_pos b 20).le) ?_
    rw [←pow_mul,←pow_succ,←pow_add]
    exact p.poly (by decide)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (ep ..).le)
  ring

theorem high (f : Follows c i h X Y) (p : Layer c (Fintype.card D)) (u : s.card ≤ 3)
    (j : level h+100 ≤ l) (k : l+1 ≤ 90000000) (n : normSq τ ≤ 1)
    (move : ∀ U ∈ X, Shift (matrix d U) τ (tolAt c i l))
    (r : 0 < x) (big : 1 ≤ scale c.t 2500000 * x)
    (C : Choice τ s x (gap (Fintype.card D))) {v : FrontRow s D → ℝ}
    (z : InSpace C.V C.F v) :
    ∀ U ∈ Y, Shift (matrix d U) v (tolAt c i (l+4)) := by
  have b : Fintype.card (Option s) ≤ 4 := by rw [Fintype.card_option,Fintype.card_coe];omega
  have y := SlotSpectrum.moved (W:=matrix d) n s (fun _ _ => TwoFrames.orthogonal d d _) move
  have w : (C.F.card:ℝ) ≤ scale c.t 2500000 := by
    apply le_of_mul_le_mul_right _ r
    exact (SpectralWindow.rank C.window C.spec.nn).trans
      ((SpectralList.total C.spec).le.trans (y.unit.trans big))
  have g : 0 < gap (Fintype.card D) := inv_pos.mpr (pow_pos p.dp _)
  exact freeze d (EuclideanSpace.basisFun (FrontRow s D) ℝ) f b (by omega : level h+100 ≤ l+1)
    k C.spec.rows w (by positivity) (price p b i l) (FreezeHigh.all_stable y C.spec C.window g) z
end Growth.RowMotion
end


/- Growth project. Scalar tests for the full signed combination of high rows.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.HighRows
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq Ω]
  (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice ScalarBody ScalarAxes Coordinates
open Join SpectralFactors FreezeHigh RepeatedInput TraceSelection BeforeMask
open SignMatrix PairInput
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  {H : Fin n → D → A → ℝ} {V : D → A → ℝ}
  {U : L → D → D → ℝ} {W' : L → A → A → ℝ} {t : Finset L}
theorem direct (f : Full H V t U W' x ε ζ)
    (small : ε*x⁻¹ ≤ 1/2) (bill : ζ ≤ δ * mass V) :
    ScalarFit H V x ε δ := by
  obtain ⟨u,b,w,_,k,B,R,e,v,z⟩ := f
  refine ⟨combine H u,_,u,mass_pos _,b,?_,w,?_,k,B,R,e,v,z.trans bill⟩
  · exact mul_le_of_le_one_left (mass_pos _) (by linarith only [small])
  have a (i : D) (j : A) :
      V i j * combine H u i j = ∑ k, V i j * H k i j * u k := by
    simp only [combine,mul_sum,mul_assoc]
  simp only [ScalarResidual.dot,a,sum_mul]
  rw [sum_comm (f:=fun k i => ∑ j, V i j * H k i j * u k)]
  exact sum_congr rfl fun _ _ => sum_comm

def price (m : ℕ) := ((m:ℝ)^10)⁻¹
def budget (c : OrbitWindow.Window) := (8:ℝ)*thresholdRank c

theorem small (p : Layer c n) : budget c*(n:ℝ)⁻¹ ≤ 1/2 := by
  rw [← div_eq_mul_inv,div_le_iff₀ p.dp,budget]
  linarith only [p.room,Nat.cast_nonneg (α:=ℝ) (thresholdRank c)]

theorem bill (p : Layer c n) (v : 1 ≤ (n:ℝ)*x) :
    (n:ℝ) * (4*err c 20)^2 ≤ price n * x := by
  have a := p.dp
  have b : err c 20 ≤ ((n:ℝ)^20)⁻¹ :=
    inv_anti₀ (pow_pos a _) ((p.poly (by decide)).trans
      (le_self_pow₀ ((p.one.trans (le_self_pow₀ p.one (by decide : 20 ≠ 0))).trans
        (p.poly (by decide))) (by decide)))
  have y : 0 ≤ err c 20 := by unfold err;positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 4)) 2) a.le).trans ?_
  have m : (16:ℝ) ≤ (n:ℝ)^28 :=
    (show (16:ℝ) ≤ n by linarith only [p.big]).trans (le_self_pow₀ p.one (by decide))
  unfold price
  calc
    _ ≤ ((n:ℝ)^10)⁻¹ * (1/(n:ℝ)) := by field_simp;linarith only [m]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀' a).mpr v) (by positivity)
end Growth.HighRows
end
@[expose] public noncomputable section
namespace Growth.HighRows
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq Ω]
  (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice ScalarBody ScalarAxes Coordinates
open Join SpectralFactors FreezeHigh RepeatedInput TraceSelection BeforeMask
open SignMatrix PairInput
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  {H : Fin n → D → A → ℝ} {V : D → A → ℝ}
  {U : L → D → D → ℝ} {W' : L → A → A → ℝ} {t : Finset L}
variable [FiniteDimensional ℝ E] {v : (Option Ω → D) → ℝ}

theorem layer (u : Valid c i h Y J K) (d : OrthonormalBasis D ℝ E) :
    Layer c (Fintype.card D) := by
  rw [←finrank_eq_card_basis d.toBasis]
  exact u.layer

theorem full_fit [Unique Ω] (u : Valid c i h Y J K)
    (one : normSq v ≤ 1) (lb : 1 ≤ (Fintype.card D:ℝ)*normSq v)
    (shift : ∀ U ∈ Y, Shift (matrix d U) v (tolAt c i l))
    (time : l ≤ level h+160) :
    ScalarFit (axes d (cols Ω d) J K) (view v) (Fintype.card D) (budget c) (price (Fintype.card D)) := by
  let a := cols Ω d
  obtain ⟨R,w⟩ := of_array d a (view v)
  have n : ‖R‖ ≤ 1 := by
    refine (Coordinates.small d a R).trans (le_of_sq_le_sq ?_ (by norm_num))
    rw [← Coordinates.energy d a,w,CoarseFit.size,one_pow]
    exact one
  have t : Fixed Y id R (tolAt c i (level h+160)) := by
    intro U k
    have j := CoarseFit.move (shift _ k)
    rw [←w,ScalarAxes.single] at j
    refine (Coordinates.error d a U (ep c i l).le j).trans (monotone _ _ time)
  have g := ScalarAxes.full (l:=Y) (W:=id) d a u.layer.dp u.field
    (fun T k => (u.linear T k).1) (fun T k => (u.linear T k).2) (u.strict.2 R n t)
  rw [w,finrank_eq_card_basis d.toBasis] at g
  have p := layer u d
  exact direct g (small p) (by rw [CoarseFit.size];exact bill p lb)
end Growth.HighRows
end
@[expose] public noncomputable section
namespace Growth.HighRows
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq Ω]
  (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice ScalarBody ScalarAxes Coordinates
open Join SpectralFactors FreezeHigh RepeatedInput TraceSelection BeforeMask
open SignMatrix PairInput
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  {H : Fin n → D → A → ℝ} {V : D → A → ℝ}
  {U : L → D → D → ℝ} {W' : L → A → A → ℝ} {t : Finset L}
open RowMotion (gap)
variable [DecidableEq D] [FiniteDimensional ℝ E]

theorem first [Unique s] (u : Valid c i h Y J K) (f : Follows c i h X Y)
    (j : level h+100 ≤ l) (k : l+1 ≤ 90000000) (late : l+4 ≤ level h+160)
    (n : normSq τ ≤ 1) (move : ∀ U ∈ X, Shift (matrix d U) τ (tolAt c i l))
    (r : 0 < x) (big : 1 ≤ scale c.t 2500000 * x)
    (C : Choice τ s x (gap (Fintype.card D)))
    (a : BoundedSample.Axes τ s (axes d (cols s d) J K) y)
    (left : CutOrder.left τ s q (4/Fintype.card D))
    (right : CutOrder.right τ s q (4/Fintype.card D)) :
    TraceTest q s (family (high C.L C.F) C.V) (Fintype.card D) (budget c)
      (price (Fintype.card D)) ((finrank ℝ (pairSpace J K):ℝ)*y) := by
  have p := layer u d
  have split := high_low C.spec C.F
  obtain ⟨a₀,a₁⟩ := CutOrder.both split (by positivity) left right
  refine ⟨a₀,a₁,_,1,_,BoundedSample.observe_le split a,fun w => sign_fit _ _ w ?_⟩
  rw [scalar_sign]
  let σ := fun j => signAt w ((),j)
  have m : ∀ j, (σ j)^2 = 1 := fun j => by rw [sq];exact sign_sq _ _
  have e : s.card ≤ 3 := by rw [←Fintype.card_coe,Fintype.card_unique];decide
  rcases ThresholdCell.size_or_zero C.spec C.window σ m with b|b
  · exact CoarseFit.zero_fit _ (by rw [CoarseFit.size];exact b)
      (by unfold budget;positivity)
  have t := combined C.spec ((SlotSpectrum.norm τ s).le.trans n) C.F m
  refine full_fit d u (by rw [ThresholdCell.sum_norm];exact t.1) ?_
    (RowMotion.high d f p e j k n move r big C t) late
  exact big.trans (mul_le_mul ((scale_mono (NumericalWindow.positive c.time).le
    (by norm_num : (2500000:ℝ) ≤ 2999999)).trans p.low) b r.le p.dp.le)
end Growth.HighRows
end

/- Growth project. A common mask with singleton and motion bounds.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TensorMask
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I]
  (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks RankStage
open MovingMask (Almost)
variable {q : D → ℝ}
theorem expense (p : Layer c n) (i l) :
    (n:ℝ)^2 * (2*|tolAt c i l|/(1/(n:ℝ)^2)) ≤ tolAt c i (l+1) ∧
    ((n^10:ℕ):ℝ)^30*tolAt c i (l+1) ≤ tolAt c i (l+2) ∧
    RankStage.cost (n^10) (tolAt c i (l+1)) ≤ tolAt c i (l+3) ∧
    RankStage.radius (n^10)^2 ≤ 1/(n:ℝ) := by
  have g := p.dp
  have z : (2:ℝ) ≤ n := by linarith only [p.big]
  have a : ((n^10:ℕ):ℝ)^30*tolAt c i (l+1) ≤ tolAt c i (l+2) := by
    rw [←ScalarPrices.next c i (l+1),Nat.cast_pow,←pow_mul]
    exact mul_le_mul_of_nonneg_right (p.poly (by decide)) (ep ..).le
  refine ⟨?_,a,?_,?_⟩
  · rw [abs_of_pos (ep ..),one_div,div_inv_eq_mul,←ScalarPrices.next]
    have f : 2*(n:ℝ)^4 ≤ c.B := by
      refine (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (n:ℝ)^4)).trans ?_
      rw [←pow_succ']
      exact p.poly (by decide)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right f (ep ..).le)
    ring
  · unfold RankStage.cost
    linarith only [a,monotone c i (by omega : l+1 ≤ l+2),
      ScalarPrices.step c i (by norm_num : (8:ℝ) ≤ 10^15) (le_refl (l+2+1))]
  rw [RankStage.radius,Nat.cast_pow]
  have m : (64:ℝ) ≤ (n:ℝ)^19 :=
    (show (64:ℝ) ≤ n by linarith only [p.big]).trans (le_self_pow₀ p.one (by decide))
  field_simp
  linarith only [m]

theorem move_cost (p : Layer c (Fintype.card D)) (u : Fintype.card Ω ≤ 4) (i l)
    (a : 1 ≤ (Fintype.card D:ℝ)*x) :
    Real.sqrt (MovingMask.cost Ω D (tolAt c i l) (tolAt c i (l+3))/x) ≤
      tolAt c i (l+4) := by
  have g := p.dp
  have r : 0 < x := pos_of_mul_pos_right (by linarith only [a] : 0 < (Fintype.card D:ℝ)*x) g.le
  have y : (Fintype.card (Ω → D):ℝ) ≤ (Fintype.card D:ℝ)^4 := by
    rw [Fintype.card_fun,Nat.cast_pow]
    exact pow_le_pow_right₀ p.one u
  let t := tolAt c i (l+3)
  have z : 0 < t := ep ..
  have b : tolAt c i l ≤ (Fintype.card D:ℝ)^4*t :=
    (monotone c i (by omega : l ≤ l+3)).trans (le_mul_of_one_le_left z.le (one_le_pow₀ p.one))
  have d : (4:ℝ) ≤ Fintype.card D := by linarith only [p.big]
  have m : 4*(Fintype.card D:ℝ)^9 ≤ (c.B:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ (Fintype.card D:ℝ)^9)).trans ?_
    rw [←pow_succ']
    exact (p.poly (by decide)).trans (le_self_pow₀ (ScalarPrices.unit c) (by decide))
  rw [Real.sqrt_le_iff,div_le_iff₀ r,MovingMask.cost,←ScalarPrices.next c i (l+3)]
  refine ⟨mul_nonneg (bp c).le z.le,?_⟩
  calc
    _ ≤ 2 * (((Fintype.card D:ℝ)^4*t)^2 + ((Fintype.card D:ℝ)^4*t)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (ep ..).le b _)
        (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) z.le)
          (mul_le_mul_of_nonneg_right y z.le) _)) (by norm_num)
    _ ≤ 2 * (((Fintype.card D:ℝ)^4*t)^2 + ((Fintype.card D:ℝ)^4*t)^2) *
        ((Fintype.card D:ℝ)*x) := le_mul_of_one_le_right (by positivity) a
    _ = 4*(Fintype.card D:ℝ)^9 * (t^2*x) := by ring
    _ ≤ (c.B:ℝ)^2 * (t^2*x) := mul_le_mul_of_nonneg_right m (by positivity)
    _ = (c.B*t)^2 * x := by ring
end Growth.TensorMask
end
@[expose] public noncomputable section
namespace Growth.TensorMask
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I]
  (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks RankStage
open MovingMask (Almost)
variable {q : D → ℝ}
structure Screen (c : OrbitWindow.Window) (i l : ℕ) (Y : Finset (Rot E))
    (d : OrthonormalBasis D ℝ E) (q : D → ℝ) : Prop where
  block : DirectSumList.Block q
  rank : (Fintype.card D:ℝ)-(∑ j, q j) ≤ thresholdRank c
  almost : ∀ U ∈ Y, Almost q (matrix d U) (tolAt c i (l+3))
  captures : SingleCapture.Captures (TwoFrames.Family d id) Y q
    (2*|tolAt c i l|/(1/(Fintype.card D:ℝ)^2)) (RankStage.radius ((Fintype.card D)^10)^2)

variable [FiniteDimensional ℝ E]
theorem choose (u : Valid c i h Y J K) (l : ℕ) (late : l+2 ≤ level h+160)
    (w : Fintype.card D = finrank ℝ E) :
    ∃ (d : OrthonormalBasis D ℝ E) (q : D → ℝ), Screen c i l Y d q := by
  have p : Layer c (Fintype.card D) := w.symm ▸ u.layer
  have e := expense p i l
  have v : (finrank ℝ E:ℝ) ≤ ((Fintype.card D^10:ℕ):ℝ) := by
    rw [←w,Nat.cast_pow]
    exact le_self_pow₀ p.one (by decide)
  have t : Geometry Y J K (thresholdRank c) (Fintype.card D^10)
      (tolAt c i (level h+160)) :=
    ⟨u.field,fun _ h => (u.linear _ h).1.eq,fun _ h => (u.linear _ h).2.eq,
      u.strict.1,u.layer.margin (by decide),le_trans (by linarith only [u.layer.big]) v,v⟩
  obtain ⟨P,_,s,hc⟩ := enlarge t (RankStage.bot (ep ..).le) (ep ..).le
    (e.2.1.trans (monotone c i late))
  obtain ⟨b,_,q,_,a⟩ := TwoFrames.common D w (le_refl P)
  refine ⟨b,q,a.1,?_,?_,?_⟩
  · rw [TwoFrames.rank a,w,sub_le_iff_le_add]
    have y := P.finrank_add_finrank_orthogonal
    exact_mod_cast (show finrank ℝ E ≤ thresholdRank c + finrank ℝ Pᗮ by
      have := s.rank;omega)
  · exact fun U ha => TwoFrames.almost a ((s.fixed U ha).trans e.2.2.1)
  exact TwoFrames.captured a hc (by positivity) (by unfold RankStage.radius;positivity)
    u.strict.1 (monotone c i (by omega)) (fun _ f _ g => (f _ g).trans e.1)
end Growth.TensorMask
end
@[expose] public noncomputable section
namespace Growth.TensorMask
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I]
  (d : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks RankStage
open MovingMask (Almost)
variable {q : D → ℝ}
variable {d : OrthonormalBasis D ℝ E}

theorem single [Nonempty D] (p : Layer c (Fintype.card D)) (a : Screen c i l Y d q)
    (t : normSq T ≤ 1) (u : ∀ U ∈ Y, Shift (matrix d U) T (tolAt c i l)) (j : Ω) :
    Holds (SlotFilter.one q j T) (fun k => k = j) (4/Fintype.card D) :=
  CaptureSlot.single t (fun _ _ => TwoFrames.orthogonal d d _) u a.block rfl
    (by positivity) (expense p i l).2.2.2 a.captures j

theorem weaken {R : D → D → ℝ} (a : Shift R T ε) (g : 0 ≤ ε) (t : ε ≤ δ) :
    Shift R T δ := le_trans a (pow_le_pow_left₀ g t 2)
end Growth.TensorMask
end

/- Growth project. A common short cut test on successive alphabets.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ShortCuts
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq D]
  {d : OrthonormalBasis D ℝ E} (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] [Nonempty D] {f g z : ℝ}
structure Input (c : OrbitWindow.Window) (i h l : ℕ) (X Y : Finset (Rot E))
    (J K : E →L[ℝ] E) (d : OrthonormalBasis D ℝ E) (q : D → ℝ)
    (τ : (Option I → D) → ℝ) : Prop where
  valid : Valid c i h Y J K
  next : Follows c i h X Y
  start : level h+101 ≤ l
  stop : l+4 ≤ level h+160
  mask : Screen c i (l+4) Y d q
  bound : Fintype.card I ≤ 63
  norm : normSq τ ≤ 1
  move : ∀ U ∈ X, Shift (matrix d U) τ (tolAt c i l)

omit [Nonempty D] [DecidableEq D] [DecidableEq I] in
theorem Input.layer (a : Input c i h l X Y J K d q τ) : Layer c (Fintype.card D) :=
  HighRows.layer a.valid d

omit [Nonempty D] [DecidableEq D] [DecidableEq I] in
theorem Input.finish (a : Input c i h l X Y J K d q τ) : l+1 ≤ 90000000 := by
  have v := a.valid.age
  have y := a.stop
  unfold level at y
  omega

omit [Nonempty D] in
theorem Input.later (a : Input c i h l X Y J K d q τ) :
    ∀ U ∈ Y, Shift (matrix d U) τ (tolAt c i (l+4)) := by
  have k : Fintype.card (Option I) ≤ 64 := by
    rw [Fintype.card_option];have := a.bound;omega
  have m := RowMotion.words d (EuclideanSpace.basisFun (Option I → D) ℝ) a.next k a.layer
    a.start a.norm a.move
  exact fun _ w => TensorMask.weaken (m _ w) (ep ..).le (monotone c i (by omega))

theorem Input.first (a : Input c i h l X Y J K d q τ)
    (b : FixedOrder.SmallAxes d J K τ z) (v : s.card = 1)
    (r : 0 < x) (big : 1 ≤ scale c.t 2500000*x)
    (C : Choice τ s x (gap (Fintype.card D))) :
    TraceTest q s (family (high C.L C.F) C.V) (Fintype.card D) (HighRows.budget c)
      (HighRows.price (Fintype.card D)) ((finrank ℝ (pairSpace J K):ℝ)*z) := by
  let _ : Unique s := Classical.choice
    (Fintype.card_eq_one_iff_nonempty_unique.mp (by simpa using v : Fintype.card s = 1))
  have m := TensorMask.single a.layer a.mask a.norm a.later
  have n := a.start
  exact HighRows.first d a.valid a.next (by omega) a.finish a.stop a.norm a.move r big C (b s)
    (MarginalRows.left_cut a.mask.block (by positivity) (m none) s)
    (MarginalRows.right_cut a.mask.block (by positivity) m v)
end Growth.ShortCuts
end
@[expose] public noncomputable section
namespace Growth.ShortCuts
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq D]
  {d : OrthonormalBasis D ℝ E} (a : OrthonormalBasis (Ω → D) ℝ W)
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] [Nonempty D] {f g z : ℝ}
theorem many (a : Input c i h l X Y J K d q τ) (w : s.card ≤ 3)
    (r : 0 < x) (big : 1 ≤ scale c.t 2500000*x)
    (C : Choice τ s x (gap (Fintype.card D)))
    (hf : 0 < f) (room : 1 ≤ (Fintype.card D:ℝ)*f) (hz : 0 ≤ z)
    (cut : s.card = 3 → ∀ i : I, Cut (PairInput.restricted τ q {i}) z)
    (no : FixedOrder.Excluded s D Y (4/(Fintype.card D:ℝ)/f) (z/x/f) (tolAt c i (l+8))) :
    ∑ j, mass (clip q (family (high C.L C.F) C.V) j) ≤ f := by
  have p := a.layer
  have h₀ := (SpectralFactors.nonneg C.spec.nn C.F).1
  rw [as_trace _ h₀]
  by_contra! y
  have sum := (sum_high C.spec C.F).trans ((SlotSpectrum.norm τ s).le.trans a.norm)
  obtain ⟨j,t,e⟩ := TraceLoss.survives h₀ sum hf.le y
  have k : j ∈ C.F := by
    by_contra v
    simp [SpectralFactors.high,v] at t
  have n := FreezeHigh.axis C.spec k
  have v : normSq (C.V j) ≤ 1 := by rw [ThresholdCell.sum_norm];exact n.1
  have u := a.start
  have move := RowMotion.high d a.next p w (by omega) a.finish a.norm a.move r big C n
  have b := TensorMask.single p a.mask v move
  have m := a.mask.block
  have atone := SlotFilter.preserve_one m (by positivity : 0 ≤ 4/(Fintype.card D:ℝ)) b
  apply no d _ (SlotFilter.unit (hf.trans e))
    (SlotFilter.normalized atone (by positivity) hf e.le)
  · intro h
    have order : Fintype.card (Option s) = 4 := by simp [h]
    have a₀ := CutOrder.pairs (CutOrder.from_tensor (high_low C.spec C.F)) hz order none
      (fun _ q' z' => NestedPairs.original hz m (cut h) q' z') j t
    have d₀ := (levels C.window r (by unfold RowMotion.gap;positivity)).1 j t
    have h₂ : Doubling.Sizes (SlotFilter.compress q (C.V j)) 2 (z/x) :=
      fun _ s' => CutSlots.weaker (a₀ _ s') (div_le_div_of_nonneg_left hz r d₀)
    exact SlotFilter.normalized h₂ (by positivity) hf e.le
  · intro U o
    have size : Fintype.card (Option s) ≤ 4 := by
      rw [Fintype.card_option,Fintype.card_coe];omega
    exact TensorMask.weaken
      (MovingMask.normalized_shift (TwoFrames.orthogonal d d U) m (a.mask.almost U o)
        (ep ..).le v (move _ o) hf e.le)
      (Real.sqrt_nonneg _) (move_cost p size i (l+4) room)
end Growth.ShortCuts
end

/- Growth project. Fixed order and six slot samples from the motion estimates.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ShortSamples
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 212000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq D]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] [Nonempty D] {f g z : ℝ}
open HighRows (price budget)
open ShortRemainders (w Covered)
open SamplingExpansion RepeatedInput Doubling ShortCuts
variable {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
  {b : ℕ → ℝ} {u μ ρ : ℝ}
def scalar (c : OrbitWindow.Window) (n : ℕ) (z : ℝ) :=
  2*price n+20*budget c/n+8*(4*z)

structure Bounds (c : OrbitWindow.Window) (M : Type) [Fintype M] (n : ℕ)
    (b : ℕ → ℝ) (u z f g y : ℝ) : Prop where
  pos : ∀ k, 0 < b k
  rank : ∀ k, 1 ≤ k → k ≤ 3 → 1 ≤ scale c.t 2500000*b k
  margin : ∀ k, 1 ≤ k → k ≤ 3 →
    b k + (n:ℝ)^(k+1)*RowMotion.gap n ≤ 2*b k
  small : 0 ≤ z
  paired : 0 ≤ u
  cutoff : 0 < f
  enough : 1 ≤ (n:ℝ)*f
  trace1 : 2*scalar c n z ≤ g
  trace2 : 8*f ≤ g
  pair : scalar c n 0 + 2*b 1 ≤ u
  limit : ∀ k, 1 ≤ k → k ≤ 3 → w M^k * (2*b k) ≤ y
  steps : w M ≤ 1
  cost : 0 ≤ y

theorem scalar_limit (a : 0 ≤ x) (t : x ≤ z) (J K : E →L[ℝ] E) (c) (n : ℕ) :
    2*price n+20*budget c/n+8*((finrank ℝ (pairSpace J K):ℝ)*x) ≤ scalar c n z := by
  have h : (finrank ℝ (pairSpace J K):ℝ) ≤ 4 := by exact_mod_cast pair_dim J K
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul h t a (by norm_num)) (by norm_num))

omit [DecidableEq D] in
theorem axes_of_cut {R : Fin n → D → (s → D) → ℝ}
    (hz : 0 ≤ z) (pairs : Sizes τ 2 z) (k : s.card = 1)
    (nn : ∀ j, mass (R j) = 1) : BoundedSample.Axes τ s R z := by
  have h : Holds τ (slots s) z := pairs (slots s) (by rw [counted,k])
  have ss := right_split (RepeatedInput.separated (D:=D) s)
  have c₀ := CutSlots.read (X:=τ) ss h
  have cut : Cut (array τ s) z := c₀
  intro j
  have m := reverse cut hz (fun x => R j x.2 x.1)
  rw [Fintype.sum_prod_type (f:=fun x : (s → D) × D => R j x.2 x.1 ^ 2),
    sum_comm (f:=fun x a => R j a x ^ 2)] at m
  exact m.trans (mul_le_of_le_one_right hz (nn j).le)

omit [DecidableEq D] in
theorem axes_of_pairs (d : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (hz : 0 ≤ z) (pairs : Sizes τ 2 z) : FixedOrder.SmallAxes d J K τ z := by
  intro s v
  have k : s.card = 1 := by rw [←Fintype.card_coe,Fintype.card_unique]
  exact axes_of_cut hz pairs k (ScalarAxes.norm (J:=J) (K:=K) d (ScalarAxes.cols s d))
end Growth.ShortSamples
end
@[expose] public noncomputable section
namespace Growth.ShortSamples
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 212000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq D]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] [Nonempty D] {f g z : ℝ}
open HighRows (price budget)
open ShortRemainders (w Covered)
open SamplingExpansion RepeatedInput Doubling ShortCuts
variable {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
  {b : ℕ → ℝ} {u μ ρ : ℝ}
variable (a : Input c i h l X Y J K d q τ)
  (r : Bounds c M (Fintype.card D) b u z f g y)
  (C : Choices τ (fun s => b s.card) (fun _ => RowMotion.gap (Fintype.card D)))

omit [DecidableEq D] [Nonempty D] [DecidableEq M] [Nonempty M] in
theorem lower (C : Choices τ (fun s => b s.card) (fun _ => RowMotion.gap (Fintype.card D)))
    (r : Bounds c M (Fintype.card D) b u z f g y)
    (p : Layer c (Fintype.card D)) (lo : 1 ≤ s.card) (hi : s.card ≤ 3) :
    Cut (columns (back C s)) (2*b s.card) := by
  have v := p.dp
  refine MovingChoice.lower C (r.pos _) (by unfold RowMotion.gap;positivity) ?_
  change b s.card + (Fintype.card (Option s → D):ℝ)*RowMotion.gap (Fintype.card D) ≤ _
  rw [Fintype.card_fun,Nat.cast_pow,Fintype.card_option,Fintype.card_coe]
  exact r.margin _ lo hi

include a r C
omit [DecidableEq M] [Nonempty M]
theorem two (w : s.card = 2)
    (no : FixedOrder.Excluded s D Y (4/(Fintype.card D:ℝ)/f) (u/b 2/f) (tolAt c i (l+8))) :
    4 * (∑ j, mass (clip q (MovingChoice.front C s) j)) ≤ g := by
  have v : 1 ≤ s.card := by omega
  have t : s.card ≤ 3 := by omega
  have y := ShortCuts.many a t (r.pos _) (r.rank _ v t) (C s) r.cutoff r.enough r.paired
    (fun h => by omega) (by rw [w];exact no)
  exact (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 4)).trans
    (by linarith only [r.trace2,r.cutoff])

theorem pair (small : FixedOrder.SmallAxes d J K τ 0) (j : I) :
    Cut (PairInput.restricted τ q {j}) u := by
  have k : ({j}:Finset I).card = 1 := card_singleton _
  have p := a.layer
  have m := r.pos 1
  have v := lower C r p k.ge (by omega)
  have t := a.first small k (r.pos _) (r.rank _ k.ge (by omega)) (C _)
  refine cut_mono (PairInput.bound (MovingChoice.split C _) a.norm a.mask.block p.dp
    (by unfold budget;positivity) (by unfold HighRows.price;positivity) (by rw [k];positivity) v t) ?_
  rw [k]
  exact (add_le_add_left (scalar_limit le_rfl le_rfl J K c _) _).trans r.pair
end Growth.ShortSamples
end
@[expose] public noncomputable section
namespace Growth.ShortSamples
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 212000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq D]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] [Nonempty D] {f g z : ℝ}
open HighRows (price budget)
open ShortRemainders (w Covered)
open SamplingExpansion RepeatedInput Doubling ShortCuts
variable {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
  {b : ℕ → ℝ} {u μ ρ : ℝ}
theorem six (a : Input c i h l X Y J K d q τ)
    (r : Bounds c M (Fintype.card D) b u z f g y)
    (order : Fintype.card I = 5) (pairs : Sizes τ 2 z)
    (no : ∀ s : Finset I, s.card = 2 →
      FixedOrder.Excluded s D Y (4/(Fintype.card D:ℝ)/f) (u/b 2/f) (tolAt c i (l+8)))
    (hr : 0 < ρ) (fee : ShortRemainders.cost M D g z y ≤ ρ) (pad : (1+μ^2)^5 ≤ 2) :
    Covered M (BeforeMask.output q τ) τ q μ ρ 2 := by
  have p := a.layer
  have hd := p.dp
  have hq := a.mask.block
  have hc := axes_of_pairs d J K r.small pairs
  let C := MovingChoice.select τ (fun s => b s.card) (fun _ => gap (Fintype.card D))
    (fun _ => by unfold RowMotion.gap;positivity)
  have t : BeforeMask.Tests M q τ (MovingChoice.front C) (back C) (2*b 1) (2*b 2)
      (Fintype.card D) (budget c) (price (Fintype.card D))
      ((finrank ℝ (pairSpace J K):ℝ)*z) g y := by
    refine ⟨fun _ _ _ => MovingChoice.split C _,?_,?_,?_,fun s w => two a r C w (no s w),
      (mul_le_mul_of_nonneg_left (scalar_limit r.small le_rfl J K c _)
        (by norm_num)).trans r.trace1,by simpa using r.limit 1 le_rfl (by decide),
      r.limit 2 (by decide) (by decide)⟩
    · intro s w
      simpa only [w] using lower C r p w.ge (by omega)
    · intro s w
      simpa only [w] using lower C r p (s:=s) (by omega) (by omega)
    · intro s w
      exact a.first hc w (r.pos _) (r.rank _ w.ge (by omega)) (C _)
  have one := r.pos 1
  have sec := r.pos 2
  have hg : 0 ≤ g := by linarith only [r.trace2,r.cutoff]
  exact ShortRemainders.short_with_padding order
    (short_case t hq a.norm hd (by unfold budget;positivity)
      (by unfold HighRows.price;positivity) (by positivity) (by positivity))
    hq ((SixChoice.norm hq).trans a.norm) (SixChoice.project hq r.small pairs)
    r.small hg r.cost r.steps hr (by norm_num) fee a.norm pad
end Growth.ShortSamples
end
@[expose] public noncomputable section
namespace Growth.ShortSamples
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 212000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I] [DecidableEq D]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] [Nonempty D] {f g z : ℝ}
open HighRows (price budget)
open ShortRemainders (w Covered)
open SamplingExpansion RepeatedInput Doubling ShortCuts
variable {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
  {b : ℕ → ℝ} {u μ ρ : ℝ}
theorem bounded (a : Input c i h l X Y J K d q τ)
    (r : Bounds c M (Fintype.card D) b u z f g y)
    (hc : FixedOrder.SmallAxes d J K τ 0)
    (no : ∀ s : Finset I, 2 ≤ s.card → s.card ≤ 3 →
      FixedOrder.Excluded s D Y (4/(Fintype.card D:ℝ)/f) (u/b s.card/f) (tolAt c i (l+8)))
    (hr : 0 < ρ) (fee : BoundedSample.cost I M D g y ≤ ρ)
    (pad : (1+μ^2)^(Fintype.card I) ≤ 2) :
    Covered M (BeforeMask.output q τ) τ q μ ρ 2 := by
  have p := a.layer
  have hd := p.dp
  have hq := a.mask.block
  let C := MovingChoice.select τ (fun s => b s.card) (fun _ => gap (Fintype.card D))
    (fun _ => by unfold RowMotion.gap;positivity)
  have pos (s : Finset I) (u : s ∈ nonvoid I) : 1 ≤ s.card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp u).1)
  have hg : 0 ≤ g := by linarith only [r.trace2,r.cutoff]
  refine BoundedSample.padded (BoundedSample.three (b:=fun s => 2*b s.card) hq a.norm
    (fun s _ _ => MovingChoice.split C s) ?_ ?_) hq ((SixChoice.norm hq).trans a.norm)
    hg r.cost r.steps hr (by norm_num) fee a.norm pad
  · intro s w v
    have n := r.pos s.card
    exact ⟨by positivity,lower C r p (pos s w) v,r.limit _ (pos s w) v⟩
  intro s w v
  rcases (pos s w).eq_or_lt with j|j
  · rw [←j,pow_one,←BeforeMask.total]
    have e := a.first hc j.symm (r.pos _) (r.rank _ (pos s w) v) (C s)
    refine (mul_le_mul_of_nonneg_left (first_level hq (MovingChoice.split C s) a.norm e
      hd (by unfold budget;positivity) (by unfold HighRows.price;positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact (mul_le_mul_of_nonneg_left (scalar_limit le_rfl r.small J K c _)
      (by norm_num)).trans r.trace1
  have e := ShortCuts.many a v (r.pos _) (r.rank _ (pos s w) v) (C s) r.cutoff r.enough
    r.paired (fun _ => pair a r C hc) (no s j v)
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^s.card)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) v)
      r.cutoff.le).trans (by norm_num;exact r.trace2))
end Growth.ShortSamples
end

/- Growth project. Quantitative choice of the thresholds and costs for fixed orders.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SampleScales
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
open ShortSamples
open ShortRemainders (w)
open HighRows (price budget)
def columns (c : Window) := ⌈scale c.t 999990⌉₊

def exponent (k : ℕ) : ℝ := if k = 1 then -2000040 else if k = 2 then -1000050 else -70

def cut (c : Window) (k : ℕ) := scale c.t (exponent k)
def pair (c : Window) := scale c.t (-190)
def two (c : Window) := scale c.t (-60)
def fraction (c : Window) := scale c.t (-20)
def amount (c : Window) := scale c.t (-10)
def variance (c : Window) := scale c.t (-3000005)
def single (c : Window) (d : ℕ) := scale c.t 50/(d:ℝ)

theorem arity (c : Window) : 0 < columns c :=
  Nat.ceil_pos.mpr (scale_pos ..)

theorem size (p : Layer c d) (m : Fintype.card M = columns c) (a : Fintype.card I ≤ 63) :
    MeshCount.Size c d I M := by
  have v : (Fintype.card M:ℝ) ≤ 2*scale c.t 999990 := by rw [m];exact (RecordScale.ceil _ (by norm_num)).2
  have t : (Fintype.card I:ℝ) ≤ 63 := by exact_mod_cast a
  refine ⟨p,v.trans ((NumericalWindow.more p.sized.high (by norm_num)
    (by norm_num)).trans p.low),t.trans ?_,?_⟩
  · exact le_trans (by norm_num : (63:ℝ) ≤ 10^90)
      (NumericalWindow.large p.sized.high (by norm_num))
  refine (mul_le_mul t v (Nat.cast_nonneg _) (by norm_num)).trans ?_
  rw [←mul_assoc]
  exact NumericalWindow.more p.sized.high (by norm_num) (by norm_num)

theorem width (s : Sized c) (m : Fintype.card M = columns c) :
    0 ≤ w M ∧ w M ≤ scale c.t (-999989) ∧ w M ≤ 1 := by
  have v : scale c.t 999990 ≤ (Fintype.card M:ℝ) := by rw [m];exact Nat.le_ceil _
  have z := (scale_pos ..).trans_le v
  have a : w M ≤ scale c.t (-999989) := by
    rw [w,div_le_iff₀ z]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left v (scale_pos ..).le)
    rw [←scale_add]
    exact le_trans (by norm_num : (2:ℝ) ≤ 10^90) (NumericalWindow.large s.high (by norm_num))
  exact ⟨by unfold w;positivity,a,a.trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (NumericalWindow.positive c.time).le))⟩

theorem inputs (s : Sized c) (m : Fintype.card M = columns c)
    (lo : 1 ≤ k) (hi : k ≤ 3) :
    w M^k*(2*cut c k) ≤ variance c := by
  have a := width s m
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.1 a.2.1 k)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ cut c k from (scale_pos ..).le))).trans ?_
  rw [scale_mul,mul_left_comm,cut,←scale_add]
  apply NumericalWindow.more s.high (by norm_num)
  interval_cases k <;> norm_num [exponent]
end Growth.SampleScales
end
@[expose] public noncomputable section
namespace Growth.SampleScales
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
open ShortSamples
open ShortRemainders (w)
open HighRows (price budget)
theorem room (p : Layer c d) (a : (-2999999:ℝ) ≤ x) :
    1 ≤ (d:ℝ)*scale c.t x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.low (scale_pos ..).le)
  rw [←scale_add]
  exact one_scale (NumericalWindow.positive c.time).le (by linarith only [a])

theorem bounds (p : Layer c d) (m : Fintype.card M = columns c) :
    Bounds c M d (cut c) (pair c) (two c) (fraction c) (amount c) (variance c) := by
  have dp := p.dp
  have ht := (NumericalWindow.positive c.time).le
  have v : HighRows.price d ≤ scale c.t (-198) := by
    rw [HighRows.price,scale_neg]
    exact inv_anti₀ (scale_pos ..) (((scale_mono ht (by norm_num)).trans p.low).trans
      (le_self_pow₀ p.one (by decide)))
  have t : budget c/(d:ℝ) ≤ scale c.t (-198) := by
    rw [div_le_iff₀ dp,budget]
    refine (mul_le_mul_of_nonneg_left (rank_limit c) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    rw [←mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p.low (scale_pos ..).le)
    rw [←scale_add]
    exact NumericalWindow.more p.sized.high (by norm_num) (by norm_num)
  have s : scalar c d 0 + 2*cut c 1 ≤ pair c := by
    have u : cut c 1 ≤ scale c.t (-198) := scale_mono ht (by norm_num [exponent])
    refine le_trans ?_ (NumericalWindow.more p.sized.high
      (by norm_num : (24:ℝ) ≤ 10^90) (by norm_num : (-198:ℝ)+1 ≤ -190))
    rw [scalar,mul_div_assoc]
    linarith only [v,t,u]
  refine ⟨fun _ => scale_pos ..,?_,?_,(scale_pos ..).le,(scale_pos ..).le,
    scale_pos ..,room p (by norm_num),?_,NumericalWindow.more p.sized.high (by norm_num)
      (by norm_num),s,fun _ => inputs p.sized m,(width p.sized m).2.2,(scale_pos ..).le⟩
  · intro k lo hi
    rw [cut,←scale_add]
    apply one_scale ht
    interval_cases k <;> norm_num [exponent]
  · intro k lo hi
    have more : 1 ≤ (d:ℝ)*cut c k := by
      apply room p
      interval_cases k <;> norm_num [exponent]
    have nn : 0 ≤ cut c k := (scale_pos ..).le
    have step : (d:ℝ)^(k+1)*RowMotion.gap d ≤ cut c k := by
      rw [RowMotion.gap,←div_eq_mul_inv,div_le_iff₀ (pow_pos dp 20)]
      calc
        _ ≤ (d:ℝ)^19 := pow_le_pow_right₀ p.one (by omega)
        _ ≤ (d:ℝ)^19*((d:ℝ)*cut c k) := le_mul_of_one_le_right (by positivity) more
        _ = _ := by ring
    linarith only [step]
  · have a : pair c ≤ two c := scale_mono ht (by norm_num)
    have h : 66*two c ≤ amount c := NumericalWindow.more p.sized.high (by norm_num) (by norm_num)
    have q : 0 ≤ cut c 1 := (scale_pos ..).le
    unfold scalar at s ⊢
    linarith only [a,h,q,s]
end Growth.SampleScales
end
@[expose] public noncomputable section
namespace Growth.SampleScales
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
open ShortSamples
open ShortRemainders (w)
open HighRows (price budget)
theorem shrink (s : Sized c) (x : ℝ) (a : x ≤ 10^90) (y : ℝ) (b : y+1 ≤ 0) :
    x*scale c.t y ≤ 1 := by
  simpa [scale] using NumericalWindow.more s.high a b

theorem error (p : Layer c d) (m : Fintype.card M = columns c) :
    w M^4 ≤ variance c ∧ (w M)^3 * two c ≤ variance c ∧
    (d:ℝ)*variance c ≤ scale c.t (-4) := by
  have h := width p.sized m
  have ht := (NumericalWindow.positive c.time).le
  refine ⟨(pow_le_pow_left₀ h.1 h.2.1 4).trans ?_,
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2.1 3)
      (by exact (scale_pos ..).le : 0 ≤ two c)).trans ?_,
    (mul_le_mul_of_nonneg_right p.high (scale_pos ..).le).trans ?_⟩
  · rw [scale_mul]
    exact scale_mono ht (by norm_num)
  · rw [two,scale_mul,←scale_add]
    exact scale_mono ht (by norm_num)
  · rw [←scale_add]
    exact scale_mono ht (by norm_num)

theorem absorb (p : Layer c d) {x u : ℝ} (a : 0 ≤ x) (h : x ≤ 10^20)
    (v : u ≤ 3 * variance c) :
    x * amount c + Real.sqrt ((d:ℝ)*(x*u)) ≤ MeshTests.mass := by
  have ht := (NumericalWindow.positive c.time).le
  have q : x*amount c ≤ 1/10^7 := by
    rw [le_div_iff₀ (by norm_num),mul_comm _ ((10:ℝ)^7),←mul_assoc]
    exact shrink p.sized _ (by linarith only [h]) _ (by norm_num)
  have t : (d:ℝ)*variance c ≤ scale c.t (-4) := by
    refine (mul_le_mul_of_nonneg_right p.high (scale_pos ..).le).trans ?_
    rw [←scale_add]
    exact scale_mono ht (by norm_num)
  have z : Real.sqrt ((d:ℝ)*(x*u)) ≤ 1/10^7 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,one_pow,le_div_iff₀ (by norm_num)]
    calc
      _ ≤ (d:ℝ)*(x*(3*variance c))*((10:ℝ)^7)^2 := by gcongr
      _ = (3*x*((10:ℝ)^7)^2)*((d:ℝ)*variance c) := by ring
      _ ≤ (3*x*((10:ℝ)^7)^2)*scale c.t (-4) := by gcongr
      _ ≤ _ := shrink p.sized _ (by linarith only [h]) _ (by norm_num)
  unfold MeshTests.mass
  linarith only [q,z]

theorem charges (p : Layer c (Fintype.card D)) (m : Fintype.card M = columns c)
    (k : Fintype.card I ≤ 63) :
    ShortRemainders.cost M D (amount c) (two c) (variance c) ≤ MeshTests.mass ∧
    BoundedSample.cost I M D (amount c) (variance c) ≤ MeshTests.mass := by
  obtain ⟨x,y,_⟩ := error p m
  have h : 0 ≤ variance c := (scale_pos ..).le
  constructor
  · exact absorb p (by norm_num) (by norm_num) (by unfold ShortRemainders.limit;linarith only [x,y])
  refine absorb p (by positivity) ?_ (by linarith only [x,h])
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k).trans (by norm_num)
end Growth.SampleScales
end
@[expose] public noncomputable section
namespace Growth.SampleScales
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
open ShortSamples
open ShortRemainders (w)
open HighRows (price budget)
theorem pad (p : Layer c d) (t : k ≤ d) :
    (1+((d:ℝ)⁻¹)^2)^k ≤ 2 := by
  let v := ((d:ℝ)⁻¹)^2
  have a := p.dp
  have b : 0 ≤ v := sq_nonneg _
  have y : (k:ℝ)*v ≤ 1/2 := by
    have h : (2:ℝ) ≤ d := by linarith only [p.big]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) b).trans ?_
    unfold v
    field_simp
    linarith only [h]
  have u : v ≤ 1 := pow_le_one₀ (by positivity : 0 ≤ (d:ℝ)⁻¹) (inv_le_one_of_one_le₀ p.one)
  have w : (1:ℝ)/2 ≤ (1 + -v)^k :=
    le_trans (by linarith only [y]) (one_add_mul_le_pow (a := -v) (by linarith only [u]) k)
  have g : (1+v)^k*(1 + -v)^k ≤ 1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith only [u])) (by nlinarith [sq_nonneg v])
  have f := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (1+v)^k)
  change (1+v)^k ≤ 2
  linarith only [g,f]

theorem outputs (p : Layer c d) :
    (d:ℝ)^3*(4/(d:ℝ)/fraction c)^4 ≤ MeshTests.limit c d ∧
    (d:ℝ)*(4/(d:ℝ)/fraction c * (4/(d:ℝ)/fraction c)) ≤ single c d ∧
    (d:ℝ)*(pair c/cut c 3/fraction c * (4/(d:ℝ)/fraction c)) ≤ two c ∧
    single c d ≤ MeshTests.limit c d := by
  have g := p.dp
  have h := scale_pos c.t 20
  have r := scale_pos c.t (-70)
  rw [fraction,scale_neg,MeshTests.limit,single]
  refine ⟨?_,?_,?_,div_le_div_of_nonneg_right
    (scale_mono (NumericalWindow.positive c.time).le (by norm_num)) g.le⟩
  · have a := NumericalWindow.more p.sized.high (by norm_num : (256:ℝ) ≤ 10^90)
      (by norm_num : (20:ℝ)*↑(4:ℕ)+1 ≤ 100)
    rw [←scale_mul] at a
    rw [div_inv_eq_mul]
    field_simp
    linarith only [a]
  · have a := NumericalWindow.more p.sized.high (by norm_num : (16:ℝ) ≤ 10^90)
      (by norm_num : (20:ℝ)*↑(2:ℕ)+1 ≤ 50)
    rw [←scale_mul] at a
    rw [div_inv_eq_mul]
    field_simp
    linarith only [a]
  · have a := NumericalWindow.more p.sized.high (by norm_num : (4:ℝ) ≤ 10^90)
      (by norm_num : ((-190:ℝ)+20*↑(2:ℕ))+1 ≤ (-60)+(-70))
    rw [scale_add,←scale_mul,scale_add] at a
    have b : cut c 3 = scale c.t (-70) := by norm_num [cut,exponent]
    rw [b,pair,two,div_inv_eq_mul,div_inv_eq_mul]
    field_simp
    linarith only [a]
end Growth.SampleScales
end
@[expose] public noncomputable section
namespace Growth.SampleScales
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
open ShortSamples
open ShortRemainders (w)
open HighRows (price budget)
theorem five (a : 0 ≤ x) (b : x ≤ 1) : (1+x)^5-1 ≤ 31*x := by
  have z : ∀ n : ℕ, 1 ≤ n → x^n ≤ x := fun n w =>
    (pow_le_pow_of_le_one a b w).trans_eq (pow_one x)
  linarith only [z 2 (by decide),z 3 (by decide),z 4 (by decide),z 5 (by decide)]

theorem spare (p : Layer c d) (m : Fintype.card M = columns c) :
    (d:ℝ)*ProperCuts.charge (2/(Fintype.card M:ℝ))
      ((d:ℝ)^3*(4/(d:ℝ)/fraction c)^4) 5 ≤ MeshTests.mass^2 := by
  have t := width p.sized m
  have g := p.dp
  have u := outputs p
  have a : (d:ℝ)*w M^5 ≤ scale c.t (-4) := by
    have y := error p m
    exact le_trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one t.1 t.2.2 (by decide : 4 ≤ 5)).trans y.1) g.le) y.2.2
  have z : (d:ℝ)*(((1+w M)^5-1)*((d:ℝ)^3*(4/(d:ℝ)/fraction c)^4)) ≤
      31*scale c.t (-4) := by
    calc
      _ ≤ (d:ℝ)*(31*w M*(MeshTests.limit c d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (five t.1 t.2.2) u.1
          (by unfold fraction;have := scale_pos c.t (-20);positivity) (by have := t.1;positivity)) g.le
      _ = 31*(w M*scale c.t 100) := by rw [MeshTests.limit];field_simp
      _ ≤ 31*(scale c.t (-999989)*scale c.t 100) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t.2.1 (scale_pos ..).le) (by norm_num)
      _ ≤ _ := by
        rw [←scale_add]
        exact mul_le_mul_of_nonneg_left (scale_mono (NumericalWindow.positive c.time).le
          (by norm_num)) (by norm_num)
  have k := shrink p.sized ((10:ℝ)^16) (by norm_num) (-4) (by norm_num)
  rw [ProperCuts.charge,mul_add]
  unfold MeshTests.mass
  unfold w at z a
  linarith only [k,a,z]

theorem price4 (p : Layer c d) (i) (a : l+1 ≤ k) :
    4*(d:ℝ)*tolAt c i l ≤ tolAt c i k ∧ 2*Real.sqrt d * tolAt c i l ≤ tolAt c i k := by
  have t : 4*(d:ℝ) ≤ c.B :=
    (mul_le_mul_of_nonneg_right (by linarith only [p.big] : (4:ℝ) ≤ d)
      (Nat.cast_nonneg _)).trans (by rw [←sq];exact p.poly (by decide))
  have y : Real.sqrt (d:ℝ) ≤ d := by
    refine Real.sqrt_le_iff.mpr ⟨p.dp.le,?_⟩
    exact le_self_pow₀ p.one (by decide)
  have z := (mul_le_mul_of_nonneg_right t (ep c i l).le).trans
    ((ScalarPrices.next c i l).le.trans (monotone c i a))
  exact ⟨z,(mul_le_mul_of_nonneg_right
    (by linarith only [y,p.dp] : 2*Real.sqrt (d:ℝ) ≤ 4*d) (ep c i l).le).trans z⟩
end Growth.SampleScales
end

/- Growth project. Simultaneous sampling contradiction on three successive alphabets.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SampleConflict
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] {f g z : ℝ}
open RankStage ShortCuts Doubling
open SampleScales (fraction variance)
variable {M : Type} [Fintype M] {Z₁ : Finset (Rot E)} {P : Submodule ℝ E}
structure Frame (c : OrbitWindow.Window) (i h l : ℕ) (Y : Finset (Rot E))
    (d : OrthonormalBasis D ℝ E) (q : D → ℝ) (P : Submodule ℝ E) : Prop where
  test : Screen c i (l+4) Y d q
  mask : Mask d q P
  rank : finrank ℝ P ≤ thresholdRank c
  fixed : Fixed Y id P.starProjection (tolAt c i (level h+140))

theorem frame (u : Valid c i h Y J K) (late : l+7 ≤ level h+140)
    (w : Fintype.card D = finrank ℝ E) :
    ∃ (d : OrthonormalBasis D ℝ E) (q : D → ℝ) (P : Submodule ℝ E), Frame c i h l Y d q P := by
  have p : Layer c (Fintype.card D) := w.symm ▸ u.layer
  have e := expense p i (l+4)
  have v : (finrank ℝ E:ℝ) ≤ ((Fintype.card D^10:ℕ):ℝ) := by
    rw [←w,Nat.cast_pow]
    exact le_self_pow₀ p.one (by decide)
  have t : Geometry Y J K (thresholdRank c) (Fintype.card D^10)
      (tolAt c i (level h+160)) :=
    ⟨u.field,fun _ h => (u.linear _ h).1.eq,fun _ h => (u.linear _ h).2.eq,
      u.strict.1,u.layer.margin (by decide),le_trans (by linarith only [u.layer.big]) v,v⟩
  obtain ⟨P,_,s,hc⟩ := enlarge t (RankStage.bot (ep ..).le) (ep ..).le
    (e.2.1.trans (monotone c i (by omega)))
  obtain ⟨b,_,q,_,a⟩ := TwoFrames.common D w (le_refl P)
  refine ⟨b,q,P,⟨a.1,?_,?_,?_⟩,a,s.rank,fun U ha =>
    ((s.fixed U ha).trans e.2.2.1).trans (monotone c i late)⟩
  · rw [TwoFrames.rank a,w,sub_le_iff_le_add]
    have y := P.finrank_add_finrank_orthogonal
    exact_mod_cast (show finrank ℝ E ≤ thresholdRank c + finrank ℝ Pᗮ by
      have := s.rank;omega)
  · exact fun U ha => TwoFrames.almost a ((s.fixed U ha).trans e.2.2.1)
  exact TwoFrames.captured a hc (by positivity) (by unfold RankStage.radius;positivity)
    u.strict.1 (monotone c i (by omega)) (fun _ f _ g => (f _ g).trans e.1)

theorem test (u : Valid c i h Y J K) (w : Fintype.card D = finrank ℝ E)
    (m : Fintype.card M = SampleScales.columns c) (k : Fintype.card I ≤ 63) :
    SampleExit.Test I M D Y (thresholdRank c)
      (tolAt c i (level h+140)) (tolAt c i (level h+140))
      (MeshTests.limit c (Fintype.card D)) MeshTests.mass 2 (Fintype.card D:ℝ)⁻¹ := by
  have p := u.layer.dp
  have a := scale_pos c.t 100
  have t := MeshTests.test (SampleScales.size u.layer m k) w u.strict u.age u.spread
    (by unfold MeshTests.limit;positivity : 0 ≤ MeshTests.limit c (finrank ℝ E)) le_rfl
  rwa [←w] at t
end Growth.SampleConflict
end
@[expose] public noncomputable section
namespace Growth.SampleConflict
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] {f g z : ℝ}
open RankStage ShortCuts Doubling
open SampleScales (fraction variance)
variable {M : Type} [Fintype M] {Z₁ : Finset (Rot E)} {P : Submodule ℝ E}
variable [DecidableEq D] [Nonempty D] [DecidableEq M] [Nonempty M]

omit [DecidableEq M] [Nonempty M] in
theorem reject (a : Input c i h l X Y J K d q τ) (v : Frame c i h l Y d q P)
    (late : l+4 ≤ level h+140)
    (m : Fintype.card M = SampleScales.columns c) (n : normSq τ = 1)
    (b : Holds τ (RepeatedInput.slots ∅) (MeshTests.limit c (Fintype.card D))) :
    ¬ ShortRemainders.Covered M (BeforeMask.output q τ) τ q (Fintype.card D:ℝ)⁻¹ MeshTests.mass 2 := by
  have k := test a.valid (finrank_eq_card_basis d.toBasis).symm m a.bound
  have move := fun U hU => TensorMask.weaken (a.later U hU) (ep ..).le (monotone c i late)
  exact fun y => FixedOrder.output k v.mask v.rank v.fixed move n b (SpectralSample.masked v.mask y)

omit [Fintype I] [DecidableEq I] in
theorem triple (u : Valid c i h Y J K) (w : Fintype.card D = finrank ℝ E)
    (m : Fintype.card M = SampleScales.columns c) (late : l+1 ≤ level h+140)
    (v : s.card = 2) (z : ℝ) :
    FixedOrder.Excluded s D Y (4/(Fintype.card D:ℝ)/fraction c) z (tolAt c i l) := by
  have a := test u w m (by simp : Fintype.card (Fin 5) ≤ 63)
  have p : Layer c (Fintype.card D) := w.symm ▸ u.layer
  have e := p.dp
  have t := ep c i l
  have g := scale_pos c.t (-20)
  have x := SixExit.weaken (A:=Fin 5) rfl a (le_refl 0) (ep ..).le
    (by positivity) (SampleScales.price4 p i late).1
    (by unfold SampleScales.fraction;positivity) (SampleScales.outputs p).1
  exact FixedOrder.by_three s v x (by unfold SampleScales.fraction;positivity)
    (by unfold MeshTests.mass;norm_num) (by norm_num) (SampleScales.spare p m)
    (SampleScales.pad p (by exact_mod_cast (by linarith only [p.big] : (5:ℝ) ≤ Fintype.card D)))
end Growth.SampleConflict
end
@[expose] public noncomputable section
namespace Growth.SampleConflict
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] {f g z : ℝ}
open RankStage ShortCuts Doubling
open SampleScales (fraction variance)
variable {M : Type} [Fintype M] {Z₁ : Finset (Rot E)} {P : Submodule ℝ E}
variable [DecidableEq D] [Nonempty D] [DecidableEq M] [Nonempty M]

theorem second (u : Valid c i h Z₁ J K) (f : Follows c i h Y Z₁)
    (w : Fintype.card D = finrank ℝ E) (m : Fintype.card M = SampleScales.columns c)
    (low : level h+101 ≤ l) (late : l+9 ≤ level h+140) :
    LabelCut.Forbidden (Fin 5) D Y (SampleScales.single c (Fintype.card D))
      (SampleScales.two c) (tolAt c i l) := by
  intro b T n one pairs move
  obtain ⟨d,q,P,v⟩ := frame u (by omega : l+7 ≤ level h+140) w
  have g := TwoFrames.orthogonal d b 1
  have e := SampleExit.across b g
  let W := ChangeFrame.turn (TwoFrames.mixed d b 1) T
  have z : normSq W = 1 := (ChangeFrame.unit g T).trans n
  have bound : Fintype.card (Fin 5) ≤ 63 := by simp
  have a : Input c i h l Y Z₁ J K d q W :=
    ⟨u,f,low,by omega,v.test,bound,z.le,
      fun R j => ChangeFrame.move g (TwoFrames.conjugate b d R) (move R j)⟩
  have p := a.layer
  have b₀ := (RemoveSpace.cuts g e one) (RepeatedInput.slots ∅) (by rw [RepeatedInput.counted];simp)
  apply reject a v (by omega) m z (CutSlots.weaker b₀ (SampleScales.outputs p).2.2.2)
  exact ShortSamples.six a (SampleScales.bounds p m) (Fintype.card_fin 5)
    (RemoveSpace.cuts g e pairs) (fun _ h' => triple u w m late h' _)
    (by unfold MeshTests.mass;norm_num) (SampleScales.charges p m bound).1
    (SampleScales.pad p (by exact_mod_cast (by linarith only [p.big] : (5:ℝ) ≤ Fintype.card D)))
end Growth.SampleConflict
end
@[expose] public noncomputable section
namespace Growth.SampleConflict
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] {f g z : ℝ}
open RankStage ShortCuts Doubling
open SampleScales (fraction variance)
variable {M : Type} [Fintype M] {Z₁ : Finset (Rot E)} {P : Submodule ℝ E}
variable [DecidableEq D] [Nonempty D] [DecidableEq M] [Nonempty M]

theorem first (a : Input c i h l X Y J K d q τ) (v : Frame c i h l Y d q P)
    (u : Valid c i h Z₁ J K) (f : Follows c i h Y Z₁)
    (m : Fintype.card M = SampleScales.columns c)
    (late : l+18 ≤ level h+140)
    (n : normSq τ = 1) (hc : FixedOrder.SmallAxes d J K τ 0)
    (b : Holds τ (RepeatedInput.slots ∅) (MeshTests.limit c (Fintype.card D))) : False := by
  have w := (finrank_eq_card_basis d.toBasis).symm
  have p := a.layer
  have k : Fintype.card I ≤ Fintype.card D := by
    exact a.bound.trans (by exact_mod_cast (by linarith only [p.big] : (63:ℝ) ≤ Fintype.card D))
  apply reject a v (by omega) m n b
  refine ShortSamples.bounded a (SampleScales.bounds p m) hc ?_
    (by unfold MeshTests.mass;norm_num) (SampleScales.charges p m a.bound).2 (SampleScales.pad p k)
  intro s lo hi
  by_cases two : s.card = 2
  · exact triple a.valid w m (by omega) two _
  have three : s.card = 3 := by omega
  rw [three]
  have t := a.start
  have y := second u f w m (by omega : level h+101 ≤ l+9) late
  have z := SampleScales.outputs p
  have e := scale_pos c.t (-20)
  have g := scale_pos c.t (-190)
  have r : 0 < SampleScales.cut c 3 := scale_pos ..
  exact FixedOrder.by_four s three y (by unfold SampleScales.fraction;positivity)
    (by unfold SampleScales.pair SampleScales.fraction;positivity) (ep ..).le z.2.1 z.2.2.1
    (SampleScales.price4 p i le_rfl).2
end Growth.SampleConflict
end
@[expose] public noncomputable section
namespace Growth.SampleConflict
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] {f g z : ℝ}
open RankStage ShortCuts Doubling
open SampleScales (fraction variance)
variable {M : Type} [Fintype M] {Z₁ : Finset (Rot E)} {P : Submodule ℝ E}
def flat (n : ℕ) := 10/Real.sqrt n
def reduced (n : ℕ) := 4096/Real.sqrt n

theorem plan (p : Layer c n) (b : k ≤ 252) :
    OutputProjection.Plan n 0 k 600 (flat n) (reduced n) := by
  have g := p.dp
  have h : (k:ℝ) ≤ 252 := by exact_mod_cast b
  refine ⟨p.pos,?_,?_,by linarith only [h],by unfold flat;positivity,by simp,?_⟩
  · refine Real.le_sqrt (by positivity) g.le |>.mpr ?_
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h
      (by norm_num : (0:ℝ) ≤ 2)) 2).trans ?_
    linarith only [p.big]
  · rw [Nat.cast_zero]
    linarith only [p.big,h]
  have t := Real.sqrt_pos_of_pos g
  rw [flat,reduced,mul_div_cancel₀ _ t.ne',mul_div_cancel₀ _ t.ne']
  norm_num

theorem limit (p : Layer c n) : (reduced n)^2 ≤ MeshTests.limit c n := by
  rw [reduced,div_pow,Real.sq_sqrt p.dp.le,MeshTests.limit]
  exact div_le_div_of_nonneg_right (le_trans (by norm_num : (4096:ℝ)^2 ≤ 10^90)
    (NumericalWindow.large p.sized.high (by norm_num))) p.dp.le
end Growth.SampleConflict
end
@[expose] public noncomputable section
namespace Growth.SampleConflict
open BGT.Gap BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Module Submodule MovingLetters
open OrbitWindow LabelCaps LogCosts FieldWindow ScalarPrices TensorWindows
open LayerCosts (Layer)
open SlotAction TwoFrames SampleWords SpectralMotion SpectralList FreezeList
open LinkRotation CutSlots
open scoped Pointwise Classical RealInnerProductSpace
set_option maxHeartbeats 990000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {E W : Type} {I L D A Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fintype I] [Fintype L] [Fintype D] [Fintype A] [Fintype Ω]
  [DecidableEq I]
  {d : OrthonormalBasis D ℝ E}
  {ε δ η ζ x y : ℝ} {Z Z₀ : Rot E}
  {c : OrbitWindow.Window} {n k i h l m : ℕ}
  {X Y Y₀ : Finset (Rot E)} {J K : E →L[ℝ] E}
  {T : (Ω → D) → ℝ}
open TrackedBlocks SlotSpectrum MovingChoice SpectralFactors FreezeHigh BeforeMask
open TraceSelection TensorMask Join
open RowMotion (gap)
variable {τ : (Option I → D) → ℝ} {s : Finset I} {q : D → ℝ}
  [FiniteDimensional ℝ E] {f g z : ℝ}
open RankStage ShortCuts Doubling
open SampleScales (fraction variance)
variable {M : Type} [Fintype M] {Z₁ : Finset (Rot E)} {P : Submodule ℝ E}
open TensorCoordinates
variable [DecidableEq D] [Nonempty D] [FiniteDimensional ℝ W]

theorem bound (b : OrthonormalBasis D ℝ E) (a : OrthonormalBasis (I → D) ℝ W)
    (u : Valid c i h X J K) (v : Valid c i h Y J K) (z : Valid c i h Z₁ J K)
    (f : Follows c i h X Y) (g : Follows c i h Y Z₁) (k : Fintype.card I ≤ 63) :
    Bound b a X J K (flat (finrank ℝ E)) (tolAt c i (level h+121)) := by
  intro T t n j move
  by_contra! bad
  have count : Fintype.card (I × UnitIndex J K) ≤ 252 := by
    rw [Fintype.card_prod]
    have c₀ : Fintype.card (UnitIndex J K) ≤ 4 := by
      change Fintype.card (Fin (finrank ℝ (pairSpace J K))) ≤ 4
      rw [Fintype.card_fin]
      exact pair_dim J K
    exact Nat.mul_le_mul k c₀
  obtain ⟨V,r,x,y,_,cost⟩ := OutputProjection.prepare b a u.field (plan u.layer count)
    (by simp : finrank ℝ (⊥ : Submodule ℝ E) ≤ 0) t bad n j
  have e := (finrank_eq_card_basis b.toBasis).symm
  obtain ⟨d,q,P,k₀⟩ := frame v (by omega : level h+122+7 ≤ level h+140) e
  have m : normSq (data b a d V) = 1 := by rw [TensorCoordinates.norm,r,one_pow]
  have in₀ : Input c i h (level h+122) X Y J K d q (data b a d V) := by
    refine ⟨v,f,by omega,by omega,k₀.test,k,m.le,?_⟩
    intro U mem
    have w := cost U 0 _ (u.linear U mem).1.eq (u.linear U mem).2.eq
      (by simp [commError]) (move U mem)
    rw [mul_zero,add_zero] at w
    exact TensorCoordinates.shift b a d _ (w.trans (ScalarPrices.step c i (by norm_num) le_rfl))
  let M := Fin (SampleScales.columns c)
  have : Nonempty M := Fintype.card_pos_iff.mp ((Fintype.card_fin _).symm ▸ SampleScales.arity c)
  apply SampleConflict.first in₀ k₀ z g (Fintype.card_fin _) (by omega) m
    (harmonic b a d y le_rfl)
  refine CutSlots.weaker (TensorCoordinates.first b a d x) ?_
  rw [e]
  exact limit u.layer
end Growth.SampleConflict
end
