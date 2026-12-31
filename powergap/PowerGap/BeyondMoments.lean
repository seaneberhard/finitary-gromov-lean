/- Growth project. The short commutator estimates at precision ten to the negative fifty-fifth.
   Apache-2.0. -/
module
public import PowerGap.BeyondBias
public import PowerGap.UniformTests
public import PowerGap.UniformConclusion
public import PowerGap.BeyondDetection

@[expose] public noncomputable section
namespace Growth.ShortSpins
open BGT.Gap.Power.Rotations
open Sketch Finset Module Real ContinuousLinearMap InnerProductSpace
open scoped Pointwise RealInnerProductSpace commutatorElement
set_option maxHeartbeats 650000
theorem budget {r d : ℝ} (rank : 10^70*(r+1) ≤ d) (rp : 0 ≤ r)
    (dim : (10:ℝ)^140 ≤ d) :
    2*(4*((2:ℕ)*(1024*((2:ℕ):ℝ)^2*
       (Pace.Sketch.squareRank r d+(1:ℝ)⁻¹)*d⁻¹))) ≤ 1/10^120 := by
  have dp : 0 < d := lt_of_lt_of_le (by norm_num) dim
  have w := pow_le_pow_left₀ (by positivity) rank 2
  rw [Pace.Sketch.squareRank,inv_one]
  field_simp
  norm_num
  rw [mul_pow,← pow_mul] at w
  have b := mul_le_mul_of_nonneg_right dim dp.le
  rw [← sq] at b
  norm_num at w b
  linarith only [w,b,sq_nonneg (r+1),dp]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {t : ℕ}
  {Q : Submodule ℝ E} {J K M N : E →L[ℝ] E} {law : Law E}
  {X U : Rot E}

theorem short_mean (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : Pace.Sketch.MomentLaw law t Q J K) (s : ScalarList J K)
    (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1)
    (small : 37 ≤ Pace.Sketch.momentOrder t (finrank ℝ E))
    (rank : 10^70*(dR Q+1) ≤ dR E) (size : (10:ℝ)^140 ≤ dR E) :
    law.mean (sumErrors 2 (units4 J K) M N) ≤ 1/10^120 := by
  have fit : (1:ℝ)^2 ≤ dR E := le_trans (by norm_num) size
  exact le_trans (Pace.Sketch.fast_expectation (L:=2) big dim a s x z small le_rfl fit)
    (budget rank (dR_nonneg Q) size)

theorem short_atom (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : Pace.Sketch.MomentLaw law t Q J K) (rev : Reversible law)
    (s : ScalarList J K) (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1)
    (small : 37 ≤ Pace.Sketch.momentOrder t (finrank ℝ E))
    (rank : 10^70*(dR Q+1) ≤ dR E) (size : (10:ℝ)^140 ≤ dR E) :
    ∃ w ∈ law.atoms, GoodTrace 2 (1/(2*10^55)) (units4 J K) M N w.2 ∧
      GoodTrace 2 (1/(2*10^55)) (units4 J K) N M w.2⁻¹ := by
  have q : law.mean (bothErrors 2 (units4 J K) M N) ≤ 1/10^120 + 1/10^120 := by
    unfold bothErrors
    rw [Law.mean_add,rev]
    exact add_le_add (short_mean big dim a s x z small rank size)
      (short_mean big dim a s z x small rank size)
  obtain ⟨w,m,b⟩ := atom_witness q
  unfold bothErrors at b
  refine ⟨w,m,good_of_square (by norm_num) ?_,good_of_square (by norm_num) ?_⟩
  · norm_num
    linarith only [b,sumErrors_nonneg 2 (units4 J K) N M w.2⁻¹]
  · norm_num
    linarith only [b,sumErrors_nonneg 2 (units4 J K) M N w.2]

theorem two_columns (s : ScalarList J K) (x : Commute J (op X)) (u : Commute J (op U))
    (l : GoodTrace 2 (1/(2*10^55)) (units4 J K) (op X) (adjoint (op X)) U)
    (r : GoodTrace 2 (1/(2*10^55)) (units4 J K) (adjoint (op X)) (op X) U⁻¹) :
    SquaresBias 2 (1/10^55) J X ⁅X,U⁆ := by
  have j := (field_skew s).1
  have z := commute_adj x j
  have f := l.meets s x (commute_spun u j z)
  have g := reversed_equations s x z u r
  rw [show (2:ℝ)*(1/(2*10^55)) = 1/10^55 by norm_num] at f g
  exact commutator_step s u le_rfl (by norm_num) f g
end Growth.ShortSpins
end
@[expose] public noncomputable section
namespace Growth.TwoColumns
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
def signal (J : E →L[ℝ] E) (A : Λ →* Rot E) (x : Λ) := bias J (A x)

structure Process (L : Λ → ℕ) (A : Λ →* Rot E) (law : Law E)
    (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (a : ℕ) : Prop where
  length : Length L
  units : ScalarList J K
  central : ∀ z, Commute J (op (A z))
  short : ∀ w ∈ law.atoms, ∃ y, L y ≤ 2 ∧ A y = w.2
  rev : Reversible law
  moments : Pace.Sketch.MomentLaw law a Q J K
  huge : 6000001 ≤ a
  dim : finrank ℝ E ≤ a^3000001
  order : 37 ≤ Pace.Sketch.momentOrder a (finrank ℝ E)
  rank : 10^70*(dR Q+1) ≤ dR E
  size : (10:ℝ)^140 ≤ dR E

theorem letter (p : Length L) {x y : Λ} (hy : L y ≤ 2) :
    L ⁅x,y⁆ ≤ 2*L x+4 := by
  rw [commutatorElement_def]
  linarith only [p.mul (x*y*x⁻¹) y⁻¹,p.mul (x*y) x⁻¹,p.mul x y,p.inv x,p.inv y,hy]

variable [Nontrivial E]

theorem Process.spin (a : Process L A law Q J K baseLen) (z : Λ) :
    ∃ y, L y ≤ 2*L z+4 ∧ SquaresBias 2 (1/10^55) J (A z) (A y) := by
  have x := norm_op (A z)
  have u : ‖adjoint (op (A z))‖ ≤ 1 := by rw [adj_op_inv];exact norm_op _
  obtain ⟨w,p,c,b⟩ := ShortSpins.short_atom a.huge a.dim a.moments a.rev a.units x u
    a.order a.rank a.size
  obtain ⟨y,l,h⟩ := a.short _ p
  rw [←h] at c b
  refine ⟨⁅z,y⁆,letter a.length l,?_⟩
  rw [map_commutatorElement]
  exact ShortSpins.two_columns a.units (a.central z) (a.central y) c b

theorem Process.step (a : Process L A law Q J K baseLen) (m : ℕ) :
    Next L (signal J A) m := by
  intro z _ _
  obtain ⟨y,l,h⟩ := a.spin z
  exact ⟨y,l,h.lower,h.upper⟩
end Growth.TwoColumns
end
@[expose] public noncomputable section
namespace Growth.TwoColumns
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
variable [Nontrivial E]

theorem portion (g : High P) : 1-tau P.starProjection ≤ LightBands.cost/4 := by
  have p : 0 < dR E := dR_pos
  apply le_of_mul_le_mul_right _ p
  rw [tau_eq,sub_mul,one_mul,mul_comm (dR E)⁻¹,mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  exact g

theorem mass (g : High P) : 1/2 ≤ tau P.starProjection := by
  have h := portion g
  unfold LightBands.cost at h
  linarith only [h]

theorem missing (g : High P) (V : Rot E) :
    |tau (op V)-tau (P.starProjection*op V)| ≤ 1/10^12 := by
  have a : ‖frame Pᗮ.starProjection‖ ≤ 1/10^12 := by
    have l := portion g
    unfold LightBands.cost at l
    have h : ‖frame Pᗮ.starProjection‖^2 = 1-tau P.starProjection := by
      rw [frame_square,proj_adj,proj_sq,axis_orthogonal_op,map_sub,tau_one]
    nlinarith only [h,l]
  have b := norm_inner_le_norm (𝕜:=ℝ) (frame Pᗮ.starProjection) (frame (op V))
  rw [Real.norm_eq_abs,frame_inner,proj_adj,axis_orthogonal_op,sub_mul,one_mul,
    map_sub,frame_unit,mul_one] at b
  exact b.trans (by rwa [axis_orthogonal_op] at a)

theorem push (a : Process L A law Q J K baseLen) (g : High P)
    (x : 1/20000 ≤ signal J A z) (y : signal J A z ≤ 1/100) :
    ∃ u, L u ≤ 2*L z+4 ∧ signal J A u ≤ 1/50 ∧ signal J A (u^2) ≤ 3/50 ∧
      1/10^10 ≤ |score P A u| := by
  obtain ⟨u,l,h⟩ := a.spin z
  have e := h.second y
  refine ⟨u,l,e.1.trans (by norm_num),?_,?_⟩
  · unfold signal BGT.Gap.Power.Rotations.Sketch.bias
    rw [map_pow,map_pow]
    exact e.2.trans (by norm_num)
  have i := (abs_le.mp (missing g (A u))).2
  unfold signal at x
  unfold score mark
  apply le_trans _ (le_abs_self _)
  linarith only [i,h.real,pow_le_pow_left₀ (by norm_num) x 2]

def Apart (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E)
    (J : E →L[ℝ] E) (m : ℕ) :=
  ∀ z, L z ≤ m → π z ≠ 1 → 1/10^44 < 1-(signal J A z)^2

theorem gap (g : High P) (h : Apart L π A J (2*large n t)) :
    Gap L π A P (signal J A) n t := by
  have v (z : Λ) : |tau (op (A z))| ≤ signal J A z :=
    Complex.abs_re_le_norm (ctau J (op (A z)))
  refine ⟨fun z _ => v z,?_,?_⟩
  · intro z _
    have a := abs_le.mp (missing g (A z))
    have d := abs_le.mp (v z)
    unfold score mark
    exact abs_le.mpr ⟨by linarith only [a,d],by linarith only [a,d]⟩
  intro z l ne
  nlinarith only [h z l ne,sq_nonneg (1-signal J A z)]
end Growth.TwoColumns
end
@[expose] public noncomputable section
namespace Growth.TwoColumns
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
def Gain (law : Law E) (P : Submodule ℝ E) (J : E →L[ℝ] E) (t : ℝ) (X : Rot E) :=
  TwoTraces J X → scale t (-1000000) ≤ |mark P X| →
    ∃ w ∈ law.atoms, Low ⁅X,w.2⁆ t 445000 ∧ |mark P X|^2/2 ≤ |mark P ⁅X,w.2⁆|

variable [Nontrivial E]

theorem effects (a : Process L A law Q J K baseLen) (g : High P)
    (spread : ∀ z, L z ≤ 2*room n t → Gain law P J t (A z)) :
    Effects L A P (signal J A) n t := by
  refine ⟨a.step _,fun z _ => push a g,?_⟩
  intro z l x y h
  have u : TwoTraces J (A z) := by
    unfold signal BGT.Gap.Power.Rotations.Sketch.bias at y
    rw [map_pow,map_pow] at y
    exact ⟨le_trans x (by norm_num),le_trans y (by norm_num)⟩
  obtain ⟨w,p,lit,b⟩ := spread z l u h
  obtain ⟨v,len,e⟩ := a.short _ p
  refine ⟨⁅z,v⁆,letter a.length len,?_⟩
  unfold Light score
  rw [map_commutatorElement,e]
  exact ⟨lit,b⟩
end Growth.TwoColumns
end


/- Growth project. The cosine bands of a commutator tested on both orders.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.PulseMass
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front.Moving
open Finset Module Real
open scoped Pointwise RealInnerProductSpace
set_option maxHeartbeats 1250000
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}
variable {r : ℕ}
theorem lost {x d : ℝ} (s : 10^70 ≤ t) (p : 0 < N) (q : 0 < k)
    (md : m = k*t^3) (dp : 0 ≤ d) (cp : 0 ≤ c)
    (a : (t:ℝ)^10*c ≤ N) (b : (N:ℝ)*k*x ≤ 256*m*(d*c)) :
    x ≤ 1/10^60*d := by
  have h : 256*(10:ℝ)^60 ≤ t := by exact_mod_cast (le_trans (by decide) s : 256*10^60 ≤ t)
  have l : 256*(10:ℝ)^60*(t:ℝ)^3 ≤ (t:ℝ)^10 := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^3)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith only [h]) (by decide)
  have z := (mul_le_mul_of_nonneg_right l cp).trans a
  rw [md,Nat.cast_mul,Nat.cast_pow] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N*(k:ℝ) by positivity)
  linarith only [b,mul_le_mul_of_nonneg_left z (show 0 ≤ (k:ℝ)*d by positivity)]
end Growth.PulseMass
end
@[expose] public noncomputable section
namespace Growth.PulseMass
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front.Moving
open Finset Module Real
open scoped Pointwise RealInnerProductSpace
set_option maxHeartbeats 1250000
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}
variable {r : ℕ}
theorem light [Nontrivial E] {d : ℕ} (s : 10^70 ≤ t)
    (w : WaveGrid N m (t^2) (t^d) ρ) (md : m = t^d*t^3) (Y : Rot E)
    (l : t^d ≤ finrank ℝ E)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c) (room : (t:ℝ)^20*c ≤ N)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N Y (ρ*phase N i)‖ ≤ 1/40))
    (b : 256*dR E ≤ (↑(t^d:ℕ):ℝ)*r) :
    ((bandLoss (angleBand Y) r).card:ℝ) ≤ 1/10^60*dR E := by
  have cp : 0 ≤ c := (sum_nonneg (fun i h => (g i h).1)).trans fee
  have z := grid_fees (le_trans (by decide) s) cp room
  exact lost s w.size w.pos md dR_pos.le
    (sum_nonneg fun i _ => (wave_bounds w Y i).1)
    ((mul_le_mul_of_nonneg_left (w.fees Y A fee g) (by positivity)).trans z)
    (peak_mass w Y l b)
end Growth.PulseMass
end
@[expose] public noncomputable section
namespace Growth.PulseMass
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front.Moving
open Finset Module Real
open scoped Pointwise RealInnerProductSpace
set_option maxHeartbeats 1250000
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}
variable {r : ℕ}
theorem from_grid [Nontrivial E] (g : 10^70 ≤ t) (h₀ : k+8 ≤ t)
    (l : t^k ≤ finrank ℝ E)
    (s : ScalarList J K) (u : Commute J (op U)) (x : TwoTraces J X)
    (pay : (t:ℝ)^20*c ≤ (↑(t^(k+6):ℕ):ℝ))
    (ch : Charge (t^(k+6)) c (ordered (t^(k+6)) (startGrid J X U) (endGrid J X U)))
    (cost : 256*dR E ≤ (↑(t^k:ℕ):ℝ)*r) :
    ((bandLoss (angleBand ⁅X,U⁆) r).card:ℝ) ≤ 1/10^60*dR E := by
  have big : 6000001 ≤ t := le_trans (by decide) g
  have p : 12 ≤ t^(k+6) := (le_trans (by decide) big).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨ρ,a,b,e,z,d⟩ := return_scale big h₀ 1 (by decide)
  rw [Nat.cast_one,div_one] at d
  have w : WaveGrid (t^(k+6)) (t^(k+3)) (t^2) (t^k) ρ :=
    ⟨by positivity,Nat.pow_le_pow_right (by omega) (by omega),a,b,e,d⟩
  obtain ⟨A,f,o⟩ := ch
  refine light g w (pow_add _ _ _) _ l A f pay ?_ cost
  intro i hi
  obtain ⟨y,r⟩ := grid_mixed s u x
  exact ⟨(o i hi).1,fun v => good_signal p (start_bound s _ _) (end_bound s _ _)
    y r (start_row _ _ _) a b z (phase_norm w.size _) ((o i hi).2 v)⟩
end Growth.PulseMass
end
@[expose] public noncomputable section
namespace Growth.PulseMass
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front.Moving
open Finset Module Real
open scoped Pointwise RealInnerProductSpace
set_option maxHeartbeats 1250000
open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}

open scoped commutatorElement
variable {J K R : E →L[ℝ] E} {U : Rot E} {η : ℝ}
variable {r : ℕ}
theorem price (g : 10^70 ≤ t) (p : 0 ≤ ε) (e : (t:ℝ)^27*ε ≤ 1) (N : ℕ) :
    (t:ℝ)^20*(144*arcDebit (t^2) N ε) ≤ N := by
  have a : (921600000000:ℝ) ≤ t := by exact_mod_cast (le_trans (by decide) g : 921600000000 ≤ t)
  have b : (↑(t^2:ℕ):ℝ)+1 ≤ 2*(t:ℝ)^2 := by
    rw [Nat.cast_pow]
    linarith only [one_le_pow₀ (show (1:ℝ) ≤ t by linarith only [a]) (n := 2)]
  have r : (144*4*2*100000000:ℝ)*(t:ℝ)^20*((↑(t^2:ℕ):ℝ)+1)^3 ≤ (t:ℝ)^27 := by
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 3)
      (show (0:ℝ) ≤ (144*4*2*100000000:ℝ)*(t:ℝ)^20 by positivity)
    refine u.trans ?_
    linarith only [mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ (t:ℝ)^26 by positivity)]
  rw [arcDebit,firstRate,tol]
  linarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right r p).trans e)
    (Nat.cast_nonneg (α := ℝ) N)]

theorem paid [Nontrivial E] (g : 10^70 ≤ t) (h₀ : k+8 ≤ t)
    (l : t^k ≤ finrank ℝ E) (s : ScalarList J K)
    (x : Commute J (op X)) (u : Commute J (op U)) (a : TwoTraces J X)
    (b : ‖R‖ ≤ 1) (f : Thin (1-R) ε) (p : 0 ≤ ε) (e : (t:ℝ)^27*ε ≤ 1)
    (v : GoodTrace (t^(k+6)) η (screen R (units4 J K)) (op X) (adjoint (op X)) U)
    (w : GoodTrace (t^(k+6)) η (screen R (units4 J K)) (adjoint (op X)) (op X) U⁻¹)
    (z : η ≤ tol)
    (cost : 256*dR E ≤ (↑(t^k:ℕ):ℝ)*r) :
    ((bandLoss (angleBand ⁅X,U⁆) r).card:ℝ) ≤ 1/10^60*dR E := by
  have i : ‖adjoint (op X)‖ ≤ 1 := by rw [adj_op_inv];exact norm_op _
  have y := commute_adj x (scalar_skew (scalar_cases s).1)
  exact from_grid g h₀ l s u a (price g p e _)
    (orders_cost (wave_room (by omega)) b f p s (norm_op _) i x y u v w z) cost
end Growth.PulseMass
end

/- Growth project. A single atom attains the gain and both trace inequalities.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FourthError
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
open TwoColumns ShortSpins
variable {W : Fin 4 → E →L[ℝ] E} {R : E →L[ℝ] E} {ε : ℝ}
  {φ : Rot E → ℝ} {l : ℕ}
theorem inequality (ht : 1000000000000 ≤ t) (lo : scale t (-1000000) ≤ a)
    (hi : a ≤ 1) (u : a ≤ b+scale t (-3000000))
    (v : b^2 ≤ x+scale t (-3000000)) (pay : y ≤ scale t (-3000000)) :
    a^2/2 ≤ x-y := by
  have p := positive ht
  have e := scale_mono p.le (by norm_num : (-3000000:ℝ) ≤ -1000000)
  have s := pow_le_pow_left₀ (show 0 ≤ a-scale t (-3000000) by
    linarith only [e,lo]) (by linarith only [u] : a-scale t (-3000000) ≤ b) 2
  have q := pow_le_pow_left₀ (scale_pos ..).le lo 2
  rw [scale_mul] at q
  have c := strong ht (by norm_num : (8:ℝ) ≤ 10^90)
    (by norm_num : (-3000000:ℝ)+1 ≤ -1000000*(2:ℕ))
  linarith only [s,q,v,pay,c,mul_le_mul_of_nonneg_right hi (scale_pos t (-3000000)).le,
    sq_nonneg (scale t (-3000000))]

variable [Nontrivial E]

theorem choice (ht : 1000000000000 ≤ t)
    (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ scale t (-3000000))
    (x : scale t (-1000000) ≤ |mark P X|)
    (p : ∀ U, 0 ≤ φ U) (a : (symLaw μ).mean φ ≤ scale t (-3000000)) :
    ∃ i ∈ (symLaw μ).atoms, φ i.2 ≤ 1 ∧ |mark P X|^2/2 ≤ |mark P ⁅X,i.2⁆| := by
  have bound (Y : Rot E) : |mark P Y| ≤ 1 := by
    simpa only [strength,pow_one,mark] using (strength_unit P Y 1).2
  have v := inequality ht x (bound X) (comm_center h X) (comm_square h X) a
  let f := fun U : Rot E => mark P ⁅X,U⁆
  obtain ⟨i,u,b⟩ := max_mark (symLaw μ) (fun V => f V-φ V)
  have d : (symLaw μ).mean (fun V => f V-φ V) = (symLaw μ).mean f-(symLaw μ).mean φ := by
    simp only [Law.mean,smul_sub,sum_sub_distrib]
  rw [d] at b
  have r := v.trans b
  have g : f i.2 ≤ 1 := (le_abs_self _).trans (bound _)
  exact ⟨i,u,by linarith only [g,r,sq_nonneg |mark P X|],
    (r.trans (sub_le_self _ (p _))).trans (le_abs_self _)⟩
end Growth.FourthError
end
@[expose] public noncomputable section
namespace Growth.FourthError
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
open TwoColumns ShortSpins
variable {W : Fin 4 → E →L[ℝ] E} {R : E →L[ℝ] E} {ε : ℝ}
  {φ : Rot E → ℝ} {l : ℕ}
def penalty (l : ℕ) (W : Fin 4 → E →L[ℝ] E) (X : Rot E) (U : Rot E) :=
  10^18*(l:ℝ)*bothErrors l W (op X) (adjoint (op X)) U

theorem penalty_pos (l : ℕ) (W : Fin 4 → E →L[ℝ] E) (X U : Rot E) :
    0 ≤ penalty l W X U := by
  apply mul_nonneg (by positivity)
  exact add_nonneg (sumErrors_nonneg ..) (sumErrors_nonneg ..)

theorem read (p : penalty l W X U ≤ 1) :
    GoodTrace l (1/10^9) W (op X) (adjoint (op X)) U ∧
    GoodTrace l (1/10^9) W (adjoint (op X)) (op X) U⁻¹ := by
  unfold penalty bothErrors at p
  constructor <;> apply good_of_square (by norm_num)
  · linarith only [p,mul_nonneg (Nat.cast_nonneg (α:=ℝ) l)
      (sumErrors_nonneg l W (adjoint (op X)) (op X) U⁻¹)]
  · linarith only [p,mul_nonneg (Nat.cast_nonneg (α:=ℝ) l)
      (sumErrors_nonneg l W (op X) (adjoint (op X)) U)]

theorem price (s : Size t d) (u : (l:ℝ) ≤ scale t 450000) :
    (10:ℝ)^24*(l:ℝ)^4*((d:ℝ)⁻¹)^2 ≤ scale t (-3000000) := by
  have h := s.clock
  have a := pow_le_pow_left₀ (Nat.cast_nonneg _) u 4
  have b := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (d:ℝ)⁻¹)
    (inv_anti₀ (scale_pos ..) s.lower) 2
  rw [scale_mul] at a
  rw [←scale_neg,scale_mul] at b
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul a b (by positivity)
    (scale_pos ..).le) (by norm_num)) ?_
  rw [←scale_add]
  exact strong h (by norm_num) (by norm_num)

variable [Nontrivial E]

theorem estimate (a : Process L A law Q J K baseLen)
    (h : Sketch.Shield Q (units4 J K) R ε)
    (small : 10*l+17 ≤ Pace.Sketch.momentOrder baseLen (finrank ℝ E))
    (x : ‖M‖ ≤ 1) (y : ‖N‖ ≤ 1) :
    law.mean (sumErrors l (screen R (units4 J K)) M N) ≤
      10^5*(l:ℝ)^3*(dR E)⁻¹^2 := by
  have b : 1 ≤ dR E := le_trans (by norm_num) a.size
  have k := Pace.Sketch.joined_expectation (L:=l) a.huge a.dim a.moments a.units
    (P:=R) (ε:=ε) ⟨h.bound,h.zero,h.trace⟩ x y small b le_rfl
  apply le_trans k
  rw [Pace.Sketch.squareRank,show Pace.Sketch.dR E = dR E from rfl]
  linarith only [show 0 ≤ (l:ℝ)^3*(dR E)⁻¹^2 by positivity]

theorem average (a : Process L A law Q J K baseLen)
    (h : Sketch.Shield Q (units4 J K) R ε)
    (small : 10*l+17 ≤ Pace.Sketch.momentOrder baseLen (finrank ℝ E))
    (s : Size t (finrank ℝ E)) (u : (l:ℝ) ≤ scale t 450000) (X : Rot E) :
    law.mean (penalty l (screen R (units4 J K)) X) ≤ scale t (-3000000) := by
  let W := screen R (units4 J K)
  have x := norm_op X
  have y : ‖adjoint (op X)‖ ≤ 1 := by rw [adj_op_inv];exact norm_op _
  have c : law.mean (bothErrors l W (op X) (adjoint (op X))) ≤
      2*(10^5*(l:ℝ)^3*(dR E)⁻¹^2) := by
    unfold bothErrors
    rw [Law.mean_add,a.rev,two_mul]
    exact add_le_add (estimate a h small x y) (estimate a h small y x)
  have f : law.mean (penalty l W X) =
      10^18*(l:ℝ)*law.mean (bothErrors l W (op X) (adjoint (op X))) := by
    simp only [Law.mean,smul_eq_mul,mul_sum,penalty]
    exact sum_congr rfl fun _ _ => by ring
  rw [f]
  refine (mul_le_mul_of_nonneg_left c (by positivity)).trans (le_trans ?_ (price s u))
  change _ ≤ (10:ℝ)^24*(l:ℝ)^4*(dR E)⁻¹^2
  linarith only [show 0 ≤ (l:ℝ)^4*(dR E)⁻¹^2 by positivity]
end Growth.FourthError
end
@[expose] public noncomputable section
namespace Growth.FourthError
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
open TwoColumns ShortSpins
variable {W : Fin 4 → E →L[ℝ] E} {R : E →L[ℝ] E} {ε : ℝ}
  {φ : Rot E → ℝ} {l : ℕ}
def order : ℕ := 44500000

structure Grid (k : ℕ) (t : ℝ) : Prop where
  large : 10^70 ≤ k
  lower : scale t 445000 ≤ (k^order:ℕ)
  extra : (k:ℝ)^27 ≤ scale t 2
  upper : ((k^(order+6):ℕ):ℝ) ≤ scale t 445002

theorem grids (ht : 10^90 ≤ t) : ∃ k : ℕ, Grid k t := by
  obtain ⟨k,p,b,c⟩ := BandRounding.root (by linarith only [ht] : 1000000000000 ≤ t)
    (by decide : 0 < 100) (by decide : 10000000 ≤ 10^70) (by norm_num;linarith only [ht])
  refine ⟨k,p,?_,?_,?_⟩
  · have h := b 445000
    rw [show ((445000:ℕ):ℝ) = 445000 by norm_num,show 100*445000 = order by
      unfold order;decide] at h
    exact h
  · have h := c 1 (by decide)
    norm_num only [Nat.cast_one,one_add_one_eq_two,mul_one,Nat.cast_pow] at h
    exact (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega) : 1 ≤ (k:ℝ))
      (by decide : 27 ≤ 100)).trans h
  have h := c 445001 (by decide)
  rw [show ((445001:ℕ):ℝ)+1 = 445002 by norm_num] at h
  refine le_trans ?_ h
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < k) (by unfold order;decide : order+6 ≤ 100*445001)

theorem Grid.size (a : Grid k t) (s : Size t d) :
    k^order ≤ d ∧ 256*(d:ℝ) ≤ (k^order:ℕ)*(cutoff d t 445000:ℝ) := by
  have b : k^order ≤ k^(order+6) := Nat.pow_le_pow_right
    (by have := a.large;omega) (by omega)
  have p := (positive s.clock).le
  have h := a.upper.trans ((scale_mono p (by norm_num : (445002:ℝ) ≤ 2999999)).trans s.lower)
  refine ⟨b.trans (by exact_mod_cast h),?_⟩
  have l : (d:ℝ)*scale t (10-445000) ≤ (cutoff d t 445000:ℝ) := Nat.le_ceil _
  refine le_trans ?_ (mul_le_mul a.lower l
    (mul_nonneg (Nat.cast_nonneg _) (scale_pos ..).le) (by positivity))
  rw [mul_left_comm,←scale_add,mul_comm 256]
  exact mul_le_mul_of_nonneg_left (by linarith only [wide s.clock (by norm_num : (1:ℝ) ≤ 445000+(10-445000))]) (Nat.cast_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem Grid.thin (a : Grid k t) (s : Size t (finrank ℝ E))
    (q : dR Q ≤ scale t 2999800) :
    (k:ℝ)^27*(4*dR Q*(dR E)⁻¹) ≤ 1 := by
  have g : 0 < dR E := (scale_pos ..).trans_le s.lower
  rw [←mul_assoc,←div_eq_mul_inv,div_le_one g]
  have f := mul_le_mul a.extra q (dR_nonneg _) (scale_pos ..).le
  rw [←scale_add] at f
  have z : scale t 2999999 ≤ dR E := s.lower
  linarith only [f,z,strong s.clock (by norm_num : (4:ℝ) ≤ 10^90)
    (by norm_num : (2:ℝ)+2999800+1 ≤ 2999999)]
end Growth.FourthError
end
@[expose] public noncomputable section
namespace Growth.FourthError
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
open TwoColumns ShortSpins
variable {W : Fin 4 → E →L[ℝ] E} {R : E →L[ℝ] E} {ε : ℝ}
  {φ : Rot E → ℝ} {l : ℕ}
theorem Grid.length (a : Grid k t) (ht : 1000000000000 ≤ t) :
    (k^(order+6):ℕ) ≤ scale t 450000 ∧ (10*k^(order+6)+17:ℕ) ≤ scale t 446000 := by
  refine ⟨a.upper.trans (scale_mono (positive ht).le (by norm_num)),?_⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [a.upper,one_scale (positive ht).le (by norm_num : (0:ℝ) ≤ 445002),
    strong ht (by norm_num : (27:ℝ) ≤ 10^90) (by norm_num : (445002:ℝ)+1 ≤ 446000)]

variable [Nontrivial E]

theorem gain (a : Process L A (symLaw μ) Q J K baseLen)
    (s : Size t (finrank ℝ E)) (ht : 10^90 ≤ t)
    (q : dR Q ≤ scale t 2999800)
    (ord : scale t 446000 ≤ Pace.Sketch.momentOrder baseLen (finrank ℝ E))
    (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ scale t (-3000000))
    (z : Λ) : Gain (symLaw μ) P J t (A z) := by
  intro two power
  obtain ⟨k,g⟩ := grids ht
  obtain ⟨R,v⟩ := Sketch.shield Q (units4 J K)
  obtain ⟨dim,c⟩ := g.size s
  obtain ⟨l,e⟩ := g.length s.clock
  have small : 10*k^(order+6)+17 ≤ Pace.Sketch.momentOrder baseLen (finrank ℝ E) := by
    exact_mod_cast e.trans ord
  have y := average a v small s l (A z)
  obtain ⟨i,u,m,f⟩ := choice s.clock h power (penalty_pos _ _ _) y
  obtain ⟨w,_,b⟩ := a.short _ u
  have ju : Commute J (op i.2) := b ▸ a.central w
  obtain ⟨left,right⟩ := read m
  refine ⟨i,u,?_,f⟩
  exact PulseMass.paid g.large (by have := g.large;unfold order;omega : order+8 ≤ k)
    dim a.units (a.central z) ju two v.bound v.trace
    (mul_nonneg (mul_nonneg (by norm_num) (dR_nonneg _)) (inv_nonneg.mpr dR_pos.le))
    (g.thin s q) left right (by unfold Disc.tol;norm_num) c

theorem both (a : Process L A (symLaw μ) Q J K baseLen)
    (s : Size t (finrank ℝ E)) (ht : 10^90 ≤ t)
    (q : dR Q ≤ scale t 2999800)
    (ord : scale t 446000 ≤ Pace.Sketch.momentOrder baseLen (finrank ℝ E))
    (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ scale t (-3000000))
    (high : High P) :
    Effects L A P (TwoColumns.signal J A) n t :=
  effects a high fun z _ => gain a s ht q ord h z
end Growth.FourthError
end

/- Growth project. Adjusting moment orders and precision on the exponential scale.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MomentBase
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
open TwoColumns ShortSpins
variable {W : Fin 4 → E →L[ℝ] E} {R : E →L[ℝ] E} {ε : ℝ}
  {φ : Rot E → ℝ} {l : ℕ}
open FourthError
variable {v : ℕ} {a₀ : ℝ}
structure Tuned (t : ℝ) (k : ℕ) : Prop where
  high : 1000000000000 ≤ t
  lower : scale t (1269/1000) ≤ k
  upper : (k:ℝ) ≤ scale t (12691/10000)

theorem tune (ht : 1000000000000 ≤ t) : ∃ k, Tuned t k := by
  let k := ⌈scale t (1269/1000)⌉₊
  refine ⟨k,ht,Nat.le_ceil _,?_⟩
  have l : (k:ℝ) < scale t (1269/1000)+1 := Nat.ceil_lt_add_one (scale_pos ..).le
  have m : 2*scale t (1269/1000) ≤ scale t (12691/10000) := by
    unfold scale
    rw [show 12691/10000*t=1/10000*t+1269/1000*t by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1/10000*t),ht])
      (exp_pos _).le
  linarith only [l,m,one_scale (positive ht).le (by norm_num : (0:ℝ) ≤ 1269/1000)]

theorem Tuned.huge (a : Tuned t k) : 6000001 ≤ k := by
  have h := (wide a.high (by norm_num : (1:ℝ) ≤ 1269/1000)).trans a.lower
  exact_mod_cast (by linarith only [h] : (6000001:ℝ) ≤ k)

theorem Tuned.up (a : Tuned t k) (e : 12691/10000*(v:ℝ) ≤ a₀) :
    ((k^v:ℕ):ℝ) ≤ scale t a₀ := by
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) a.upper _).trans ?_
  rw [scale_mul]
  exact scale_mono (positive a.high).le e

theorem Tuned.down (a : Tuned t k) (e : a₀ ≤ 1269/1000*(v:ℝ)) :
    scale t a₀ ≤ (k^v:ℕ) := by
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (scale_pos ..).le a.lower _)
  rw [scale_mul]
  exact scale_mono (positive a.high).le e

theorem Tuned.band (a : Tuned t k) (s : Size t d) :
    2300000 ≤ Nat.log k d ∧ Nat.log k d ≤ 2500000 ∧ d ≤ k^3000001 := by
  have p := a.huge
  have dp : 0 < d := by exact_mod_cast (scale_pos ..).trans_le s.lower
  have low : k^2300000 ≤ d := by
    exact_mod_cast (a.up (v:=2300000) (by norm_num : 12691/10000*((2300000:ℕ):ℝ) ≤ 2999999)).trans s.lower
  have l : d ≤ k^2500000 := by
    exact_mod_cast s.upper.trans (a.down (by norm_num : (3000001:ℝ) ≤ 1269/1000*((2500000:ℕ):ℝ)))
  refine ⟨Nat.le_log_of_pow_le (by omega) low,?_,l.trans (Nat.pow_le_pow_right (by omega) (by decide))⟩
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < k)).mp
    ((Nat.pow_log_le_self k dp.ne').trans l)
end Growth.MomentBase
end
@[expose] public noncomputable section
namespace Growth.MomentBase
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
open TwoColumns ShortSpins
variable {W : Fin 4 → E →L[ℝ] E} {R : E →L[ℝ] E} {ε : ℝ}
  {φ : Rot E → ℝ} {l : ℕ}
open FourthError
variable {v : ℕ} {a₀ : ℝ}
theorem Tuned.range (a : Tuned t k) (s : Size t d) :
    scale t 446000 ≤ Pace.Sketch.momentOrder k d ∧
      (Pace.Sketch.momentOrder k d:ℝ) ≤ scale t 448000 := by
  have p := a.huge
  have dp : 0 < d := by exact_mod_cast (scale_pos ..).trans_le s.lower
  obtain ⟨l,u,_⟩ := a.band s
  have x : Nat.log k d+1 ≤ 2011801+(Pace.Sketch.powerLength k d+20) := by
    unfold Pace.Sketch.powerLength;omega
  have y : 2011799+(Pace.Sketch.powerLength k d+20) ≤ Nat.log k d := by
    unfold Pace.Sketch.powerLength;omega
  let m := Pace.Sketch.momentOrder k d
  have f : d ≤ k^2011801*m := by
    refine (Nat.lt_pow_succ_log_self (by omega : 1 < k) d).le.trans ?_
    unfold m Pace.Sketch.momentOrder
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) x
  have g : k^2011799*m ≤ d := by
    unfold m Pace.Sketch.momentOrder
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by omega) y).trans (Nat.pow_log_le_self k dp.ne')
  have h : (d:ℝ) ≤ (k^2011801:ℕ)*(m:ℝ) := by exact_mod_cast f
  have j : ((k^2011799:ℕ):ℝ)*(m:ℝ) ≤ d := by exact_mod_cast g
  have i := (positive a.high).le
  constructor
  · apply le_of_mul_le_mul_left _ (scale_pos t 2553999)
    rw [←scale_add]
    refine (scale_mono i (by norm_num : (2553999:ℝ)+446000 ≤ 2999999)).trans ?_
    exact (s.lower.trans h).trans (mul_le_mul_of_nonneg_right (a.up (by norm_num)) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (scale_pos t 2552001)
  rw [←scale_add]
  refine le_trans ?_ (scale_mono i (by norm_num : (3000001:ℝ) ≤ 2552001+448000))
  exact (mul_le_mul_of_nonneg_right (a.down (v:=2011799) (by norm_num))
    (Nat.cast_nonneg _)).trans (j.trans s.upper)

theorem Tuned.fee (a : Tuned t k) :
    OrderSearch.precision t ≤ (tower k 518560)⁻¹ := by
  unfold OrderSearch.precision
  rw [Real.exp_neg]
  apply inv_anti₀ (tower_pos _ _)
  rw [←height_cast,heightN,Nat.cast_pow,Nat.cast_ofNat,
    ←Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) unit_log_two).trans (a.up (by norm_num))

omit [FiniteDimensional ℝ E] in
theorem Tuned.transfer (a : Tuned t k) (s : Size t (finrank ℝ E))
    (v : LeftMoments μ Q J K (Steps t 450000) (OrderSearch.precision t)) :
    Pace.Sketch.MomentLaw μ k Q J K := by
  have u : Pace.Sketch.momentOrder k (finrank ℝ E) ≤ Steps t 450000 :=
    Nat.le_floor ((a.range s).2.trans (scale_mono (positive a.high).le (by norm_num)))
  intro V p I _ l x y w z
  exact (v V ⟨p.left,p.right,p.fix⟩ (l.trans u) x y w z).trans a.fee
end Growth.MomentBase
end
@[expose] public noncomputable section
namespace Growth.MomentBase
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
open TwoColumns ShortSpins
variable {W : Fin 4 → E →L[ℝ] E} {R : E →L[ℝ] E} {ε : ℝ}
  {φ : Rot E → ℝ} {l : ℕ}
open FourthError
variable {v : ℕ} {a₀ : ℝ}
structure Letters (L : Λ → ℕ) (A : Λ →* Rot E) (μ : Law E)
    (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (t : ℝ) : Prop where
  lawlen : Length L
  size : Size t (finrank ℝ E)
  high : 10^90 ≤ t
  small : dR Q ≤ scale t 2999800
  units : ScalarList J K
  central : ∀ z, Commute J (op (A z))
  short : ∀ i ∈ μ.atoms, ∃ z, L z ≤ 1 ∧ A z = i.2
  moments : LeftMoments μ Q J K (Steps t 450000) (OrderSearch.precision t)

theorem Letters.pair (s : Letters L A μ Q J K t)
    (i : Mark E) (p : i ∈ (symLaw μ).atoms) :
    ∃ z, L z ≤ 2 ∧ A z = i.2 := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp (show i ∈ diffs μ from p)
  obtain ⟨a,b,e⟩ := s.short _ (mem_product.mp h).1
  obtain ⟨u,v,f⟩ := s.short _ (mem_product.mp h).2
  refine ⟨a*u⁻¹,?_,?_⟩
  · linarith only [s.lawlen.mul a u⁻¹,s.lawlen.inv u,b,v]
  rw [map_mul,map_inv,e,f]
  rfl

theorem Letters.low (s : Letters L A μ Q J K t) :
    10^70*(dR Q+1) ≤ dR E ∧ (10:ℝ)^140 ≤ dR E := by
  have p := s.size.clock
  have v : scale t 2999999 ≤ dR E := s.size.lower
  have l := one_scale (positive p).le (by norm_num : (0:ℝ) ≤ 2999800)
  constructor
  · linarith only [s.small,l,v,strong p (by norm_num : 2*(10:ℝ)^70 ≤ 10^90)
      (by norm_num : (2999800:ℝ)+1 ≤ 2999999)]
  have b := pow_le_pow_left₀ (by norm_num) (high_one p) 2
  rw [scale_mul] at b
  exact le_trans (by norm_num : (10:ℝ)^140 ≤ (10^90)^2) (b.trans ((scale_mono
    (positive p).le (by norm_num : (1:ℝ)*(2:ℕ) ≤ 2999999)).trans v))

theorem Letters.process (s : Letters L A μ Q J K t) (a : Tuned t k) :
    Process L A (symLaw μ) Q J K k := by
  have j := (a.range s.size).1
  have m : 37 ≤ Pace.Sketch.momentOrder k (finrank ℝ E) := by
    have r := wide a.high (by norm_num : (1:ℝ) ≤ 446000)
    exact_mod_cast (by linarith only [j,r] :
      (37:ℝ) ≤ Pace.Sketch.momentOrder k (finrank ℝ E))
  exact ⟨s.lawlen,s.units,s.central,s.pair,reversible_sym _,
    (a.transfer s.size s.moments).sym,a.huge,(a.band s.size).2.2,m,s.low.1,s.low.2⟩
end Growth.MomentBase
end
@[expose] public noncomputable section
namespace Growth.MomentBase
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
open LightBands BandErrors BiasWalk
variable {J K M N : E →L[ℝ] E} {U V : Rot E}
  {law : Law E} {baseLen : ℕ}
open TwoColumns ShortSpins
variable {W : Fin 4 → E →L[ℝ] E} {R : E →L[ℝ] E} {ε : ℝ}
  {φ : Rot E → ℝ} {l : ℕ}
open FourthError
variable {v : ℕ} {a₀ : ℝ}
variable [Nontrivial E]

def Separate (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E)
    (J K : E →L[ℝ] E) (m : ℕ) :=
  ∀ z, L z ≤ m → π z ≠ 1 → ∀ M, LineScalar J K M →
    1/10^22 < ‖frame (op (A z)-M)‖

theorem apart (a : ScalarList J K) (s : Separate L π A J K m) :
    Apart L π A J m := by
  intro z l h
  have e := s _ l h _ (LineScalar.of_complex J K (ctau J (op (A z))))
  have i := pow_lt_pow_left₀ e (by norm_num) (by decide : 2 ≠ 0)
  change ((1:ℝ)/10^22)^2 < ‖frame (deviation J (A z))‖^2 at i
  rw [deviation_square a] at i
  exact lt_of_eq_of_lt (by ring) i

theorem Letters.effects (s : Letters L A μ Q J K t)
    (g : High P) (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ scale t (-3000000)) :
    Effects L A P (TwoColumns.signal J A) n t := by
  obtain ⟨k,a⟩ := tune s.size.clock
  exact both (s.process a) s.size s.high s.small (a.range s.size).1 h g

theorem Letters.prepare (s : Letters L A μ Q J K t)
    (p : 0 < n) (v : Station L π A P (radius t n) t H m σ O law)
    (w : World L π A (radius t n) t)
    (g : High P) (e : Separate L π A J K (2*large n t)) :
    BiasWalk.Data L π A P (TwoColumns.signal J A) n t H m σ O law := by
  have h (i : Mark E) (a : i ∈ μ.atoms) : commError P.starProjection i.2 ≤ scale t (-3000000) := by
    obtain ⟨z,l,b⟩ := s.short _ a
    rw [←b]
    exact (v.control _ (l.trans v.pos)).trans
      (scale_mono (positive s.size.clock).le (by norm_num))
  exact ⟨p,v,w,g,TwoColumns.mass g,s.effects g h,TwoColumns.gap g (apart s.units e)⟩
end Growth.MomentBase
end

/- Growth project. Scalar approximation of the average and a trace error proportional to the tested trace.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FieldAverages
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
structure FieldWords (L : Λ → ℕ) (A : Λ →* Rot E) (ν : Law E)
    (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (t : ℝ) : Prop extends
    Letters L A ν Q J K t where
  right : ∀ z, Commute K (op (A z))
  field : forbidden J K Q = Q
  finite : FiniteBalls L

theorem FieldWords.comm (f : FieldWords L A ν Q J K t) (l : LineScalar J K M)
    (w : Supported L A n μ) (i : Mark E) (hi : i ∈ μ.atoms) :
    M*op i.2 = op i.2*M ∧ M*op i.2⁻¹ = op i.2⁻¹*M := by
  obtain ⟨z,_,e⟩ := w _ hi
  rw [←e,←map_inv]
  exact ⟨l.comm (f.central z) (f.right z),l.comm (f.central z⁻¹) (f.right z⁻¹)⟩

theorem FieldWords.central_projection (f : FieldWords L A ν Q J K t)
    (v : Limited L A P Q l t) (p : LineScalar J K N) :
    P.starProjection*N=N*P.starProjection := by
  obtain ⟨μ,u,w⟩ := v
  apply u.reduce
  rw [Law.mean,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e := f.comm p w i hi
  have k := field_project f.units f.field p
  rw [smul_mul_assoc,mul_smul_comm,tilted,mul_assoc,←e.2,
    ←mul_assoc,mul_assoc (op i.2) Q.starProjection,k,←mul_assoc,
    ←e.1,mul_assoc N,mul_assoc N]

theorem FieldWords.plenty (f : FieldWords L A ν Q J K t) :
    finrank ℝ Q+8 < finrank ℝ E := by
  have h : dR Q+8 < dR E := by
    linarith only [f.toLetters.low.1,dR_nonneg Q]
  unfold dR at h
  exact_mod_cast h

theorem FieldWords.mean (f : FieldWords L A ν Q J K t)
    (fix : Stable L A n M ε) (p : 1 ≤ n) :
    ‖M-ν.mean (carryOp M)‖ ≤ ε := by
  rw [norm_sub_rev]
  apply stable_conjugate
  intro i h
  obtain ⟨z,m,q⟩ := f.short _ h
  rw [←q]
  exact fix z (m.trans p)
end Growth.FieldAverages
end
@[expose] public noncomputable section
namespace Growth.FieldAverages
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
theorem precision_cmp (ht : 1000000000000 ≤ t) :
    OrderSearch.precision t ≤ error t 110 := by
  unfold OrderSearch.precision error
  rw [Real.exp_neg]
  apply inv_anti₀ (Nat.cast_pos.mpr (pos ..))
  refine (hi ht (by norm_num : (0:ℝ) ≤ 110)).trans ?_
  exact exp_le_exp.mpr (enlarge ht (by norm_num) (by norm_num)).le

theorem FieldWords.scalar (f : FieldWords L A ν Q J K t) (p : 0 < l)
    (v : Limited L A P Q l t) (h : ‖M‖ ≤ 1)
    (fix : Stable L A (stepCount t 90*l) M (8*error t 110)) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧
      ‖(M-N)*P.starProjection‖ ≤ scale t (-30000000) := by
  have ht := f.size.clock
  have room : 2 ≤ Steps t 450000 := Nat.le_floor (by
    norm_num;linarith only [wide ht (by norm_num : (1:ℝ) ≤ 450000)])
  have low : 1 ≤ stepCount t 90*l := Nat.mul_pos (pos ..) p
  have e (X) (q : Admissible Q J K X) := carry_perturb
    (f.moments.degree_two room q h (exp_pos _).le) (f.mean fix low)
  have g : 0 ≤ dR E*OrderSearch.precision t+2*(8*error t 110) := by
    have a := dR_nonneg E
    have b := ep t 110
    unfold OrderSearch.precision
    positivity
  obtain ⟨N,u,b,c⟩ := scalar_approx f.units f.field f.plenty h g e
  obtain ⟨μ,z,w⟩ := v
  have r (i) (hi : i ∈ μ.atoms) : commError (M-N) i.2 ≤ 8*error t 110 := by
    rw [comm_shift (f.comm u w i hi).1]
    obtain ⟨x,a,eq⟩ := w _ hi
    rw [←eq]
    exact fix _ (a.trans (Nat.mul_le_mul_right _ (WordScales.order ht (by norm_num))))
  refine ⟨N,u,b,(z.transfer c r).trans ?_⟩
  have j : dR E ≤ (stepCount t 100:ℝ) := by
    unfold dR
    exact_mod_cast dim f.size (by norm_num : (2:ℝ) ≤ 100)
  have a := (mul_le_mul j (precision_cmp ht) (show 0 ≤ OrderSearch.precision t from
    (exp_pos _).le) (Nat.cast_nonneg _)).trans (offset ht (by norm_num) (by norm_num))
  have k := fast ht (by norm_num : (2:ℝ) ≤ 90) (by norm_num : (90:ℝ)+1 ≤ 100)
    (by norm_num : (100:ℝ) ≤ 1000000000000)
  linarith only [a,k,WordScales.antitone ht (by norm_num : (100:ℝ) ≤ 110),
    (ep t 100).le,small ht (by norm_num : (2:ℝ) ≤ 90)
      (by norm_num : (30000000:ℝ) ≤ 1000000000)]
end Growth.FieldAverages
end
@[expose] public noncomputable section
namespace Growth.FieldAverages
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
theorem density (ht : 1000000000000 ≤ t) :
    ∃ k : ℕ, 0 < k ∧ scale t 190 ≤ (k:ℝ)^70000 ∧ (k:ℝ)^70000 ≤ scale t 196 := by
  obtain ⟨k,p,g,h⟩ := BandRounding.root ht (by decide : 0 < 360)
    (le_refl 10000000) (by norm_num;linarith only [ht])
  have b : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have a := g 190
  have w := h 195 (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at a
  rw [Nat.cast_pow,Nat.cast_ofNat,show (195:ℝ)+1=196 by norm_num] at w
  exact ⟨k,by omega,a.trans (pow_le_pow_right₀ b (by decide)),
    (pow_le_pow_right₀ b (by decide)).trans w⟩

theorem FieldWords.rank (f : FieldWords L A ν Q J K t) (v : Limited L A P Q l t) :
    ∃ k : ℕ, 0 < k ∧ finrank ℝ Pᗮ*k^70000 ≤ finrank ℝ E ∧
      ((k:ℝ)^70000)⁻¹ ≤ scale t (-190) := by
  obtain ⟨μ,u,_⟩ := v
  obtain ⟨k,p,i,j⟩ := density f.size.clock
  refine ⟨k,p,?_,by rw [scale_neg];exact inv_anti₀ (scale_pos ..) i⟩
  have d : (finrank ℝ Pᗮ:ℝ) ≤ 4*dR Q := by
    unfold dR;exact_mod_cast u.rk
  have h := d.trans (mul_le_mul_of_nonneg_left f.small (by norm_num))
  have m : (finrank ℝ Pᗮ:ℝ)*(k:ℝ)^70000 ≤ finrank ℝ E := by
    refine (mul_le_mul h j (by positivity) (by have := scale_pos t 2999800;positivity)).trans ?_
    rw [mul_assoc,←scale_add]
    exact (strong f.size.clock (by norm_num) (by norm_num)).trans f.size.lower
  exact_mod_cast m
end Growth.FieldAverages
end
@[expose] public noncomputable section
namespace Growth.FieldAverages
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
theorem small_rate (ht : 1000000000000 ≤ t) :
    scale t (-190) ≤ LightBands.cost/4 := by
  rw [scale_neg]
  refine (inv_anti₀ (by norm_num : (0:ℝ) < 10^90)
    ((high_one ht).trans (scale_mono (positive ht).le (by norm_num : (1:ℝ) ≤ 190)))).trans ?_
  norm_num [LightBands.cost]

theorem FieldWords.room (f : FieldWords L A ν Q J K t) (v : Limited L A P Q l t) :
    High P ∧ finrank ℝ E ≤ 2*finrank ℝ P := by
  obtain ⟨k,p,i,j⟩ := f.rank v
  have aux (y : ℝ) (h : y*(k:ℝ)^70000 ≤ dR E) : y ≤ LightBands.cost/4*dR E := by
    have a := (le_div_iff₀ (by positivity : 0 < (k:ℝ)^70000)).mpr h
    rw [div_eq_mul_inv,mul_comm] at a
    exact a.trans (mul_le_mul_of_nonneg_right (j.trans (small_rate f.size.clock)) (dR_nonneg _))
  refine ⟨aux _ (screen_trace i),?_⟩
  have b : dR Pᗮ*(k:ℝ)^70000 ≤ dR E := by
    unfold dR;exact_mod_cast i
  have a : 2*dR Pᗮ ≤ dR E := by
    have r := aux _ b
    unfold LightBands.cost at r
    linarith only [r,dR_nonneg E]
  unfold dR at a
  have c : 2*finrank ℝ Pᗮ ≤ finrank ℝ E := by exact_mod_cast a
  have := P.finrank_add_finrank_orthogonal
  omega
end Growth.FieldAverages
end
@[expose] public noncomputable section
namespace Growth.FieldAverages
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
theorem FieldWords.factors [Nontrivial E] (f : FieldWords L A ν Q J K t)
    (v : Limited L A P Q l t) (p : 0 < l) :
    ∃ law, Supported L A (stepCount t 120*l) law ∧
      TraceFactors law P (scale t (-190)) (scale t (-30000000)) := by
  obtain ⟨law,w⟩ := averaging f.size f.lawlen f.finite A (stepCount t 90*l)
    (by norm_num : (2:ℝ) ≤ 110)
  obtain ⟨k,r,d,j⟩ := f.rank v
  refine ⟨law,?_,sub_le_sub_left j 1 |>.trans (projection_lower d r),?_⟩
  · intro i hi
    obtain ⟨z,h,e⟩ := w.support _ hi
    exact ⟨z,h.trans (combine f.size.clock (by norm_num) (by norm_num) (by norm_num)),e⟩
  intro M N sym u h
  obtain ⟨S,e,a,g⟩ := f.scalar p v (twirl_contract law h) (w.twirl h)
  have b := trace_factor f.units e (f.central_projection v e) d r sym u a (twirl_contract law h) g
  rw [twirl_trace] at b
  exact b.trans (by gcongr)
end Growth.FieldAverages
end

/- Growth project. Finite sections and covers of marked word balls.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LabelBalls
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
structure Balls (L : Λ → ℕ) (π : Λ →* G) (B : ℕ → Finset G) : Prop where
  length : Length L
  mem : ∀ n x, x ∈ B n ↔ ∃ z, L z ≤ n ∧ π z = x

def vol (B : ℕ → Finset G) (n : ℕ) := Real.log (B n).card

theorem Balls.mono (f : Balls L π B) (p : n ≤ m) : B n ⊆ B m := by
  intro x h
  obtain ⟨z,r,e⟩ := (f.mem _ _).mp h
  exact (f.mem _ _).mpr ⟨z,r.trans p,e⟩

theorem Balls.one (f : Balls L π B) (n : ℕ) : (B n).Nonempty :=
  ⟨1,(f.mem _ _).mpr ⟨1,by rw [f.length.one];omega,map_one π⟩⟩

theorem Balls.ev (f : Balls L π B) (n : ℕ) : exp (vol B n) = (B n).card :=
  Real.exp_log (Nat.cast_pos.mpr (card_pos.mpr (f.one n)))

theorem Balls.vol_mono (f : Balls L π B) (p : n ≤ m) : vol B n ≤ vol B m := by
  rw [←exp_le_exp,f.ev,f.ev]
  exact_mod_cast card_le_card (f.mono p)

theorem Balls.pick (f : Balls L π B) (n : ℕ) :
    ∃ v : ↥(B n) → Λ, Pick L π v n := by
  choose w l e using fun i : ↥(B n) => (f.mem _ _).mp i.prop
  refine ⟨w,l,?_,?_⟩
  · intro i j h
    apply Subtype.ext
    exact (e i).symm.trans (h.trans (e j))
  intro x h
  let i : ↥(B n) := ⟨π x,(f.mem _ _).mpr ⟨x,h,rfl⟩⟩
  exact ⟨i,e i⟩
end Growth.LabelBalls
end
@[expose] public noncomputable section
namespace Growth.LabelBalls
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
structure Test (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E)
    (J K : E →L[ℝ] E) (t : ℝ) (m : ℕ) : Prop where
  len : Length L
  close : ∀ z, L z ≤ m → π z = 1 → ‖op (A z)-1‖ ≤ OrderSearch.precision t
  sep : Separate L π A J K m

omit [FiniteDimensional ℝ E] in
theorem diff (A : Λ →* Rot E) (x y : Λ) :
    op (A (x*y⁻¹))-1 = (op (A x)-op (A y))*op (A y)⁻¹ := by
  rw [map_mul,map_inv,sub_mul,←map_mul,←map_mul,mul_inv_cancel,map_one]

theorem Test.agree (e : Test L π A J K t m) (x y : Λ) (a : L x+L y ≤ m) (g : π x = π y) :
    ‖op (A x)-op (A y)‖ ≤ OrderSearch.precision t := by
  have p := e.close (x*y⁻¹) (by rw [←e.len.inv y] at a;exact (e.len.mul ..).trans a)
    (by rw [map_mul,map_inv,g,mul_inv_cancel])
  rwa [diff,op_right] at p

theorem Test.distinct (e : Test L π A J K t m) (x y : Λ) (a : L x+L y ≤ m) (g : π x ≠ π y) :
    1/10^22 < ‖frame (op (A x))-frame (op (A y))‖ := by
  have p := e.sep (x*y⁻¹) (by rw [←e.len.inv y] at a;exact (e.len.mul ..).trans a)
    (by rw [map_mul,map_inv,Ne,mul_inv_eq_one];exact g) 1 (scalar_one J K)
  rwa [diff,frame_right,frame_sub] at p

omit [Fintype κ] in
theorem Test.realize (e : Test L π A J K t m) (p : 2*n ≤ m) (h : Pick L π v₀ n) :
    Function.Injective (A ∘ v₀) := by
  intro x y l
  apply h.distinct
  by_contra w
  have a := e.distinct (v₀ x) (v₀ y) (by linarith only [p,h.short x,h.short y]) w
  change A (v₀ x) = A (v₀ y) at l
  rw [l,sub_self,norm_zero] at a
  norm_num at a
end Growth.LabelBalls
end
@[expose] public noncomputable section
namespace Growth.LabelBalls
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
theorem Balls.section_at (f : Balls L π B) (e : Test L π A J K t m) (p : 2*n ≤ m) :
    ∃ O : Finset (Rot E), ∃ w : Rot E → Λ, Section L π A O w n ∧
      exp (vol B n) = (O.card:ℝ) ∧
      ∀ x, L x ≤ n → ∃ y, L y ≤ n ∧ π x = π y ∧ A y ∈ O := by
  obtain ⟨v,a⟩ := f.pick n
  let b : ↥(B n) ↪ Rot E := ⟨_,e.realize p a⟩
  let inst : Nonempty ↥(B n) := (f.one n).to_subtype
  let w := v ∘ Function.invFun b
  have h (x) : w (b x) = v x := congrArg v (Function.leftInverse_invFun b.injective x)
  refine ⟨univ.map b,w,⟨?_,?_,?_⟩,?_,?_⟩
  · intro U hu
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    rw [h]
    rfl
  · intro U hu
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    rw [h]
    exact a.short i
  · intro U hu V hv g
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    rw [Function.comp_apply,Function.comp_apply,h,h] at g
    exact congrArg b (a.distinct g)
  · rw [f.ev,card_map,card_univ,Fintype.card_coe]
  intro x hx
  obtain ⟨i,c⟩ := a.all x hx
  exact ⟨v i,a.short i,c.symm,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
end Growth.LabelBalls
end

/- Growth project. The price of a comparison over a polynomial list of rotations.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ImagePrices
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open TightImages
variable {I : Type} {U₁ : I → Rot E} {s₁ : Finset I}
def degree (t : ℝ) := ⌈scale t 100000⌉₊
def count (t : ℝ) := ⌈scale t 4000000⌉₊

theorem round (ht : 1000000000000 ≤ t) (p : 0 ≤ a) :
    (⌈scale t a⌉₊:ℝ) ≤ scale t (a+1) := by
  have g := Nat.ceil_lt_add_one (scale_pos t a).le
  linarith only [g,one_scale (positive ht).le p,
    enlarge ht (by norm_num : (2:ℝ) ≤ 1000000000000) (le_refl (a+1))]

theorem room (ht : 1000000000000 ≤ t) :
    2*degree t ≤ Steps t 450000 := by
  refine Nat.le_floor ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (round ht (by norm_num : (0:ℝ) ≤ 100000))
    (by norm_num : (0:ℝ) ≤ 2)).trans (enlarge ht (by norm_num) (by norm_num)).le

theorem count_cost (d₀ : Size t d) :
    (d:ℝ) < (count t:ℝ)*((1:ℝ)/10^11)^2 := by
  have h : scale t 4000000 ≤ (count t:ℝ) := Nat.le_ceil _
  have u := strong d₀.clock (by norm_num : (10:ℝ)^23 ≤ 10^90)
    (by norm_num : (3000001:ℝ)+1 ≤ 4000000)
  linarith only [h,u,d₀.upper,scale_pos t 3000001]

theorem high_product (ht : 1000000000000 ≤ t) :
    (scale t 20000000)^degree t * (count t:ℝ) ≤ exp (scale t 130000) := by
  have c : (degree t:ℝ) ≤ scale t (100000+1) := round ht (by norm_num)
  have a : (count t:ℝ) ≤ exp (scale t 2) := by
    refine (round ht (by norm_num : (0:ℝ) ≤ 4000000)).trans ?_
    apply exp_le_exp.mpr
    linarith only [LogCosts.charge ht,ht]
  refine (mul_le_mul_of_nonneg_left a (pow_nonneg (scale_pos ..).le _)).trans ?_
  rw [scale_mul,scale,←Real.exp_add]
  apply exp_le_exp.mpr
  have z := mul_le_mul_of_nonneg_right c (positive ht).le
  have h := mul_le_mul_of_nonneg_left (LogCosts.charge ht) (scale_pos t (100000+1)).le
  rw [←mul_assoc,mul_right_comm,←scale_add] at h
  linarith only [z,h,scale_pos t (100000+1+2),
    enlarge ht (by norm_num : (2:ℝ) ≤ 1000000000000)
      (by norm_num : (100000:ℝ)+1+2+1 ≤ 130000),
    scale_mono (positive ht).le (by norm_num : (2:ℝ) ≤ 100000+1+2)]
end Growth.ImagePrices
end
@[expose] public noncomputable section
namespace Growth.ImagePrices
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open TightImages
variable {I : Type} {U₁ : I → Rot E} {s₁ : Finset I}
theorem fits (d₀ : Size t d) :
    (10^14*((d:ℝ)^6))^degree t * (count t:ℝ) ≤ exp (scale t 130000) := by
  refine le_trans ?_ (high_product d₀.clock)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) d₀.upper 6
  rw [scale_mul] at v
  exact (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 10^14)).trans
    (strong d₀.clock (by norm_num) (by norm_num))

theorem miss (d₀ : Size t d) :
    exp (-((d:ℝ)/10^16))*(d:ℝ) ≤ TightImages.pay d (degree t) := by
  have ht := d₀.clock
  have a := strong ht (by norm_num : (10:ℝ)^16 ≤ 10^90)
    (by norm_num : (130000:ℝ)+1 ≤ 2999999)
  have c : 1 ≤ (count t:ℝ) := (one_scale (positive ht).le
    (by norm_num : (0:ℝ) ≤ 4000000)).trans (Nat.le_ceil _)
  have b : (10:ℝ)^14 ≤ scale t 20000000 :=
    (by norm_num : (10:ℝ)^14 ≤ 10^90).trans
      ((high_one ht).trans (scale_mono (positive ht).le (by norm_num)))
  have e : ((10:ℝ)^14)^degree t ≤ exp ((d:ℝ)/10^16) := by
    refine (le_trans (pow_le_pow_left₀ (by positivity) b _)
      (le_mul_of_one_le_right (pow_nonneg (scale_pos ..).le _) c)).trans ?_
    exact (high_product ht).trans (exp_le_exp.mpr (by linarith only [a,d₀.lower]))
  unfold TightImages.pay
  rw [Real.exp_neg,mul_comm,one_div,inv_pow]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) e) (Nat.cast_nonneg _)
end Growth.ImagePrices
end
@[expose] public noncomputable section
namespace Growth.ImagePrices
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open TightImages
variable {I : Type} {U₁ : I → Rot E} {s₁ : Finset I}
theorem transfer (d₀ : Size t d) (n₀ : n ≤ count t) :
    (d:ℝ)*(d:ℝ)^(6*degree t)*(n*error t 490000) ≤ TightImages.pay d (degree t) := by
  have z : (10^14*((d:ℝ)^6))^degree t * (n:ℝ) ≤ (stepCount t 490000:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (count t:ℝ) by exact_mod_cast n₀)
      (by positivity)).trans ((fits d₀).trans ?_)
    exact (exp_le_exp.mpr (scale_mono (positive d₀.clock).le (by norm_num))).trans (lo ..)
  have e : 0 < (stepCount t 490000:ℝ) := Nat.cast_pos.mpr (pos ..)
  unfold TightImages.pay error
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
  rw [mul_pow,←pow_mul (d:ℝ)] at z
  convert (mul_le_mul_of_nonneg_right z (inv_pos.mpr e).le).trans_eq (mul_inv_cancel₀ e.ne') using 1
  ring

theorem cheap (ht : 1000000000000 ≤ t) :
    scale t 14000000 < (100:ℝ)^degree t := by
  have a : scale t 100000 ≤ (degree t:ℝ) := Nat.le_ceil _
  have e : exp 1 ≤ 2^2 := by
    rw [←Real.log_le_log_iff (exp_pos _) (by norm_num),Real.log_exp,Real.log_pow]
    push_cast
    linarith only [half_log_two]
  have b := pow_le_pow_left₀ (exp_pos 1).le
    (e.trans (by norm_num : (2:ℝ)^2 ≤ 100)) (degree t)
  rw [←Real.exp_nat_mul,mul_one] at b
  refine lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) b
  linarith only [ht,a,LogCosts.charge ht,
    scale_mono (positive ht).le (by norm_num : (2:ℝ) ≤ 100000)]

theorem price (d₀ : Size t d) (n₀ : n ≤ count t) (r : (m:ℝ) ≤ scale t 10000000) :
    (m:ℝ)*TightImages.fee d (degree t) (n*error t 490000) < ((1:ℝ)/10^12)^degree t := by
  have h : TightImages.fee d (degree t) (n*error t 490000) ≤
      3*TightImages.pay d (degree t) := by
    unfold TightImages.fee
    linarith only [transfer d₀ n₀,miss d₀]
  have cost : 3*m*(d:ℝ) < (100:ℝ)^degree t := by
    have a := mul_le_mul r d₀.upper (Nat.cast_nonneg _) (scale_pos ..).le
    rw [←scale_add] at a
    rw [mul_assoc]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 3)).trans
      (enlarge d₀.clock (by norm_num) (by norm_num)).le) (cheap d₀.clock)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) ?_
  unfold TightImages.pay
  rw [←mul_assoc,←mul_assoc,mul_comm (m:ℝ) 3]
  exact (mul_lt_mul_of_pos_right cost (by positivity : 0 < ((1:ℝ)/10^14)^degree t)).trans_eq
    (by rw [←mul_pow];norm_num)
end Growth.ImagePrices
end
@[expose] public noncomputable section
namespace Growth.ImagePrices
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open TightImages
variable {I : Type} {U₁ : I → Rot E} {s₁ : Finset I}
theorem shift_cost (ht : 1000000000000 ≤ t) :
    4*(2*error t 500000+(1+error t 500000)*((Steps t 450000:ℝ)*error t 500000)+
      2*error t 500000)+OrderSearch.precision t ≤ error t 490000 := by
  have g := ep t 500000
  have h : error t 500000 ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast (pos t 500000 : 1 ≤ stepCount t 500000))
  have a := (Nat.floor_le (scale_pos t 450000).le).trans
    (WordScales.bound ht (by norm_num : (2:ℝ) ≤ 490001) (by norm_num))
  have b := (mul_le_mul_of_nonneg_right a g.le).trans (offset ht (by norm_num)
    (by norm_num : (490001:ℝ)+1 ≤ 500000))
  have c : OrderSearch.precision t ≤ error t 490001 := by
    rw [OrderSearch.precision,error,Real.exp_neg]
    apply inv_anti₀ (Nat.cast_pos.mpr (pos ..))
    exact (hi ht (by norm_num)).trans (exp_le_exp.mpr (enlarge ht (by norm_num) (by norm_num)).le)
  have q := mul_le_mul (add_le_add le_rfl h) b (mul_nonneg (Nat.cast_nonneg _) g.le)
    (by norm_num : (0:ℝ) ≤ 1+1)
  unfold Steps
  linarith only [c,q,WordScales.antitone ht (by norm_num : (490001:ℝ) ≤ 500000),
    fast ht (by norm_num : (2:ℝ) ≤ 490000) (by norm_num : (490000:ℝ)+1 ≤ 490001)
      (by norm_num : (25:ℝ) ≤ 1000000000000)]
end Growth.ImagePrices
end
@[expose] public noncomputable section
namespace Growth.ImagePrices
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open TightImages
variable {I : Type} {U₁ : I → Rot E} {s₁ : Finset I}
theorem travel (f : FieldWords L A ν Q J K t) :
    ∃ D : Finset (Rot E), ∃ μ, (∀ z, L z ≤ stepCount t 999450 → A z ∈ D) ∧
      Supported L A (stepCount t 999460) μ ∧
      TravelLaw μ D Q J K (Steps t 450000) (error t 490000) := by
  have ht := f.size.clock
  obtain ⟨B,w⟩ := f.finite (stepCount t 999450)
  obtain ⟨μ,g,u⟩ := WordScales.compare ht f.size (by norm_num : (2:ℝ) ≤ 500000) (B.image A)
  have l (z) (p : L z ≤ stepCount t 999450) := mem_image_of_mem A ((w z).mpr p)
  have k (X) (q : X ∈ B.image A) : ∃ z, L z ≤ stepCount t 999450 ∧ A z = X := by
    obtain ⟨z,a,e⟩ := mem_image.mp q;exact ⟨z,(w _).mp a,e⟩
  refine ⟨B.image A,μ,l,?_,?_⟩
  · intro i hi
    obtain ⟨z,a,e⟩ := WordScales.letters f.lawlen k g _ hi
    exact ⟨z,a.trans (WordScales.product ht (by norm_num) (by norm_num) (by norm_num)),e⟩
  refine TravelLaw.weaken (travel_law ?_ ?_ f.moments
    (fun X h => stable_basic u (ep ..).le (ep ..).le h (Steps t 450000)) (by
      have := ep t 500000;positivity) (exp_pos _).le) (shift_cost ht)
  · intro X h
    obtain ⟨z,a,rfl⟩ := k _ h
    rw [←map_inv]
    exact l _ (by rw [f.lawlen.inv];exact a)
  intro i h
  obtain ⟨z,a,e⟩ := f.short _ h
  exact e ▸ l _ (a.trans (pos ..))
end Growth.ImagePrices
end
@[expose] public noncomputable section
namespace Growth.ImagePrices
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open TightImages
variable {I : Type} {U₁ : I → Rot E} {s₁ : Finset I}
theorem many (f : FieldWords L A ν Q J K t) (g : L z ≤ stepCount t 999450)
    (u : ∀ x ∈ Q, ‖Y x-x‖ ≤ 1/10^11*‖x‖)
    (h : ‖vec (halfOffset ⁅A z,Y⁆)‖^2 ≤ dR E/10^44)
    (c : (s₁.card:ℝ) ≤ scale t 10000000) (B : I → Rot E) :
    ∃ v : Λ, L v ≤ stepCount t 999460 ∧
      ∀ i ∈ s₁, ‖halfOffset ⁅A z,Y⁆*op (A v*B i)*halfOffset ⁅A z,Y⁆‖ ≤ 1/1000000 := by
  obtain ⟨D,μ,a,s,r⟩ := travel f
  obtain ⟨n,b,P,u₀,l⟩ := residual_path D Q (by norm_num : (0:ℝ) ≤ 1/10^11) _ (count_cost f.size)
  have one : (1:Rot E) ∈ D := (map_one A) ▸ a 1 (by rw [f.lawlen.one];omega)
  have word : NormalWord D {Y} 2 ⁅A z,Y⁆ := by
    have v : NormalWord D {Y} 1 Y := by
      simpa only [one_mul,inv_one,mul_one] using
        (NormalWord.letter one (mem_singleton_self Y))
    exact (NormalWord.letter (a z g) (mem_singleton_self Y)).mul v.inv
  have mot : ∀ Z ∈ ({Y} : Finset (Rot E)), ∀ x ∈ Q, ‖Z x-x‖ ≤ 1/10^11*‖x‖ := by
    intro Z w
    rw [mem_singleton.mp w]
    exact u
  have path : ‖P*adjoint (halfOffset ⁅A z,Y⁆)‖ ≤ 1/1000000000 := by
    unfold halfOffset
    rw [←adjoint.norm_map,transpose_mul,adjoint_adjoint,smul_mul_assoc,norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    have q := word.residual mot (by norm_num) (by norm_num) u₀.contract l
    push_cast at q
    linarith only [q]
  have x : ‖halfOffset ⁅A z,Y⁆‖ ≤ 1 := by
    unfold halfOffset
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [offset_two ⁅A z,Y⁆]
  have d : dR E ≤ 2*dR Qᗮ := by
    have w : dR Q+dR Qᗮ = dR E := by
      unfold dR
      exact_mod_cast Q.finrank_add_finrank_orthogonal
    linarith only [w,f.toLetters.low.1,dR_nonneg Q]
  obtain ⟨i,w,y⟩ := one_choice u₀ f.units f.field f.plenty d x h path r
    (room f.size.clock) B (price f.size b c)
  obtain ⟨v,m,e⟩ := s _ w
  exact ⟨v,m,by rw [e];exact y⟩
end Growth.ImagePrices
end

/- Growth project. A normalized scalar test using short commutators.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.StrongSeparation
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open TightImages
variable {I : Type} {U₁ : I → Rot E} {s₁ : Finset I}
open ImagePrices LabelBalls
variable {c₀ y₁ z₀ : Λ}
omit [FiniteDimensional ℝ E] in
theorem factor (X Y : Rot E) :
    offset ⁅X,Y⁆ = (op X*op Y-op Y*op X)*op X⁻¹*op Y⁻¹ := by
  change op ⁅X,Y⁆-1 = _
  rw [commutatorElement_def,sub_mul,sub_mul,←map_mul,←map_mul,←map_mul,
    ←map_mul,←map_mul,←map_mul,mul_inv_cancel_right,mul_inv_cancel,map_one]

omit [FiniteDimensional ℝ E] in
theorem comm_norm (X Y : Rot E) :
    ‖offset ⁅X,Y⁆‖ = commError (op X) Y := by rw [factor,op_right,op_right];rfl

theorem near_scalar (h : M*op Y = op Y*M) (s : ‖frame (op X-M)‖ ≤ 1/10^22) :
    ‖frame (offset ⁅X,Y⁆)‖ ≤ 2*(1/10^22) := by
  have e : op X*op Y-op Y*op X = (op X-M)*op Y-op Y*(op X-M) := by
    rw [sub_mul,mul_sub,h,sub_sub_sub_cancel_right]
  rw [factor,frame_right,frame_right,e,frame_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [frame_right,frame_left,two_mul]
  exact add_le_add s s

theorem energy (d : 0 < dR E) (h : M*op Y = op Y*M) (s : ‖frame (op X-M)‖ ≤ 1/10^22) :
    ‖vec (halfOffset ⁅X,Y⁆)‖^2 ≤ dR E/10^44 := by
  have a := near_scalar h s
  rw [frame,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)] at a
  have b := pow_le_pow_left₀ (norm_nonneg _) a 2
  rw [mul_pow,Real.sq_sqrt d.le] at b
  rw [halfOffset,vec_smul,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [b]

theorem converts (g : ‖halfOffset X*op Y*halfOffset X‖ ≤ 1/1000000) :
    ‖offset ⁅X,Y*X*Y⁻¹⁆‖ ≤ 1/100000 := by
  have e := cross_product X 1 Y⁻¹
  rw [cross,one_mul,inv_one,one_mul,mul_one,inv_inv] at e
  rw [comm_norm]
  linarith only [offset_product X (Y*X*Y⁻¹),g,e]
end Growth.StrongSeparation
end
@[expose] public noncomputable section
namespace Growth.StrongSeparation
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open TightImages
variable {I : Type} {U₁ : I → Rot E} {s₁ : Finset I}
open ImagePrices LabelBalls
variable {c₀ y₁ z₀ : Λ}
def Detected (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (t : ℝ) :=
  ∀ z, L z ≤ stepCount t 999480 → ‖op (A z)-1‖ ≤ 1/100000 → π z = 1

def Testers (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E)
    (Q : Submodule ℝ E) (t : ℝ) : Prop :=
  ∀ z, L z ≤ stepCount t 999450 → π z ≠ 1 →
    ∃ c : Λ, L c ≤ 1 ∧ (∀ x ∈ Q, ‖A c x-x‖ ≤ 1/10^11*‖x‖) ∧
    ∃ S : Finset Λ, (S.card:ℝ) ≤ scale t 10000000 ∧ (∀ h ∈ S, L h ≤ stepCount t 999450) ∧
      ∀ v, L v ≤ stepCount t 999460 → ∃ h ∈ S,
        π ⁅⁅z,c⁆,v*h*⁅z,c⁆*(v*h)⁻¹⁆ ≠ 1

theorem comm_len (e : Length L) (x y) : L ⁅x,y⁆ ≤ 2*L x+2*L y := by
  rw [commutatorElement_def]
  linarith only [e.mul (x*y*x⁻¹) y⁻¹,e.mul (x*y) x⁻¹,e.mul x y,e.inv x,e.inv y]

theorem short (ht : 1000000000000 ≤ t) (e : Length L) (j : L z ≤ stepCount t 999450)
    (q : L c₀ ≤ 1) (m : L z₀ ≤ stepCount t 999450) (p : L y₁ ≤ stepCount t 999460) :
    L ⁅⁅z,c₀⁆,y₁*z₀*⁅z,c₀⁆*(y₁*z₀)⁻¹⁆ ≤ stepCount t 999480 := by
  have b := WordScales.order ht (by norm_num : (999450:ℝ) ≤ 999460)
  have f : 100*stepCount t 999460 ≤ stepCount t 999480 := by
    have v := WordScales.power ht (by norm_num : (0:ℝ) ≤ 999460)
      (by norm_num : (999460:ℝ)+1 ≤ 999480) 2 (by decide)
    rw [sq] at v
    exact (Nat.mul_le_mul_right _ (by have := huge ht (by norm_num : (2:ℝ) ≤ 999460);omega)).trans v
  have h := comm_len e ⁅z,c₀⁆ (y₁*z₀*⁅z,c₀⁆*(y₁*z₀)⁻¹)
  linarith only [b,f,j,q,m,p,h,comm_len e z c₀,e.mul (y₁*z₀*⁅z,c₀⁆) (y₁*z₀)⁻¹,
    e.mul (y₁*z₀) ⁅z,c₀⁆,e.mul y₁ z₀,e.inv (y₁*z₀),pos t 999460]
end Growth.StrongSeparation
end
@[expose] public noncomputable section
namespace Growth.StrongSeparation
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open TightImages
variable {I : Type} {U₁ : I → Rot E} {s₁ : Finset I}
open ImagePrices LabelBalls
variable {c₀ y₁ z₀ : Λ}
theorem separate (f : FieldWords L A ν Q J K t)
    (d : Detected L π A t) (u : Testers L π A Q t) :
    Separate L π A J K (stepCount t 999450) := by
  intro z l y M s
  by_contra! bad
  obtain ⟨c,q,quiet,S,sz,m,w⟩ := u z l y
  have e := s.comm (f.central c) (f.right c)
  have a : 0 < dR E := (scale_pos ..).trans_le f.size.lower
  obtain ⟨v,p,h⟩ := many f l quiet (energy a e bad) sz (fun b => A b)
  obtain ⟨x,g,ne⟩ := w _ p
  apply ne
  apply d _ (short f.size.clock f.lawlen l q (m _ g) p)
  have b := converts (h x g)
  simp only [map_commutatorElement,map_mul,map_inv]
  exact b

theorem test (f : FieldWords L A ν Q J K t)
    (d : Detected L π A t) (u : Testers L π A Q t)
    (h : ∀ z, L z ≤ stepCount t 999450 → π z = 1 → ‖op (A z)-1‖ ≤ OrderSearch.precision t) :
    Test L π A J K t (stepCount t 999450) := ⟨f.lawlen,h,separate f d u⟩
end Growth.StrongSeparation
end

/- Growth project. Finding separated intervals of low growth.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TwoIntervals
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open LabelBalls
open Real (log)
def turns (t : ℝ) := ⌈scale t 999205⌉₊
def mult (t : ℝ) := stepCount t 150
def limit (t : ℝ) := mult t ^ turns t
def loss (t : ℝ) := scale t (-999200)

theorem total (ht : 1000000000000 ≤ t) : limit t ≤ stepCount t 999360 := by
  have h : (turns t:ℝ) ≤ 2*scale t 999205 := by
    have l : (turns t:ℝ) < scale t 999205+1 := Nat.ceil_lt_add_one (scale_pos ..).le
    linarith only [l,one_scale (positive ht).le (by norm_num : (0:ℝ) ≤ 999205)]
  have z : (mult t:ℝ)^turns t ≤ exp (scale t 999360) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hi ht (by norm_num : (0:ℝ) ≤ 150)) _).trans ?_
    rw [←Real.exp_nat_mul]
    apply exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_right h (by have := scale_pos t 150;positivity :
      0 ≤ 2*scale t 150)).trans ?_
    rw [mul_mul_mul_comm,←scale_add]
    exact (enlarge ht (by norm_num) (by norm_num)).le
  unfold limit
  exact_mod_cast z.trans (lo _ _)

theorem half_log (p : 0 < x) (q : x ≤ 1) : x/2 ≤ log (1+x) := by
  have b : 0 < 1+x := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos b)
  rw [le_sub_comm,←one_div,div_le_iff₀ b]
  nlinarith only [p,q]

theorem large_gain (ht : 1000000000000 ≤ t) :
    scale t 5080000 < (1+loss t)^turns t := by
  have a : 0 < loss t := scale_pos ..
  have b : loss t ≤ 1 := by
    unfold loss scale
    rw [Real.exp_le_one_iff]
    linarith
  have p : 0 < (1+loss t)^turns t := by positivity
  rw [scale,←Real.log_lt_log_iff (exp_pos _) p,Real.log_exp,Real.log_pow]
  have h : scale t 999205 ≤ (turns t:ℝ) := Nat.le_ceil _
  have c := mul_le_mul h (half_log a b) (by positivity) (Nat.cast_nonneg _)
  refine lt_of_lt_of_le ?_ c
  rw [loss,←mul_div_assoc,←scale_add,show (999205:ℝ)+ -999200=5 by norm_num]
  linarith only [LogCosts.charge ht,ht,
    scale_mono (positive ht).le (by norm_num : (2:ℝ) ≤ 5)]
end Growth.TwoIntervals
end
@[expose] public noncomputable section
namespace Growth.TwoIntervals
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open LabelBalls
open Real (log)
def Slow (B : ℕ → Finset G) (n : ℕ) (t : ℝ) :=
  vol B (mult t*n) ≤ vol B n+vol B n*loss t

structure RangeAt (B : ℕ → Finset G) (t : ℝ) : Prop where
  lower : scale t 3999999 ≤ vol B 1
  upper : vol B (stepCount t 999450) ≤ scale t 5080000

theorem find (ht : 1000000000000 ≤ t) (f : Balls L π B) (r : RangeAt B t)
    (p : 0 < n) (a : limit t*n ≤ stepCount t 999450) :
    ∃ m, n ≤ m ∧ mult t*m ≤ limit t*n ∧ Slow B m t := by
  by_contra! bad
  have q : 1 ≤ mult t := pos ..
  have aux (j : ℕ) (le : j ≤ turns t) : (1+loss t)^j ≤ vol B ((mult t)^j*n) := by
    induction j with
    | zero =>
      rw [pow_zero,pow_zero,one_mul]
      exact (one_scale (positive ht).le (by norm_num)).trans (r.lower.trans (f.vol_mono p))
    | succ i ih =>
      have k : n ≤ mult t^i*n := Nat.le_mul_of_pos_left _ (pow_pos q i)
      have w : mult t*(mult t^i*n) ≤ limit t*n := by
        rw [←mul_assoc,←pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right q le)
      have b := lt_of_not_ge (bad _ k w)
      rw [pow_succ,pow_succ',mul_assoc (mult t)]
      refine le_trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by
        have g : 0 < loss t := scale_pos ..;positivity : 0 ≤ 1+loss t)) ?_
      rw [mul_add,mul_one]
      exact b.le
  exact (large_gain ht).not_ge ((aux _ le_rfl).trans ((f.vol_mono a).trans r.upper))
end Growth.TwoIntervals
end
@[expose] public noncomputable section
namespace Growth.TwoIntervals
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open LabelBalls
open Real (log)
theorem windows (ht : 1000000000000 ≤ t) (f : Balls L π B) (r : RangeAt B t) :
    ∃ n l, 0 < n ∧ stepCount t 980000*n ≤ l ∧ mult t*l ≤ stepCount t 999400 ∧
      Slow B n t ∧ Slow B l t := by
  have h := total ht
  obtain ⟨n,p,g,u⟩ := find ht f r (show 0 < 1 by decide)
    (by rw [mul_one];exact h.trans (WordScales.order ht (by norm_num)))
  rw [mul_one] at g
  have b : n ≤ limit t := (Nat.le_mul_of_pos_left _ (show 0 < mult t from pos ..)).trans g
  have le : limit t*(stepCount t 980000*n) ≤ stepCount t 999400 := by
    rw [mul_left_comm]
    have v : limit t*n ≤ stepCount t 999370 := by
      have i := Nat.mul_le_mul h (b.trans h)
      rw [←sq] at i
      exact i.trans (WordScales.power ht (by norm_num) (by norm_num) 2 (by decide))
    exact (Nat.mul_le_mul_left _ v).trans
      (WordScales.product ht (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨l,e,c,z⟩ := find ht f r (Nat.mul_pos (pos ..) p)
    (le.trans (WordScales.order ht (by norm_num)))
  exact ⟨n,l,p,e,c.trans le,u,z⟩
end Growth.TwoIntervals
end
@[expose] public noncomputable section
namespace Growth.TwoIntervals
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open LabelBalls
open Real (log)
theorem times (ht : 1000000000000 ≤ t) (p : 2 ≤ a) (q : a+1 ≤ b)
    (c : k ≤ 1000000000000) : k*(stepCount t a*n) ≤ stepCount t b*n := by
  rw [←Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (le_trans ?_ (WordScales.power ht
    (by linarith : 0 ≤ a) q 2 (by decide)))
  rw [sq]
  exact Nat.mul_le_mul_right _ (c.trans (huge ht p))

theorem times_one (ht : 1000000000000 ≤ t) (p : 2 ≤ a) (q : a+1 ≤ b)
    (c : k ≤ 1000000000000) : k*stepCount t a ≤ stepCount t b := by
  simpa only [Nat.mul_one] using times (n:=1) ht p q c

theorem length_small (ht : 1000000000000 ≤ t) (p : i ≤ 10000) :
    length n t i ≤ stepCount t 10*n := by
  apply Nat.mul_le_mul_right
  have b : stride t ≤ stepCount t 2 :=
    Nat.ceil_le.mpr (WordScales.bound ht (by norm_num) (by norm_num))
  exact (Nat.pow_le_pow_left b i).trans
    (WordScales.power ht (by norm_num) (by norm_num) _ (by omega))

theorem span (ht : 1000000000000 ≤ t) :
    large (BiasWalk.radius t n) t ≤ stepCount t 10*n := by
  have c := length_small (n:=n) ht (by decide : 5001 ≤ 10000)
  unfold large BiasWalk.radius length
  rw [←mul_assoc,←pow_add]
  exact c

theorem reserve (ht : 1000000000000 ≤ t) :
    2*(stepCount t 120*n)+20*large (BiasWalk.radius t n) t ≤ mult t*n := by
  have j : large (BiasWalk.radius t n) t ≤ stepCount t 120*n :=
    (span ht).trans (Nat.mul_le_mul_right _ (WordScales.order ht (by norm_num)))
  unfold mult
  linarith only [j,times (n:=n) ht (by norm_num : (2:ℝ) ≤ 120)
    (by norm_num : (120:ℝ)+1 ≤ 150) (by decide : 22 ≤ 1000000000000)]
end Growth.TwoIntervals
end
@[expose] public noncomputable section
namespace Growth.TwoIntervals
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
open WordScreens MomentBase
variable {law₀ : Law E} {D₀ : Submodule ℝ E}
open FieldAverages
variable {B : ℕ → Finset G} {κ : Type} [Fintype κ] {v₀ : κ → Λ}
open LabelBalls
open Real (log)
theorem need (h : Clock t) (p : mult t*n ≤ stepCount t 999400) :
    2*BandErrors.window (BiasWalk.radius t n) t ≤ stepCount t 999450 := by
  have ht := h.high
  have g : n ≤ stepCount t 999400 :=
    (Nat.le_mul_of_pos_left _ (show 0 < mult t from pos ..)).trans p
  have b := (Nat.mul_le_mul_left (stepCount t 10) g).trans
    (WordScales.product ht (by norm_num) (by norm_num) (by norm_num : (999400:ℝ)+1 ≤ 999410))
  have a : large (BiasWalk.radius t n) t ≤ stepCount t 999410 := (span ht).trans b
  have v := (starts h).trans a
  have l : BiasWalk.radius t n*BandErrors.reach t ≤ stepCount t 999420 := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left (stepCount t 950000) v).trans
      (WordScales.product ht (by norm_num) (by norm_num) (by norm_num))
  unfold BandErrors.window
  have e := a.trans (WordScales.order ht (by norm_num : (999410:ℝ) ≤ 999420))
  linarith only [e,l,times_one ht (by norm_num : (2:ℝ) ≤ 999420)
    (by norm_num : (999420:ℝ)+1 ≤ 999450) (by decide : 16 ≤ 1000000000000)]
end Growth.TwoIntervals
end

/- Growth project. Exclusion from a large projection and two commutator estimates.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BandConclusion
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
open OrbitConclusion BandErrors LightBands
variable {Z : Finset (Rot E)} {u' : Rot E → Λ} {β β' : Λ → ℝ}
structure Stages (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P Q : Submodule ℝ E)
    (β β' : Λ → ℝ) (n l : ℕ) (t H H' : ℝ) (m m' : ℕ)
    (σ σ' : ℝ) (O O' : Finset (Rot E)) (μ μ' : Law E) : Prop where
  first : BiasWalk.Data L π A P β n t H m σ O μ
  second : BiasWalk.Data L π A Q β' l t H' m' σ' O' μ'
  span : length n t 50 ≤ l
  dim : Module.finrank ℝ E ≤ 2*Module.finrank ℝ Q
  fine : ∀ z, L z ≤ length n t 50 →
    commError Q.starProjection (A z) ≤ OrderWindow.eps t

theorem balls (d : Stages L π A P Q β β' n l t H H' m m' σ σ' O O' μ μ')
    (r : Plans t (Module.finrank ℝ E))
    (s₀ : Section L π A Y u n) (vol : exp H ≤ (Y.card:ℝ))
    (s₁ : Section L π A Z u' l) (vol' : exp H' ≤ (Z.card:ℝ)) :
    TwoBalls L π A P Q (Light A t) (Light A t) n l t H H' m m' σ σ' O O' μ μ' := by
  obtain ⟨a,b,c⟩ := d.first.result r s₀ vol
  obtain ⟨x,y,z⟩ := d.second.result r s₁ vol'
  exact ⟨a,x,b,y,c,z,d.span,d.dim,d.fine⟩

theorem excludes (d : Stages L π A P Q β β' n l t H H' m m' σ σ' O O' μ μ')
    (r : Plans t (Module.finrank ℝ E))
    (s₀ : Section L π A Y u n) (vol : exp H ≤ (Y.card:ℝ))
    (s₁ : Section L π A Z u' l) (vol' : exp H' ≤ (Z.card:ℝ))
    (p : Pick L π v (10*n))
    (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (c₀ : AffineWindow.Available B U₀ M ν C (Steps t 444000) k t) :
    ¬ MatchedLabels.Compatible C L π t :=
  OrbitConclusion.excludes (balls d r s₀ vol s₁ vol') s₀ vol p up c₀

theorem excludes_all (d : Stages L π A P Q β β' n l t H H' m m' σ σ' O O' μ μ')
    (r : Plans t (Module.finrank ℝ E))
    (s₀ : Section L π A Y u n) (vol : exp H ≤ (Y.card:ℝ))
    (s₁ : Section L π A Z u' l) (vol' : exp H' ≤ (Z.card:ℝ))
    (p : Pick L π v (10*n))
    (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (aff : AffineWindow.Input B U₀ M ν S T b k (Steps t 444000) t)
    (matchLabels : ∀ C, S ⊆ C → C.Nonempty →
      AffineWindow.Available B U₀ M ν C (Steps t 444000) k t →
      MatchedLabels.Compatible C L π t) : False :=
  OrbitConclusion.excludes_all (balls d r s₀ vol s₁ vol') s₀ vol p up aff matchLabels
end Growth.BandConclusion
end
