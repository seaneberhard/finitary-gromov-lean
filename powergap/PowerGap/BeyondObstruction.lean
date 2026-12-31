/- Growth project. The two trace tests derived from uniformity of products of matrix coefficients.
   Apache-2.0. -/
module
public import PowerGap.BeyondMoments
public import PowerGap.BeyondDetection
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section
namespace Growth.MomentConclusion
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
  {b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
open JoinedWindows
variable {C S : Finset G}
open SecondCap OrderSum TwoWindow TraceInput
variable {light other : Λ → ℝ → Prop} {H' : ℝ} {l : ℕ} {Q : Submodule ℝ E}
  {u : Rot E → Λ}
open UsingOrbits
variable {m' : ℕ} {O' : Finset (Rot E)} {μ' : Law E} {σ' : ℝ}
open OrbitConclusion BandErrors LightBands
variable {Z : Finset (Rot E)} {u' : Rot E → Λ} {β β' : Λ → ℝ}
open MomentBase BiasWalk BandConclusion
variable {J K : E →L[ℝ] E} {D₀ : Submodule ℝ E} {law : Law E} {W R₀ : ℕ}
structure Intervals (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (P Q : Submodule ℝ E)
    (J K : E →L[ℝ] E) (n l : ℕ) (t H H' : ℝ) (m m' : ℕ)
    (σ σ' : ℝ) (O O' : Finset (Rot E)) (μ μ' : Law E) : Prop where
  pos : 0 < n
  first : Station L π A P (radius t n) t H m σ O μ
  second : Station L π A Q (radius t l) t H' m' σ' O' μ'
  world : World L π A (radius t l) t
  sep : Separate L π A J K (2*large l t)
  high : High P
  high' : High Q
  span : length n t 50 ≤ l
  dim : Module.finrank ℝ E ≤ 2*Module.finrank ℝ Q
  fine : ∀ z, L z ≤ length n t 50 →
    commError Q.starProjection (A z) ≤ OrderWindow.eps t

theorem Intervals.stages
    (d : Intervals L π A P Q J K n l t H H' m m' σ σ' O O' μ μ')
    (e : Letters L A law D₀ J K t) :
    Stages L π A P Q (TwoColumns.signal J A) (TwoColumns.signal J A)
      n l t H H' m m' σ σ' O O' μ μ' := by
  have a := (starts d.first.clock).trans d.span
  have b : radius t n ≤ radius t l := Nat.mul_le_mul_left _ a
  have c : Separate L π A J K (2*large n t) := fun z u =>
    d.sep z (u.trans (Nat.mul_le_mul_left _ (large_mono a)))
  exact ⟨e.prepare d.pos d.first (World_shrink d.world b) d.high c,
    e.prepare (d.pos.trans_le a) d.second d.world d.high' d.sep,d.span,d.dim,d.fine⟩

theorem excludes (d : Intervals L π A P Q J K n l t H H' m m' σ σ' O O' μ μ')
    (e : Letters L A law D₀ J K t)
    (r : Plans t (Module.finrank ℝ E))
    (s₀ : Section L π A Y u n) (vol : exp H ≤ (Y.card:ℝ))
    (s₁ : Section L π A Z u' l) (vol' : exp H' ≤ (Z.card:ℝ))
    (p : Pick L π v (10*n))
    (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (c₀ : AffineWindow.Available B U₀ M ν C (Steps t 444000) k t) :
    ¬ MatchedLabels.Compatible C L π t :=
  BandConclusion.excludes (d.stages e) r s₀ vol s₁ vol' p up c₀

theorem excludes_all (d : Intervals L π A P Q J K n l t H H' m m' σ σ' O O' μ μ')
    (e : Letters L A law D₀ J K t)
    (r : Plans t (Module.finrank ℝ E))
    (s₀ : Section L π A Y u n) (vol : exp H ≤ (Y.card:ℝ))
    (s₁ : Section L π A Z u' l) (vol' : exp H' ≤ (Z.card:ℝ))
    (p : Pick L π v (10*n))
    (up : (Fintype.card κ:ℝ) ≤ exp (H+H*scale t (-999200)))
    (aff : AffineWindow.Input B U₀ M ν S T b k (Steps t 444000) t)
    (matchLabels : ∀ C, S ⊆ C → C.Nonempty →
      AffineWindow.Available B U₀ M ν C (Steps t 444000) k t →
      MatchedLabels.Compatible C L π t) : False :=
  BandConclusion.excludes_all (d.stages e) r s₀ vol s₁ vol' p up aff matchLabels
end Growth.MomentConclusion
end


/- Growth project. Constructing the projections and word systems.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FromLetters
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
open TwoIntervals BiasWalk BandErrors MomentConclusion
variable {R : Submodule ℝ E} {D₂ : Finset (Rot E)}
structure Hyp (L : Λ → ℕ) (π : Λ →* G) (B : ℕ → Finset G)
    (A : Λ →* Rot E) (ν : Law E) (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (t : ℝ) : Prop where
  words : FieldWords L A ν Q J K t
  clock : Clock t
  balls : Balls L π B
  sizes : RangeAt B t
  test : Test L π A J K t (stepCount t 999450)

def top (t : ℝ) (n : ℕ) := mult t*n

theorem inside (ht : 1000000000000 ≤ t) (p : top t n ≤ stepCount t 999400) :
    2*top t n ≤ stepCount t 999450 :=
  (Nat.mul_le_mul_left _ p).trans (times_one ht (by norm_num) (by norm_num) (by decide))

theorem small_top (ht : 1000000000000 ≤ t) : 10*n ≤ top t n := by
  exact Nat.mul_le_mul_right _ (le_trans (by decide) (huge ht (by norm_num : (2:ℝ) ≤ 150)))

theorem label (ht : 1000000000000 ≤ t) (p : top t n ≤ stepCount t 999400) :
    2*n ≤ stepCount t 999450 :=
  le_trans (by linarith only [small_top (n:=n) ht] : 2*n ≤ top t n)
    (p.trans (WordScales.order ht (by norm_num)))

theorem Hyp.world (f : Hyp L π B A ν Q J K t) (p : top t n ≤ stepCount t 999400) :
    World L π A (radius t n) t := by
  have g := need f.clock p
  refine ⟨f.words.lawlen,f.words.size,?_,?_⟩
  · intro x y h k e
    exact f.test.agree x y (by linarith only [g,h,k]) e
  intro x y h k e
  exact f.test.distinct x y (by linarith only [g,h,k]) e

theorem small_error (ht : 1000000000000 ≤ t) : 2*scale t (-30000000) ≤ 1/10^22 := by
  have b := (enlarge ht (by norm_num : (2:ℝ) ≤ 1000000000000)
    (by norm_num : (-30000000:ℝ)+1 ≤ -190)).le
  refine b.trans ((small_rate ht).trans ?_)
  norm_num [LightBands.cost]
end Growth.FromLetters
end
@[expose] public noncomputable section
namespace Growth.FromLetters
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
open TwoIntervals BiasWalk BandErrors MomentConclusion
variable {R : Submodule ℝ E} {D₂ : Finset (Rot E)}
theorem Hyp.station [Nontrivial E] (f : Hyp L π B A ν Q J K t)
    (r : 0 < n) (p : top t n ≤ stepCount t 999400) (s : Slow B n t)
    (v : Limited L A P Q n t)
    (h : Stable L A (stepCount t 40*n) P.starProjection (error t 30)) :
    ∃ O μ, Station L π A P (radius t n) t (vol B n) (top t n) (1/10^22) O μ := by
  have ht := f.clock.high
  obtain ⟨O,w,_,e,c⟩ := f.balls.section_at f.test (inside ht p)
  obtain ⟨μ,w₀,g⟩ := f.words.factors v r
  have j := reserve (n:=n) ht
  change 2*(stepCount t 120*n)+20*large (radius t n) t ≤ top t n at j
  have b := inside ht p
  have a : large (radius t n) t ≤ stepCount t 40*n :=
    (span ht).trans (Nat.mul_le_mul_right _ (WordScales.order ht (by norm_num)))
  have z : radius t n ≤ large (radius t n) t := starts f.clock
  refine ⟨O,μ,f.clock,initial f.clock r,f.sizes.lower.trans (f.balls.vol_mono r),
    ⟨f.words.lawlen,initial f.clock (initial f.clock r),by omega,small_error ht,?_,?_,?_⟩,
    ⟨g,?_,c,?_,?_⟩,le_rfl,?_⟩
  · intro x y u w ne
    exact f.test.distinct x y (by omega) ne
  · intro x y u w eq
    exact (f.test.agree x y (by omega) eq).trans
      ((precision_cmp ht).trans (WordScales.small ht (by norm_num) (by norm_num)))
  · intro x hx
    exact (h _ (hx.trans a)).trans (WordScales.small ht (by norm_num) (by norm_num))
  · intro i hi k hk
    obtain ⟨x,u,g₀⟩ := w₀ _ hi
    obtain ⟨y,l,g₁⟩ := w₀ _ hk
    refine ⟨x*y⁻¹,by rw [map_mul,map_inv,g₀,g₁],?_⟩
    linarith only [u,l,f.words.lawlen.mul x y⁻¹,f.words.lawlen.inv y,j]
  · rw [←e]
    exact exp_le_exp.mpr (f.balls.vol_mono (by have := small_top (n:=n) ht;omega))
  · rw [←e]
    exact exp_le_exp.mpr s
  intro x hx
  exact (h _ ((hx.trans z).trans a)).trans (WordScales.small ht (by norm_num) (by norm_num))
end Growth.FromLetters
end
@[expose] public noncomputable section
namespace Growth.FromLetters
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
open TwoIntervals BiasWalk BandErrors MomentConclusion
variable {R : Submodule ℝ E} {D₂ : Finset (Rot E)}
theorem Hyp.intervals [Nontrivial E] (f : Hyp L π B A ν Q J K t)
    (p : 0 < n) (a : stepCount t 980000*n ≤ l)
    (u : top t l ≤ stepCount t 999400) (s : Slow B n t) (r : Slow B l t) :
    ∃ P R O O' μ μ',
      Intervals L π A P R J K n l t (vol B n) (vol B l) (top t n) (top t l)
        (1/10^22) (1/10^22) O O' μ μ' := by
  have ht := f.clock.high
  have g : n ≤ l := (Nat.le_mul_of_pos_left n (pos ..)).trans a
  have h : top t n ≤ stepCount t 999400 := (Nat.mul_le_mul_left _ g).trans u
  obtain ⟨P,v,i,_⟩ := WordScreens.choose (n:=0) (l:=n)
    f.words.size f.words.lawlen f.words.finite A Q (by simp)
  obtain ⟨R,w,j,y⟩ := WordScreens.choose f.words.size f.words.lawlen f.words.finite A Q a
  obtain ⟨O,μ,z⟩ := f.station p h s v i
  obtain ⟨O',μ',z'⟩ := f.station (p.trans_le g) u r w j
  have x : length n t 50 ≤ stepCount t 40*n :=
    (length_small ht (by decide)).trans (Nat.mul_le_mul_right _ (WordScales.order ht (by norm_num)))
  have l₀ := (x.trans (Nat.mul_le_mul_right _ (WordScales.order ht
    (by norm_num : (40:ℝ) ≤ 980000)))).trans a
  obtain ⟨c,d⟩ := f.words.room w
  refine ⟨P,R,O,O',μ,μ',p,z,z',f.world u,?_,(f.words.room v).1,c,l₀,d,?_⟩
  · intro x hx
    apply f.test.sep x
    have m : large l t ≤ large (radius t l) t := large_mono (starts f.clock)
    have g₀ := need f.clock u
    unfold BandErrors.window at g₀
    linarith only [hx,m,g₀,Nat.zero_le (4*radius t l*BandErrors.reach t)]
  intro z hz
  exact (y z (hz.trans x)).trans (eu ..)
end Growth.FromLetters
end
@[expose] public noncomputable section
namespace Growth.FromLetters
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
open TwoIntervals BiasWalk BandErrors MomentConclusion
variable {R : Submodule ℝ E} {D₂ : Finset (Rot E)}
variable {E' Γ : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [Group Γ] [MulAction Γ E'] {B' : ℕ → Set Γ}
  {M' : Submodule ℝ E'} {ν' : Γ →* G} {C : Finset G} {U₀ : Γ →* Rot E'}

theorem Hyp.excludes [Nontrivial E] (f : Hyp L π B A ν Q J K t)
    (plans : Plans t (Module.finrank ℝ E))
    (aff : AffineWindow.Available B' U₀ M' ν' C (Steps t 444000) k t) :
    ¬ MatchedLabels.Compatible C L π t := by
  have ht := f.clock.high
  obtain ⟨n,l,p,a,u,s,r⟩ := windows ht f.balls f.sizes
  obtain ⟨P,R,O,O',μ,μ',i⟩ := f.intervals p a u s r
  have g : n ≤ l := (Nat.le_mul_of_pos_left n (pos ..)).trans a
  have h : top t n ≤ stepCount t 999400 := (Nat.mul_le_mul_left _ g).trans u
  obtain ⟨Y,v,w,ev,_⟩ := f.balls.section_at f.test (label ht h)
  obtain ⟨Z,v',w',ev',_⟩ := f.balls.section_at f.test (label ht u)
  obtain ⟨d,b⟩ := f.balls.pick (10*n)
  refine MomentConclusion.excludes i f.words.toLetters plans w ev.le w' ev'.le b ?_ aff
  rw [Fintype.card_coe,←f.balls.ev]
  exact exp_le_exp.mpr ((f.balls.vol_mono (small_top ht)).trans s)
end Growth.FromLetters
end

/- Growth project. A resistant set of affine labels for every linear model.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ResistantSet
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
  {b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
open JoinedWindows
variable {C S : Finset G}
open SecondCap OrderSum TwoWindow TraceInput
variable {light other : Λ → ℝ → Prop} {H' : ℝ} {l : ℕ} {Q : Submodule ℝ E}
  {u : Rot E → Λ}
open UsingOrbits
variable {m' : ℕ} {O' : Finset (Rot E)} {μ' : Law E} {σ' : ℝ}
open OrbitConclusion BandErrors LightBands
variable {Z : Finset (Rot E)} {u' : Rot E → Λ} {β β' : Λ → ℝ}
open MomentBase BiasWalk BandConclusion
variable {J K : E →L[ℝ] E} {D₀ : Submodule ℝ E} {law : Law E} {W R₀ : ℕ}
open BGT.Gap.Power.Rotations.Front
open FieldAverages WordScales LabelBalls TwoIntervals FromLetters
variable {D₁ : ℕ → Finset G}
structure Ready (t : ℝ) : Prop where
  clock : Clock t
  high : 10^90 ≤ t
  bands : ∀ d, OrderWindow.Size t d → Plans t d

theorem eventually (seed : Growth.Uniform.Covers 27188000 74767000) (step : Growth.Uniform.Step) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, Ready t := by
  obtain ⟨u,h⟩ := BandEstimate.all_scales seed step
  refine ⟨max (max u (10^90)) (10*divisorBase),?_⟩
  intro t ht
  obtain ⟨a,b⟩ := max_le_iff.mp ht
  obtain ⟨l,s⟩ := max_le_iff.mp a
  refine ⟨⟨by linarith only [s],?_⟩,s,h t l⟩
  have c : (divisorBase:ℝ) ≤ (testBase t:ℝ) :=
    le_trans (by unfold scale;linarith only [b,Real.add_one_le_exp (1/10*t)] :
      (divisorBase:ℝ) ≤ scale t (1/10)) (Nat.le_ceil _)
  exact_mod_cast c

def Resistant (C : Finset G) (t : ℝ) : Prop :=
  ∀ (Λ E : Type) [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (L : Λ → ℕ) (π : Λ →* G) (D : ℕ → Finset G) (A : Λ →* Rot E)
    (law : Law E) (Q : Submodule ℝ E) (J K : E →L[ℝ] E),
    FieldWords L A law Q J K t → Balls L π D → RangeAt D t →
    Test L π A J K t (stepCount t 999450) → ¬ MatchedLabels.Compatible C L π t

theorem Ready.block (h : Ready t)
    (aff : AffineWindow.Available B U₀ M ν C (Steps t 444000) k t) :
    Resistant C t := by
  intro Λ E grp add ip fd ne L π D A law Q J K words balls vol test
  have g : Hyp L π D A law Q J K t := ⟨words,h.clock,balls,vol,test⟩
  exact g.excludes (h.bands _ words.size) aff
end Growth.ResistantSet
end
@[expose] public noncomputable section
namespace Growth.ResistantSet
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
  {b c k : ℕ} {a : ι → Γ} {U₀ : Γ →* Rot F} {R f : ℝ}
open JoinedWindows
variable {C S : Finset G}
open SecondCap OrderSum TwoWindow TraceInput
variable {light other : Λ → ℝ → Prop} {H' : ℝ} {l : ℕ} {Q : Submodule ℝ E}
  {u : Rot E → Λ}
open UsingOrbits
variable {m' : ℕ} {O' : Finset (Rot E)} {μ' : Law E} {σ' : ℝ}
open OrbitConclusion BandErrors LightBands
variable {Z : Finset (Rot E)} {u' : Rot E → Λ} {β β' : Λ → ℝ}
open MomentBase BiasWalk BandConclusion
variable {J K : E →L[ℝ] E} {D₀ : Submodule ℝ E} {law : Law E} {W R₀ : ℕ}
open BGT.Gap.Power.Rotations.Front
open FieldAverages WordScales LabelBalls TwoIntervals FromLetters
variable {D₁ : ℕ → Finset G}
open AffineWindow

theorem Ready.choose (h : Ready t) (w : AffineWindow.Input B U₀ M ν S T b k (Steps t 444000) t) :
    ∃ C : Finset G, S ⊆ C ∧ C ⊆ T ∧ C.Nonempty ∧
      (∀ c ∈ C, ∃ g ∈ B k, ν g = c) ∧ Resistant C t := by
  have a : LogCosts.Range t (scale t 3999999) :=
    ⟨h.clock.high,le_rfl,scale_mono (OrderWindow.positive h.clock.high).le (by norm_num)⟩
  obtain ⟨i,ih,p⟩ := AffineWindow.choose a w
  have sub := contains a w ih.le
  refine ⟨_,sub,filter_subset _ _,w.nonempty.mono sub,?_,?_⟩
  · intro c hc
    obtain ⟨g,m,e,_⟩ := (mem_filter.mp hc).2
    exact ⟨g,WordPairs.extends_to w.walk m (WindowScale.capacity a ih.le w.nc w.kc),e⟩
  apply h.block (B:=B) (M:=M) (U₀:=U₀) (ν:=ν) (k:=k)
  intro ι f u l d
  obtain ⟨s,y,g⟩ := AffineWindow.take a w ih p u l d
  exact ⟨s,_,_,_,_,_,y,g⟩
end Growth.ResistantSet
end

/- Growth project. From marked groups to normalized separation.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ShortNormalTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V Z P C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
structure Marking (S : Finset G) (n D : ℕ) (t : ℝ) : Prop where
  alphabet : Alphabet S
  full : gen S = ⊤
  rigid : ¬DoubleMove.Split S n
  inside : n ≤ D
  time : 1000000000000 ≤ t
  volume : Real.log (S^D).card ≤ scale t 5080000

def moves (t : ℝ) := ⌈scale t 9000000⌉₊

theorem moves_pos (t : ℝ) : 0 < moves t := Nat.ceil_pos.mpr (scale_pos ..)

theorem moves_size (ht : 1000000000000 ≤ t) : (moves t:ℝ) ≤ scale t 10000000 :=
  (ImagePrices.round ht (by norm_num : (0:ℝ) ≤ 9000000)).trans
    (scale_mono (positive ht).le (by norm_num))

theorem Marking.fits (f : Marking S n D t) : (S^D).card < 2^moves t := by
  have h := f.time
  have cp : (0:ℝ) < (S^D).card := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,one_mem_pow f.alphabet.unit⟩)
  have p : (↑(S^D).card:ℝ) < 2^moves t := by
    rw [←Real.log_lt_log_iff cp (by positivity),Real.log_pow]
    have s : scale t 9000000 ≤ (moves t:ℝ) := Nat.le_ceil _
    linarith only [s,mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α:=ℝ) (moves t)),
      f.volume,enlarge h (by norm_num : (2:ℝ) ≤ 1000000000000)
        (by norm_num : (5080000:ℝ)+1 ≤ 9000000)]
  exact_mod_cast p

def Reserve (r n : ℕ) (t : ℝ) := (4*r+2*(r*moves t))*(moves t+3) ≤ n

structure Quiet (L : Λ → ℕ) (π : Λ →* G) (A : Λ →* Rot E) (Q : Submodule ℝ E)
    (X C : Finset G) : Prop where
  alpha : Alphabet X
  short : ∀ x ∈ X, ∃ y, L y ≤ 1 ∧ π y = x
  normal : (gen X).Normal
  sub : gen C ≤ gen X
  tests : ∀ c ∈ C, ∃ y, L y ≤ 1 ∧ π y = c ∧ ∀ x ∈ Q, ‖A y x-x‖ ≤ 1/10^11*‖x‖
  entire : (gen C).Normal
  live : gen C ≠ ⊥
end Growth.ShortNormalTests
end
@[expose] public noncomputable section
namespace Growth.ShortNormalTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V Z P C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
omit [FiniteDimensional ℝ E] in
theorem Quiet.lift_all (b : Quiet L π A Q X C) (e : Length L)
    (k : ℕ) (x) (a : x ∈ X^k) : ∃ y, L y ≤ k ∧ π y = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at a
    exact ⟨1,e.one.le,(map_one π).trans a.symm⟩
  | succ k ih =>
    rw [pow_succ] at a
    obtain ⟨u,i,v,j,rfl⟩ := mem_mul.mp a
    obtain ⟨y,m,h⟩ := ih _ i
    obtain ⟨z,l,q⟩ := b.short _ j
    exact ⟨y*z,(e.mul _ _).trans (Nat.add_le_add m l),by rw [map_mul,q,h]⟩

omit [FiniteDimensional ℝ E] in
theorem Quiet.lift_list (b : Quiet L π A Q X C) (e : Length L)
    (p : V ⊆ X^k) :
    ∃ U : Finset Λ, U.card ≤ V.card ∧ (∀ y ∈ U, L y ≤ k) ∧
      (∀ x ∈ V, ∃ y ∈ U, π y = x) := by
  choose g s q using fun i : ↥V => b.lift_all e k _ (p i.prop)
  refine ⟨univ.image g,card_image_le.trans (by rw [card_univ,Fintype.card_coe]),?_,?_⟩
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact s i
  intro x h
  let i : ↥V := ⟨x,h⟩
  exact ⟨_,mem_image_of_mem g (mem_univ i),q i⟩
end Growth.ShortNormalTests
end
@[expose] public noncomputable section
namespace Growth.ShortNormalTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V Z P C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
theorem Marking.room (f : Marking S n D t) (b : Reserve r n t) :
    Room (OriginalAction.length f.alphabet f.full) (S^D) (4*r+2*(r*moves t)) (moves t) :=
  ambient f.alphabet f.full (moves_pos _) ((Nat.mul_le_mul_left _ (Nat.le_add_right _ 3)).trans
    (b.trans f.inside)) f.fits

theorem slack (b : Reserve r n t) : 3*(4*r+2*(r*moves t)) ≤ n := by
  unfold Reserve at b
  rw [mul_add _ (moves t) 3] at b
  linarith only [b,Nat.zero_le ((4*r+2*(r*moves t))*moves t)]

theorem range (f : Marking S n D t) (b : Reserve r n t) (p : 0 < r)
    (u : Z ⊆ S^r) (a : (gen Z).Normal) (ne : gen Z ≠ ⊥)
    (d : x ∈ S^r) (e : x ≠ 1) : ∃ y ∈ Z, ⁅x,y⁆ ≠ 1 := by
  have g := slack b
  have i : SeriesTransfer.Short (OriginalAction.length f.alphabet f.full) 1 S :=
    fun _ hx => (OriginalAction.ball ..).mpr (by simpa using hx)
  exact NormalLists.first (f.room b) f.rigid (fun _ h => (OriginalAction.ball ..).mp h)
    f.alphabet f.full i e ((OriginalAction.ball ..).mpr d)
    (by have := Nat.le_mul_of_pos_left (moves t) p;omega)
    (by omega) (fun _ h => f.alphabet.pad (u h) (by omega)) a ne

omit [FiniteDimensional ℝ E] in
theorem subset (b : Quiet L π A Q X C)
    (h : ∀ y, L y ≤ stepCount t 999460 → π y ∈ S^r) :
    X ⊆ S^r ∧ C ⊆ S^r := by
  constructor
  · intro x hx
    obtain ⟨y,p,rfl⟩ := b.short x hx
    exact h _ (p.trans (pos ..))
  intro x hx
  obtain ⟨y,p,rfl,_⟩ := b.tests x hx
  exact h _ (p.trans (pos ..))
end Growth.ShortNormalTests
end
@[expose] public noncomputable section
namespace Growth.ShortNormalTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V Z P C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
omit [FiniteDimensional ℝ E] in
theorem testers (f : Marking S n D t) (b : Reserve r n t) (p : 0 < r)
    (u : Quiet L π A Q X C) (e : Length L)
    (h : ∀ y, L y ≤ stepCount t 999460 → π y ∈ S^r) :
    Testers L π A Q t := by
  intro z l q
  have sz := h _ (l.trans (WordScales.order f.time (by norm_num)))
  obtain ⟨a,c⟩ := subset u h
  obtain ⟨y,j,ne⟩ := range f b p c u.entire u.live sz q
  obtain ⟨x,hx,rfl,quiet⟩ := u.tests _ j
  have cy := c j
  have x₀ := u.sub (BGT.Gap.letter j)
  have inX : ⁅π z,π x⁆ ∈ gen X :=
    (gen X).mul_mem (u.normal.conj_mem _ x₀ (π z)) ((gen X).inv_mem x₀)
  let d := OriginalAction.length f.alphabet f.full
  have met : Length d := by
    have m := (f.room b).metric
    exact ⟨m.one,m.mul,m.inv⟩
  have c₀ : d ⁅π z,π x⁆ ≤ 4*r := by
    have j₀ : d (π z) ≤ r := (OriginalAction.ball ..).mpr sz
    have l₀ : d (π x) ≤ r := (OriginalAction.ball ..).mpr cy
    linarith only [comm_len met (π z) (π x),j₀,l₀]
  have v : SeriesTransfer.Short d r X := fun _ y => (OriginalAction.ball ..).mpr (a y)
  obtain ⟨Y,i,g,o⟩ := NormalLists.many (f.room b) f.rigid
    (fun _ e => (OriginalAction.ball ..).mp e) u.alpha v u.normal inX ne c₀ le_rfl (slack b)
  obtain ⟨U,k,m,w⟩ := u.lift_list e i
  have l₁ := moves_size f.time
  refine ⟨x,hx,quiet,U,(show (U.card:ℝ) ≤ moves t by exact_mod_cast k.trans g.le).trans l₁,?_,?_⟩
  · intro z₀ hz
    have e₀ := l₁.trans (WordScales.bound f.time (by norm_num : (2:ℝ) ≤ 999450) (by norm_num))
    exact (m _ hz).trans (by exact_mod_cast e₀)
  intro v hv
  have n₀ : d (π v) ≤ r := (OriginalAction.ball ..).mpr (h v hv)
  obtain ⟨y,j,c₁⟩ := o (π v) (n₀.trans (by omega))
  obtain ⟨a',s',rfl⟩ := w _ j
  exact ⟨a',s',by simpa only [map_commutatorElement,map_mul,map_inv] using c₁⟩
end Growth.ShortNormalTests
end
@[expose] public noncomputable section
namespace Growth.ShortNormalTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V Z P C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
theorem balls (e : Length L) (l : FiniteBalls L) (π : Λ →* G) :
    ∃ B : ℕ → Finset G, Balls L π B := by
  choose F g using l
  refine ⟨fun n => (F n).image π,e,?_⟩
  intro n x
  simp only [mem_image,g]

theorem sizes (f : Marking S n D t) (b : Reserve r n t)
    (e : Balls L π B) (u : scale t 3999999 ≤ Real.log V.card)
    (short : ∀ x ∈ V, ∃ y, L y ≤ 1 ∧ π y = x)
    (h : ∀ y, L y ≤ stepCount t 999460 → π y ∈ S^r) : TwoIntervals.RangeAt B t := by
  have g := slack b
  have s : V ⊆ B 1 := fun x hx => (e.mem _ _).mpr (short x hx)
  have a : B (stepCount t 999450) ⊆ S^D := by
    intro x hx
    obtain ⟨z,l,rfl⟩ := (e.mem _ _).mp hx
    exact f.alphabet.pad (h _ (l.trans (WordScales.order f.time (by norm_num)))) ((by omega : r ≤ n).trans f.inside)
  have v : (V.card:ℝ) ≠ 0 := by
    intro w
    rw [w,Real.log_zero] at u
    exact (scale_pos ..).not_ge u
  refine ⟨u.trans (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm v))
    (by exact_mod_cast card_le_card s)),?_⟩
  exact (Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (e.one _)))
    (show ((B _).card:ℝ) ≤ (S^D).card by exact_mod_cast card_le_card a)).trans f.volume

open FieldAverages
variable {J K : E →L[ℝ] E} {ν : Law E}

theorem excludes [Nontrivial E] (f : Marking S n D t)
    (b : Reserve r n t) (p : 0 < r) (res : ResistantSet.Resistant P t)
    (words : FieldWords L A ν Q J K t)
    (u : Quiet L π A Q X C) (d : Detected L π A t)
    (close : ∀ z, L z ≤ stepCount t 999450 → π z = 1 → ‖op (A z)-1‖ ≤ OrderSearch.precision t)
    (v : scale t 3999999 ≤ Real.log V.card)
    (short : ∀ x ∈ V, ∃ y, L y ≤ 1 ∧ π y = x)
    (h : ∀ y, L y ≤ stepCount t 999460 → π y ∈ S^r) :
    ¬ MatchedLabels.Compatible P L π t := by
  obtain ⟨B,m⟩ := balls words.lawlen words.finite π
  exact res _ _ L π B A ν Q J K words m (sizes f b m v short h)
    (test words d (testers f b p u words.lawlen h) close)
end Growth.ShortNormalTests
end

/- Growth project. Recognition of trivial labels by a commutator on a subspace.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MatrixDetection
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
omit [FiniteDimensional ℝ E]
def twist (g a : Γ) := g⁻¹*(a⁻¹*g*a)

theorem twist_small (U : Γ →* Rot E) (g a : Γ) (T : E →L[ℝ] E) :
    ‖(op (U (twist g a))-1)*T‖ = ‖(op (U g)*op (U a)-op (U a)*op (U g))*T‖ := by
  rw [twist,←op_left (U g),←mul_assoc,mul_sub,mul_one,←map_mul,←map_mul,
    mul_inv_cancel_left,←op_left (U a),←mul_assoc,mul_sub,←map_mul,←map_mul,
    ←map_mul,←map_mul,←mul_assoc a,mul_inv_cancel_left,map_mul,map_mul,
    map_mul,map_mul]

theorem commutes (h : σ (twist g a) = 1) : ⁅σ g,σ a⁆ = 1 := by
  rw [twist,map_mul,map_inv,map_mul,map_mul,map_inv,inv_mul_eq_one,
      mul_assoc,eq_inv_mul_iff_mul_eq] at h
  exact commutatorElement_eq_one_iff_mul_comm.mpr h.symm

def tol : ℝ := 1/100000

theorem budget : 0 < tol := by unfold tol;norm_num

theorem near (y : ‖M‖ ≤ 1) (z : ‖(op Y-M)*P‖ ≤ 2*tol)
    (w : commError P Z ≤ tol) (u : commError M Z ≤ tol) (d : ‖P‖ ≤ 1) :
    ‖(op Y*op Z-op Z*op Y)*P‖ ≤ 7*tol := by
  have a : ‖op Y-M‖ ≤ 2 := by linarith only [norm_sub_le (op Y) M,norm_op Y,y]
  have k : ‖(op Y-M)*(P*op Z-op Z*P)‖ ≤ 2*tol :=
    (norm_mul_le _ _).trans (mul_le_mul a w (norm_nonneg _) (by norm_num))
  have c : ‖(M*op Z-op Z*M)*P‖ ≤ tol :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) d).trans u)
  have e : (op Y*op Z-op Z*op Y)*P =
      ((op Y-M)*P*op Z-op Z*((op Y-M)*P))-
      (op Y-M)*(P*op Z-op Z*P)+(M*op Z-op Z*M)*P := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) k)) c).trans ?_
  rw [op_right,op_left]
  linarith only [z]
end Growth.MatrixDetection
end
@[expose] public noncomputable section
namespace Growth.MatrixDetection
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
omit [FiniteDimensional ℝ E]
theorem quiet (a : ‖(op Z-1)*T‖ ≤ tol) (b : ‖(op Z-1)*op Y*T‖ ≤ tol) :
    ‖(op Y*op Z-op Z*op Y)*T‖ ≤ 2*tol := by
  rw [show (op Y*op Z-op Z*op Y)*T =
    op Y*((op Z-1)*T)-(op Z-1)*op Y*T by noncomm_ring]
  exact (norm_sub_le _ _).trans (by rw [op_left,two_mul];exact add_le_add a b)

theorem both (e : P+T = H) (c : ‖P‖ ≤ 1) (s : ‖M‖ ≤ 1)
    (z : ‖(op (U g)-M)*P‖ ≤ 2*tol)
    (w : commError P (U a) ≤ tol) (u : commError M (U a) ≤ tol)
    (p : ‖(op (U a)-1)*T‖ ≤ tol) (q : ‖(op (U a)-1)*op (U g)*T‖ ≤ tol) :
    ‖(op (U (twist g a))-1)*H‖ ≤ 1/1000 := by
  rw [twist_small,←e,mul_add]
  refine (norm_add_le _ _).trans ((add_le_add (near s z w u c) (quiet p q)).trans ?_)
  norm_num [tol]
end Growth.MatrixDetection
end
@[expose] public noncomputable section
namespace Growth.MatrixDetection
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
omit [FiniteDimensional ℝ E]
def Sees (U : Γ →* Rot E) (σ : Γ →* G) (H : E →L[ℝ] E) (F : Finset Γ) (m : ℕ) :=
  ∀ a ∈ F^m, ‖(op (U a)-1)*H‖ ≤ 1/1000 → σ a = 1

structure Family (σ : Γ →* G) (C : Finset G) (F : Finset Γ) : Prop where
  image : F.image σ = C
  normal : (gen C).Normal
  active : gen C ≠ ⊥

theorem detect (f : Marking S n D t) (b : ShortNormalTests.Reserve r n t) (p : 0 < r)
    (j : Family σ C Y₀) (short : C ⊆ S^r) (word : σ g ∈ S^r)
    (see : Sees U σ H F k)
    (e : P+T = H) (c : ‖P‖ ≤ 1) (s : ‖M‖ ≤ 1)
    (z : ‖(op (U g)-M)*P‖ ≤ 2*tol)
    (l : ∀ a ∈ Y₀, twist g a ∈ F^k)
    (w : ∀ a ∈ Y₀, commError P (U a) ≤ tol)
    (u : ∀ a ∈ Y₀, commError M (U a) ≤ tol)
    (quiet : ∀ a ∈ Y₀, ‖(op (U a)-1)*T‖ ≤ tol)
    (after : ∀ a ∈ Y₀, ‖(op (U a)-1)*op (U g)*T‖ ≤ tol) :
    σ g = 1 := by
  by_contra ne
  obtain ⟨y,h,g₀⟩ := ShortNormalTests.range f b p short j.normal j.active word ne
  rw [←j.image] at h
  obtain ⟨a,v,rfl⟩ := mem_image.mp h
  exact g₀ (commutes (see _ (l a v) (both e c s z (w _ v) (u _ v) (quiet _ v) (after _ v))))
end Growth.MatrixDetection
end
@[expose] public noncomputable section
namespace Growth.MatrixDetection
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
omit [FiniteDimensional ℝ E]
theorem shift (p : ‖(op Z-1)*op Y*T‖ ≤ tol/2)
    (q : commError T (U b) ≤ tol/4) :
    ‖(op Z-1)*op (Y*U b)*T‖ ≤ tol := by
  have c : ‖(op Z-1)*op Y*(T*op (U b)-op (U b)*T)‖ ≤ 2*(tol/4) :=
    (norm_mul_le _ _).trans (mul_le_mul (by rw [op_right];exact offset_two Z)
      q (norm_nonneg _) (by norm_num))
  rw [map_mul,show (op Z-1)*(op Y*op (U b))*T =
    (op Z-1)*op Y*T*op (U b)-(op Z-1)*op Y*(T*op (U b)-op (U b)*T) by noncomm_ring]
  refine (norm_sub_le _ _).trans ?_
  rw [op_right]
  linarith only [c,p]

theorem detected (f : Marking S n D t) (b : ShortNormalTests.Reserve r n t) (p : 0 < r)
    (j : Family σ C Y₀) (short : C ⊆ S^r) (word : σ (g*a) ∈ S^r)
    (see : Sees U σ H F k)
    (e : P+T = H) (c : ‖P‖ ≤ 1)
    (z : ‖(op (U (g*a))-1)*P‖ ≤ 2*tol)
    (l : ∀ y ∈ Y₀, twist (g*a) y ∈ F^k)
    (w : ∀ y ∈ Y₀, commError P (U y) ≤ tol)
    (quiet : ∀ y ∈ Y₀, ‖(op (U y)-1)*T‖ ≤ tol)
    (after : ∀ y ∈ Y₀, ‖(op (U y)-1)*op (U g)*T‖ ≤ tol/2)
    (q : commError T (U a) ≤ tol/4) :
    σ (g*a) = 1 := by
  refine detect f b p j short word see e c (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)) z l w ?_ quiet ?_
  · intro y _
    simpa only [commError,one_mul,mul_one,sub_self,norm_zero] using budget.le
  intro y hy
  rw [map_mul]
  exact shift (after _ hy) q
end Growth.MatrixDetection
end

/- Growth project. Apply the separation obstruction to a finite alphabet.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FiniteAlphabet
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V Z P C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests FieldAverages MomentBase
open BGT.Gap.Power.Rotations.Front.Moving
open RestrictInner
variable {F : Finset Λ} {J K : E →L[ℝ] E} {ν : Law E} {R₁ R₂ : Finset G}
structure Code (F : Finset Λ) (d : gen F → ℕ) : Prop where
  length : Length d
  finite : FiniteBalls d
  ball : ∀ x : gen F, ∀ m, d x ≤ m ↔ x.val ∈ F^m

theorem code (f : Alphabet F) : ∃ d, Code F d := by
  let _ : DecidableEq (gen F) := fun x y => Classical.propDecidable (x=y)
  have a := ActionMarking.alphabet f
  have b := full_gen F
  have h := OriginalAction.metric a b
  refine ⟨_,⟨h.one,h.mul,h.inv⟩,?_,?_⟩
  · exact fun n => ⟨(generators F)^n,fun z => (OriginalAction.ball a b).symm⟩
  intro x m
  rw [OriginalAction.ball]
  have g : ((generators F)^m).image (gen F).subtype = F^m := by
    rw [image_pow,ActionMarking.back]
  rw [←g]
  exact ⟨fun u => mem_image_of_mem _ u,fun v => by
    obtain ⟨y,l,e⟩ := mem_image.mp v
    exact (show y=x from Subtype.ext e) ▸ l⟩

variable {d : gen F → ℕ}

theorem Code.letter (f : Code F d) {x : Λ} (e : x ∈ F) :
    ∃ y : gen F, d y ≤ 1 ∧ y.val = x :=
  ⟨⟨_,BGT.Gap.letter e⟩,(f.ball _ _).mpr (by rw [pow_one];exact e),rfl⟩

theorem Code.translate (f : Code F d) (q : R₁ ⊆ R₂) (p : R₁.Nonempty)
    (r : (R₂.card:ℝ) ≤ Real.exp (scale t 3500000)*R₁.card)
    (u : ∀ y ∈ R₁, ∃ z ∈ F, π z = x*y) :
    MatchedLabels.Compatible R₂ d (π.comp (gen F).subtype) t := by
  choose v i e using fun y : ↥R₁ => u y.val y.prop
  choose w l a using fun y => f.letter (i y)
  refine ⟨↥R₁,inferInstance,p.to_subtype,⟨Subtype.val,Subtype.val_injective⟩,w,x,
    fun y => q y.prop,by rwa [Fintype.card_coe],l,?_⟩
  intro y
  change π (w y).val = _
  rw [a]
  exact e y
end Growth.FiniteAlphabet
end
@[expose] public noncomputable section
namespace Growth.FiniteAlphabet
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V Z P C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests FieldAverages MomentBase
open BGT.Gap.Power.Rotations.Front.Moving
open RestrictInner
variable {F : Finset Λ} {J K : E →L[ℝ] E} {ν : Law E} {R₁ R₂ : Finset G}
structure Weights (F : Finset Λ) (A : Λ →* Rot E) (Q : Submodule ℝ E)
    (J K : E →L[ℝ] E) (ν : Law E) (t : ℝ) : Prop where
  alpha : Alphabet F
  size : Size t (Module.finrank ℝ E)
  high : 10^90 ≤ t
  small : dR Q ≤ scale t 2999800
  units : ScalarList J K
  central : ∀ z ∈ F, Commute J (op (A z)) ∧ Commute K (op (A z))
  short : ∀ i ∈ ν.atoms, ∃ z ∈ F, A z = i.2
  moments : LeftMoments ν Q J K (Steps t 450000) (OrderSearch.precision t)
  field : forbidden J K Q = Q

variable {d : gen F → ℕ}

theorem Weights.comm (w : Weights F A Q J K ν t)
    (m : ℕ) (x : Λ) (p : x ∈ F^m) :
    Commute J (op (A x)) ∧ Commute K (op (A x)) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at p
    rw [p,map_one,map_one]
    exact ⟨Commute.one_right _,Commute.one_right _⟩
  | succ m ih =>
    rw [pow_succ] at p
    obtain ⟨x,h,y,i,rfl⟩ := mem_mul.mp p
    obtain ⟨a,b⟩ := ih _ h
    obtain ⟨c,d⟩ := w.central _ i
    rw [map_mul,map_mul]
    exact ⟨a.mul_right c,b.mul_right d⟩

theorem Weights.words (w : Weights F A Q J K ν t) (f : Code F d) :
    FieldWords d (A.comp (gen F).subtype) ν Q J K t := by
  have u (x : gen F) := w.comm _ _ ((f.ball x _).mp (le_refl (d x)))
  refine ⟨⟨f.length,w.size,w.high,w.small,w.units,fun x => (u x).1,?_,w.moments⟩,
    fun x => (u x).2,w.field,f.finite⟩
  intro i h
  obtain ⟨x,p,e⟩ := w.short _ h
  obtain ⟨y,l,rfl⟩ := f.letter p
  exact ⟨y,l,e⟩
end Growth.FiniteAlphabet
end
@[expose] public noncomputable section
namespace Growth.FiniteAlphabet
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Finset Subgroup KernelCover LengthSections SeriesTransfer NormalLists
open LabelCaps LogCosts WordScales TraceWords StrongSeparation LabelBalls
open OrderWindow OrderSum
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 930000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Λ E : Type} [Group G] [Group Λ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S X V Z P C : Finset G}
  {L : Λ → ℕ} {π : Λ →* G} {A : Λ →* Rot E} {Q : Submodule ℝ E}
  {B : ℕ → Finset G} {x y : G} {z : Λ} {k w n i j R D r : ℕ} {t : ℝ}
open ShortNormalTests FieldAverages MomentBase
open BGT.Gap.Power.Rotations.Front.Moving
open RestrictInner
variable {F : Finset Λ} {J K : E →L[ℝ] E} {ν : Law E} {R₁ R₂ : Finset G}
structure Anchors (F : Finset Λ) (π : Λ →* G) (A : Λ →* Rot E)
    (Q : Submodule ℝ E) (X C : Finset G) : Prop where
  alpha : Alphabet X
  short : ∀ x ∈ X, ∃ y ∈ F, π y = x
  normal : (gen X).Normal
  sub : gen C ≤ gen X
  tests : ∀ c ∈ C, ∃ y ∈ F, π y = c ∧ ∀ x ∈ Q, ‖A y x-x‖ ≤ 1/10^11*‖x‖
  entire : (gen C).Normal
  live : gen C ≠ ⊥

omit [FiniteDimensional ℝ E] in
theorem Anchors.quiet (u : Anchors F π A Q X C) {d : gen F → ℕ} (f : Code F d) :
    Quiet d (π.comp (gen F).subtype) (A.comp (gen F).subtype) Q X C := by
  refine ⟨u.alpha,?_,u.normal,u.sub,?_,u.entire,u.live⟩
  · intro x h
    obtain ⟨z,l,e⟩ := u.short _ h
    obtain ⟨y,r,rfl⟩ := f.letter l
    exact ⟨y,r,e⟩
  intro x h
  obtain ⟨z,l,e,g⟩ := u.tests _ h
  obtain ⟨y,r,rfl⟩ := f.letter l
  exact ⟨y,r,e,g⟩

def Match (F : Finset Λ) (π : Λ →* G) (P : Finset G) (t : ℝ) : Prop :=
  ∃ R : Finset G, R ⊆ P ∧ R.Nonempty ∧ (P.card:ℝ) ≤ Real.exp (scale t 3500000)*R.card ∧
    ∃ x : G, ∀ y ∈ R, ∃ z ∈ F, π z = x*y

theorem excludes [Nontrivial E] (f : Marking S n D t)
    (b : ShortNormalTests.Reserve r n t) (p : 0 < r)
    (res : ResistantSet.Resistant P t)
    (w : Weights F A Q J K ν t) (u : Anchors F π A Q X C)
    (d : ∀ z ∈ F^stepCount t 999480, ‖op (A z)-1‖ ≤ 1/100000 → π z = 1)
    (close : ∀ z ∈ F^stepCount t 999450, π z = 1 → ‖op (A z)-1‖ ≤ OrderSearch.precision t)
    (v : scale t 3999999 ≤ Real.log V.card)
    (short : ∀ x ∈ V, ∃ y ∈ F, π y = x)
    (h : ∀ y ∈ F^stepCount t 999460, π y ∈ S^r)
    (m : Match F π P t) : False := by
  obtain ⟨l,c⟩ := code w.alpha
  obtain ⟨R,i,o,a,x,y⟩ := m
  refine ShortNormalTests.excludes f b p res (w.words c) (u.quiet c)
    (fun z g => d _ ((c.ball z _).mp g))
    (fun z g => close _ ((c.ball z _).mp g)) v ?_
    (fun z g => h _ ((c.ball z _).mp g)) (c.translate i o a y)
  intro x hx
  obtain ⟨z,r,e⟩ := short x hx
  obtain ⟨z',r',rfl⟩ := c.letter r
  exact ⟨z',r',e⟩
end Growth.FiniteAlphabet
end

/- Growth project. Product length and tracking for the combined alphabet.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MovingLetters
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
omit [FiniteDimensional ℝ E]
open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Λ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
def Slide (R F W : Finset Γ) (i e : ℕ) : Prop :=
  ∀ a ∈ R^i, ∀ y ∈ F, a⁻¹*y*a ∈ W^e

theorem Slide.conjugate (s : Slide R₀ F W₀ i e) (b : a ∈ R₀^i)
    (u : g ∈ F^q) : a⁻¹*g*a ∈ W₀^(e*q) := by
  induction q generalizing g with
  | zero =>
    rw [pow_zero,mem_one] at u
    simp [u]
  | succ q ih =>
    rw [pow_succ] at u
    obtain ⟨x,l,y,z,rfl⟩ := mem_mul.mp u
    rw [Nat.mul_succ]
    simpa only [mul_assoc,mul_inv_cancel_left] using BGT.Walks.mem_power (ih l) (s _ b _ z)

theorem Slide.single (s : Slide R₀ F W₀ i e) (h : Alphabet R₀)
    (u : g ∈ F^q) : g ∈ W₀^(e*q) := by
  simpa using s.conjugate (one_mem_pow h.unit) u

theorem rotate (sa : Alphabet R₀) (wa : Alphabet W₀)
    (s : Slide R₀ F W₀ (w*n) e)
    (form : ∀ x ∈ Ω, ι x ∈ R₀^w ∨ ι x ∈ F^q)
    (u : z ∈ Ω^i) (d : i ≤ n) :
    ∃ a ∈ R₀^(w*i), ∃ b ∈ W₀^(e*q*i), ι z = a*b := by
  induction i generalizing z with
  | zero =>
    rw [pow_zero,mem_one] at u
    exact ⟨1,one_mem_pow sa.unit,1,one_mem_pow wa.unit,by simp [u]⟩
  | succ i ih =>
    rw [pow_succ'] at u
    obtain ⟨x,v,y,l,rfl⟩ := mem_mul.mp u
    obtain ⟨a,g,b,r,m⟩ := ih l (by omega)
    rw [map_mul,m,Nat.mul_succ,Nat.mul_succ]
    rcases form _ v with u|u
    · exact ⟨ι x*a,by rw [Nat.add_comm];exact BGT.Walks.mem_power u g,
        _,wa.pad r (Nat.le_add_right _ _),(mul_assoc ..).symm⟩
    have k := s.conjugate (sa.pad g (Nat.mul_le_mul_left _ (by omega))) u
    exact ⟨a,sa.pad g (Nat.le_add_right _ _),(a⁻¹*ι x*a)*b,
      by rw [Nat.add_comm];exact BGT.Walks.mem_power k r,by simp only [mul_assoc,mul_inv_cancel_left]⟩
end Growth.MovingLetters
end
@[expose] public noncomputable section
namespace Growth.MovingLetters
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
omit [FiniteDimensional ℝ E]
open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Λ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
theorem twist_in (sa : Alphabet R₀) (wa : Alphabet W₀)
    (s : Slide R₀ F W₀ i e) (u : g ∈ F^p)
    (v : a ∈ R₀^i) (l : b ∈ W₀^j) :
    twist (a*b) g ∈ W₀^(2*j+2*(e*p)) := by
  have q := (wa.power _).inv _ (s.conjugate v u)
  rw [mul_inv_rev,mul_inv_rev,inv_inv] at q
  have z := BGT.Walks.mem_power ((wa.power _).inv _ l)
    (BGT.Walks.mem_power q (BGT.Walks.mem_power l (s.single sa u)))
  rw [show 2*j+2*(e*p)=j+(e*p+(j+e*p)) by omega]
  simpa only [twist,mul_inv_rev,mul_assoc] using z

theorem advance (U : Γ →* Rot E) (T : E →L[ℝ] E) (Y₀ : Finset Γ)
    (h : ∀ a ∈ Y₀, commError T (U a) ≤ ε) (l : g ∈ Y₀^j) :
    commError T (U g) ≤ j*ε := by
  induction j generalizing g with
  | zero =>
    rw [pow_zero,mem_one] at l
    simp [l,commError]
  | succ j ih =>
    rw [pow_succ] at l
    obtain ⟨x,u,y,v,rfl⟩ := mem_mul.mp l
    rw [map_mul,commError,map_mul,show T*(op (U x)*op (U y))-op (U x)*op (U y)*T =
      (T*op (U x)-op (U x)*T)*op (U y)+op (U x)*(T*op (U y)-op (U y)*T) by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    rw [op_right,op_left,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih u) (h _ v)
end Growth.MovingLetters
end
@[expose] public noncomputable section
namespace Growth.MovingLetters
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
omit [FiniteDimensional ℝ E]
open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Λ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
def Track (f : F₀ →ₗᵢ[ℝ] E) (Y : Rot E) (X : Rot F₀) (ε : ℝ) :=
  ∀ v, ‖Y (f v)-f (X v)‖ ≤ ε*‖v‖

theorem Track.mul {X X' : Rot F₀} (s : Track f Y X ε)
    (u : Track f Z X' δ) : Track f (Y*Z) (X*X') (ε+δ) := by
  intro v
  change ‖Y (Z (f v))-f (X (X' v))‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y (f (X' v))) _).trans ?_
  rw [←map_sub,Y.norm_map,add_mul,add_comm (ε*_)]
  exact add_le_add (u _) (by simpa only [X'.norm_map] using s (X' v))

theorem Track.inv {X : Rot F₀} (s : Track f Y X ε) : Track f Y⁻¹ X⁻¹ ε := by
  intro v
  rw [←Y.norm_map (Y⁻¹ (f v)-_),map_sub]
  have a := s (X⁻¹ v)
  change ‖Y (f (X.symm v))-f (X (X.symm v))‖ ≤ ε*‖X.symm v‖ at a
  rw [X.apply_symm_apply,X.symm.norm_map,norm_sub_rev] at a
  change ‖Y (Y.symm (f v))-Y (f (X.symm v))‖ ≤ _
  rw [Y.apply_symm_apply]
  exact a

theorem Track.relax {X : Rot F₀} (s : Track f Y X ε)
    (h : ε ≤ δ) : Track f Y X δ :=
  fun v => (s v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem tracks (s : ∀ x ∈ Ω, Track f (U (ι x)) (V₀ x) ε)
    (g : z ∈ Ω^i) : Track f (U (ι z)) (V₀ z) (i*ε) := by
  induction i generalizing z with
  | zero =>
    rw [pow_zero,mem_one] at g
    simp [g,Track]
  | succ i ih =>
    rw [pow_succ] at g
    obtain ⟨x,u,y,v,rfl⟩ := mem_mul.mp g
    rw [map_mul,map_mul,map_mul,Nat.cast_succ,add_mul,one_mul]
    exact (ih u).mul (s _ v)

theorem Track.close {X : Rot F₀} (s : Track f Y X ε) (g : ‖op Y-1‖ ≤ δ) (p : 0 ≤ ε) :
    ‖op X-1‖ ≤ ε+δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg p ((norm_nonneg _).trans g)) fun v => ?_
  change ‖X v-v‖ ≤ _
  rw [←f.norm_map (X v-v),map_sub,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y (f v)) _).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev];exact s _
  have b := ((op Y-1).le_opNorm (f v)).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _))
  rw [f.norm_map] at b
  exact b
end Growth.MovingLetters
end
@[expose] public noncomputable section
namespace Growth.MovingLetters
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
omit [FiniteDimensional ℝ E]
open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Λ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
def Projects (f : F₀ →ₗᵢ[ℝ] E) (P : E →L[ℝ] E) :=
  ‖P‖ ≤ 1 ∧ ∀ v, ∃ x, f x = P v

theorem Track.back {X : Rot F₀} (s : Track f Y X ε) (c : Projects f P)
    (g : ‖op X-1‖ ≤ δ) (p : 0 ≤ ε) :
    ‖(op Y-1)*P‖ ≤ ε+δ := by
  have l := add_nonneg p ((norm_nonneg _).trans g)
  refine ContinuousLinearMap.opNorm_le_bound _ l fun v => ?_
  obtain ⟨x,e⟩ := c.2 v
  have b : ‖x‖ ≤ ‖v‖ := by
    rw [←f.norm_map x,e]
    exact (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) c.1)
  change ‖Y (P v)-P v‖ ≤ _
  rw [←e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b l)
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (X x)) _).trans (add_le_add (s _) ?_)
  rw [←map_sub,f.norm_map]
  exact ((op X-1).le_opNorm x).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _))

theorem Track.on_part {X : Rot F₀} (s : Track f Y X ε) (g : ‖(op Y-1)*P‖ ≤ δ)
    {x : F₀} (h : P (f x) = f x) :
    ‖X x-x‖ ≤ (ε+δ)*‖x‖ := by
  rw [←f.norm_map (X x-x),map_sub,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y (f x)) _).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev];exact s _
  have b := (((op Y-1)*P).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _))
  change ‖Y (P (f x))-P (f x)‖ ≤ _ at b
  rwa [h,f.norm_map] at b
end Growth.MovingLetters
end
@[expose] public noncomputable section
namespace Growth.MovingLetters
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
omit [FiniteDimensional ℝ E]
open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Λ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
theorem apply_test (m : Marking S n D t) (b : ShortNormalTests.Reserve r n t)
    (u : 0 < r) (j : Family σ C Y₀) (short : C ⊆ S^r)
    (word : σ (ι z) ∈ S^r)
    (sa : Alphabet R₀) (wa : Alphabet W₀)
    (sl : Slide R₀ F W₀ (w*i) e)
    (form : ∀ x ∈ Ω, ι x ∈ R₀^w ∨ ι x ∈ F^q)
    (tests : Y₀ ⊆ F^p) (mem : z ∈ Ω^i)
    (see : Sees U σ H W₀ k) (span : 2*(e*q*i)+2*(e*p) ≤ k)
    (split : P+T = H) (pr : Projects f P)
    (tr : Track f (U (ι z)) (V₀ z) ε) (p₀ : 0 ≤ ε) (err : ε ≤ tol)
    (near : ‖op (V₀ z)-1‖ ≤ 1/100000)
    (almost : ∀ y ∈ W₀, commError P (U y) ≤ δ ∧ commError T (U y) ≤ δ)
    (act : ∀ y ∈ Y₀, ∀ a ∈ R₀^(w*i), ‖(op (U y)-1)*op (U a)*T‖ ≤ tol/2)
    (enough : ((e*p:ℕ):ℝ)*δ ≤ tol) (extra : ((e*q*i:ℕ):ℝ)*δ ≤ tol/4) :
    σ (ι z) = 1 := by
  have g := tr.back pr near p₀
  change ‖(op (U (ι z))-1)*P‖ ≤ ε+tol at g
  obtain ⟨a,h,d,v,y⟩ := rotate sa wa sl form mem le_rfl
  rw [y] at word g ⊢
  refine MatrixDetection.detected m b u j short word see split pr.1
    (g.trans (by linarith only [err])) ?_ ?_ ?_ (fun x l => act x l a h)
    ((advance U T W₀ (fun x l => (almost _ l).2) v).trans extra)
  · exact fun x l => wa.pad (twist_in sa wa sl (tests l) h v) span
  · exact fun x l => (advance U P W₀ (fun y t => (almost _ t).1)
      (sl.single sa (tests l))).trans enough
  intro x l
  have b₁ := act _ l _ (one_mem_pow sa.unit)
  rw [map_one,map_one,mul_one] at b₁
  exact b₁.trans (by linarith only [MatrixDetection.budget])

theorem compress {h₀ : ℕ} (l : R₀ ⊆ F^h₀) :
    R₀^j ⊆ F^(h₀*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro z hz
    rw [pow_succ] at hz
    obtain ⟨x,b,y,c,rfl⟩ := mem_mul.mp hz
    rw [Nat.mul_succ]
    exact BGT.Walks.mem_power (ih b) (l c)
end Growth.MovingLetters
end
@[expose] public noncomputable section
namespace Growth.MovingLetters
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
omit [FiniteDimensional ℝ E]
open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Λ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
theorem lift_length (l : ∀ x ∈ Ω, ι x ∈ R₀^w) (h : z ∈ Ω^i) :
    ι z ∈ R₀^(w*i) := by
  apply compress (R₀:=Ω.image ι) (j:=i)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact l _ hx
  rw [←image_pow]
  exact mem_image_of_mem _ h

theorem close (tr : ∀ y ∈ Ω, Track f (U (ι y)) (V₀ y) ε)
    (p : 0 ≤ ε) (l : ∀ x ∈ Ω, ι x ∈ R₀^w)
    (s : Alphabet R₀) (d : w*i ≤ k)
    (h : ∀ x ∈ R₀^k, σ x = 1 → ‖op (U x)-1‖ ≤ δ)
    (hi : i*ε+δ ≤ OrderSearch.precision t) (m : z ∈ Ω^i)
    (e : (σ.comp ι) z = 1) :
    ‖op (V₀ z)-1‖ ≤ OrderSearch.precision t :=
  ((tracks tr m).close (h _ (s.pad (lift_length l m) d) e)
    (mul_nonneg (Nat.cast_nonneg _) p)).trans hi
end Growth.MovingLetters
end
