/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirtyFourthBands
public import PowerGap.FrontJoinedLaw
public import PowerGap.ScoreOdds
public import PowerGap.MeanVariance
public import PowerGap.AscentCost
public import PowerGap.PowerPhase

/-! FrontThirtyFourthWindowPair -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Two simultaneous word-length constraints permit conjugation by external short words. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E]

/-- A normal word of length at most n, with both its individual conjugators and
its total word in D of length at most n*q. -/
def normalRange (D T : Finset (Rot E)) (q n : ℕ) :=
  (D^(n*q)).filter (AtMost (D^(n*q)) T n)

theorem in_range :
    X ∈ normalRange D T q n ↔ X ∈ D^(n*q) ∧ AtMost (D^(n*q)) T n X :=
  mem_filter

theorem range_one (one : 1 ∈ D) (T : Finset (Rot E)) (q n : ℕ) :
    1 ∈ normalRange D T q n :=
  in_range.mpr ⟨one_mem_pow one,AtMost.one _ _ _⟩

theorem range_letter (one : 1 ∈ D) (sub : T ⊆ D^q) :
    T ⊆ normalRange D T q 1 := by
  intro V h
  rw [in_range,one_mul]
  exact ⟨sub h,AtMost.letter (one_mem_pow one) h le_rfl⟩

theorem range_le (one : 1 ∈ D) (le : n ≤ m) :
    normalRange D T q n ⊆ normalRange D T q m := by
  intro Y y
  obtain ⟨i,h⟩ := in_range.mp y
  have r := pow_subset_pow_right one (Nat.mul_le_mul_right q le)
  exact in_range.mpr ⟨r i,h.weaken le r⟩

theorem range_inv (sym : D⁻¹ = D) (v : X ∈ normalRange D T q n) :
    X⁻¹ ∈ normalRange D T q n :=
  in_range.mpr ⟨word_inv sym (in_range.mp v).1,(in_range.mp v).2.inv⟩

theorem range_mul (one : 1 ∈ D) (v : X ∈ normalRange D T q n)
    (w : Y ∈ normalRange D T q k) : X*Y ∈ normalRange D T q (n+k) := by
  obtain ⟨i,h⟩ := in_range.mp v
  obtain ⟨j,l⟩ := in_range.mp w
  rw [in_range,add_mul]
  constructor
  · rw [pow_add];exact mul_mem_mul i j
  exact (h.weaken le_rfl (pow_subset_pow_right one (Nat.le_add_right _ _))).mul
    (l.weaken le_rfl (pow_subset_pow_right one (Nat.le_add_left _ _)))

end

/-! External conjugation and taking powers in the simultaneous range. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E]

theorem range_act (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q n) (y : Y ∈ D^(m*q)) :
    Y*X*Y⁻¹ ∈ normalRange D T q (n+2*m) := by
  obtain ⟨a,j,h,w⟩ := in_range.mp x
  rw [in_range,add_mul,mul_assoc]
  constructor
  · rw [show n*q+2*(m*q)=m*q+n*q+m*q by omega,pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul y a) (word_inv sym y)
  exact ⟨j,by omega,w.lift one y (by omega)⟩

theorem range_pow (one : 1 ∈ D) (x : X ∈ normalRange D T q n) (k : ℕ) :
    X^k ∈ normalRange D T q (k*n) := by
  induction k with
  | zero => rw [pow_zero];exact range_one one _ _ _
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact range_mul one ih x

theorem range_normal (one : 1 ∈ D) (x : X ∈ normalRange D T (reachField η (tower t 26638940)) n)
    (big : 120000000 ≤ t) (l : n ≤ heightN t 26601440) :
    AtMost (D^windowN t 26604773 η) T (heightN t 26601440) X :=
  (in_range.mp x).2.weaken l (pow_subset_pow_right one
    (Nat.mul_le_mul_right _ (l.trans (height_le big (by decide)))))

end

/-! A maximum separated set with the matching operator cover. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)]

structure BestNet (D A : Finset (Rot E)) (δ : ℝ) : Prop where
  sub : A ⊆ D
  sep : UDSeparated A δ
  cover : UDMesh D A δ
  bound : ∀ F ⊆ D, UDSeparated F δ → F.card ≤ A.card

theorem best_net (D : Finset (Rot E)) (p : 0 ≤ δ) : ∃ A, BestNet D A δ := by
  classical
  let s := D.powerset.filter (fun u => UDSeparated u δ)
  have ne : s.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [UDSeparated]⟩⟩
  obtain ⟨A,a,h⟩ := exists_max_image s Finset.card ne
  obtain ⟨inD,sep⟩ := mem_filter.mp a
  have sub := mem_powerset.mp inD
  have bound : ∀ F ⊆ D, UDSeparated F δ → F.card ≤ A.card :=
    fun F f g => h F (mem_filter.mpr ⟨mem_powerset.mpr f,g⟩)
  refine ⟨A,sub,sep,?_,bound⟩
  intro X x
  by_contra! far
  have miss : X ∉ A := by
    intro i
    have f := far _ i
    rw [ud,sub_self,norm_zero] at f
    exact p.not_gt f
  have v : UDSeparated (insert X A) δ := by
    intro Y y Z z d
    rcases mem_insert.mp y with rfl|y' <;> rcases mem_insert.mp z with rfl|z'
    · exact (d rfl).elim
    · exact far _ z'
    · rw [ud,norm_sub_rev];exact far _ y'
    exact sep _ y' _ z' d
  have l := bound _ (insert_subset x sub) v
  rw [card_insert_of_notMem miss] at l
  omega

theorem BestNet.positive (a : BestNet D A₁ δ) (p : D.Nonempty) : 0 < A₁.card := by
  obtain ⟨Y,h⟩ := p
  obtain ⟨X,x,_⟩ := a.cover _ h
  exact card_pos.mpr ⟨X,x⟩

end

/-! A uniform polynomial ceiling on the number of bits at the chosen fine resolution. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)] in
theorem range_volume (big : 120000000 ≤ t) (g : ProbeSpace t)
    (dim : finrank ℝ E ≤ t^74350000) (ap : UDSeparated A₁ (2*gridTheta t)) :
    A₁.card ≤ 2^(t^177000000) := by
  have p : 0 < gridTheta t := inv_pos.mpr (tower_pos _ _)
  have h := (grid_fit big g).2.2
  have v : 1+gridTheta t ≤ (2:ℝ)^(t^26594773)*gridTheta t := by linarith only [h]
  have c := ball_count A₁ (fun x => op x) p v (fun x _ => norm_op x)
    (fun x i y j e => (two_mul _).symm.le.trans (ap _ i _ j e).le)
  rw [BGT.Walks.end_dim] at c
  refine c.trans (Nat.pow_le_pow_right (by decide) ?_)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 2)).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega : 0 < t) (by decide)

end

/-! An interval with a small relative increase of the packing price. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem slow_double (H : ℕ → ℕ) (pk : 0 < k) (s : ℕ)
    (step : ∀ i < k, (k+1)*H (s+i) ≤ k*H (s+i+1)) :
    2*H s ≤ H (s+k) := by
  have h (i : ℕ) (l : i ≤ k) :
      k*H s+i*H s ≤ k*H (s+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := ih (by omega)
      have b : H s ≤ H (s+i) :=
        Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans a) pk
      rw [Nat.succ_mul,Nat.add_succ]
      refine le_trans ?_ (step i l)
      rw [Nat.succ_mul,← add_assoc]
      exact Nat.add_le_add a b
  apply Nat.le_of_mul_le_mul_left _ pk
  rw [← mul_assoc,mul_comm k, mul_assoc,two_mul]
  exact h k le_rfl

theorem slow_interval (H : ℕ → ℕ) (pk : 0 < k) (p : 0 < H 0)
    (ceiling : H (m*k) < 2^m) :
    ∃ i < m*k, k*H (i+1) ≤ (k+1)*H i := by
  by_contra! loss
  have h (j : ℕ) (l : j ≤ m) : 2^j ≤ H (j*k) := by
    induction j with
    | zero => simpa using (show 1 ≤ H 0 from p)
    | succ j ih =>
      rw [pow_succ',Nat.succ_mul j]
      refine (Nat.mul_le_mul_left 2 (ih (by omega))).trans (slow_double H pk _ ?_)
      intro i a
      have b := Nat.mul_le_mul_right k l
      rw [Nat.succ_mul] at b
      exact (loss _ ((Nat.add_lt_add_left a _).trans_le b)).le
  exact ceiling.not_ge (h m le_rfl)

end

/-! A sufficiently long interval with explicit endpoints and a polynomial relative saving. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def expandAt (t : ℕ) := heightN t 240000
def testCount (t : ℕ) := t^26355940

theorem span_window (t : ℕ) :
    expandAt t^(t^2*testCount t) = heightN t 26595942 := by
  rw [expandAt,heightN,heightN,testCount,← pow_mul,← pow_add,← pow_add]

theorem cost_under (g : ProbeSpace t) :
    t^177000000 < 2^(t^2) := by
  have b := g.large
  have u : 0 < 177000000 := by decide
  refine (Nat.pow_lt_pow_left (Nat.lt_two_pow_self : t < 2^t) u.ne').trans_le ?_
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem slow_window (g : ProbeSpace t) (f : ℕ → ℕ) (pos : 0 < f 1)
    (cap : ∀ m, f m ≤ t^177000000) :
    ∃ n : ℕ, 0 < n ∧ expandAt t*n ≤ heightN t 26595942 ∧
      testCount t*f (expandAt t*n) ≤ (testCount t+1)*f n := by
  have b := g.large
  let H := fun i : ℕ => f (expandAt t^i)
  have q : 0 < expandAt t := height_pos _ _
  obtain ⟨i,a,r⟩ := slow_interval H (by unfold testCount;positivity : 0 < testCount t)
    (by simpa [H] using pos) ((cap _).trans_lt (cost_under g))
  refine ⟨expandAt t^i,pow_pos q _,?_,?_⟩
  · rw [← pow_succ',← span_window]
    exact Nat.pow_le_pow_right q a
  rw [← pow_succ']
  exact r

end

/-! The two maximum packings at a scale where the number of bits changes slowly. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

structure RangePair (D T : Finset (Rot E)) (q t n : ℕ)
    (A C : Finset (Rot E)) : Prop where
  pos : 0 < n
  span : expandAt t*n ≤ heightN t 26595944
  small : BestNet (normalRange D T q n) A (2*gridTheta t)
  large : BestNet (normalRange D T q (expandAt t*n)) C (2*gridTheta t)
  bits : finrank ℝ E*t^27187900 ≤ Nat.log 2 A.card
  slow : testCount t*Nat.log 2 C.card ≤ (testCount t+1)*Nat.log 2 A.card

omit [FiniteDimensional ℝ E] in
theorem BestNet.enough (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sub : T ⊆ D^q) (a : UDSeparated T (1/20000))
    (size : 2^(finrank ℝ E*t^27187900) < T.card) (p : 0 < n)
    (net : BestNet (normalRange D T q n) A₁ (2*gridTheta t)) :
    finrank ℝ E*t^27187900 ≤ Nat.log 2 A₁.card := by
  have low := (grid_fit big g).1
  have ap : UDSeparated T (2*gridTheta t) := by
    intro X x Y y d
    exact lt_trans (by linarith only [low]) (a _ x _ y d)
  have h := size.trans_le (net.bound T ((range_letter one sub).trans (range_le one p)) ap)
  have pos := lt_trans (by positivity : 0 < (2:ℕ)^(finrank ℝ E*t^27187900)) h
  exact (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr h.le

omit [DecidableEq (Rot E)] in
theorem BestNet.ceiling (big : 120000000 ≤ t) (g : ProbeSpace t)
    (dim : finrank ℝ E ≤ t^74350000)
    (net : BestNet D A₁ (2*gridTheta t)) :
    Nat.log 2 A₁.card ≤ t^177000000 := by
  have b := range_volume big g dim net.sep
  exact (Nat.log_mono_right b).trans_eq (Nat.log_pow (by decide) _)

end

/-! Extraction of a scale and a common rounding set from the input field data. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldDesign.pair (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) :
    ∃ n A C, expandAt t*n ≤ heightN t 26595942 ∧ RangePair (relatives s B) T (reachField η (tower t 26638940)) t n A C := by
  let q := reachField η (tower t 26638940)
  let D := relatives s B
  have one : 1 ∈ D := rel_one z.ne
  have p : 0 ≤ 2*gridTheta t := by unfold gridTheta; have := tower_pos t 26593107; positivity
  choose F h using (fun j : ℕ => best_net (normalRange D T q j) p)
  have sub : T ⊆ D^q := m.words.trans (pow_subset_pow_right one z.short_to_law)
  have u (j : ℕ) (p : 0 < j) := (h j).enough z.big g one sub m.apart m.many p
  have tp : 0 < t := by have := z.big;omega
  have dp : 0 < finrank ℝ E := lt_of_le_of_lt (Nat.zero_le _) z.high
  obtain ⟨n,pn,l,v⟩ := slow_window g (fun j => Nat.log 2 (F j).card)
    (lt_of_lt_of_le (by positivity) (u 1 (by decide))) (fun j => (h j).ceiling z.big g z.dim)
  exact ⟨n,F n,F (expandAt t*n),l,pn,l.trans (height_le z.big (by decide)),h _,h _,u n pn,v⟩

/-! A second interval separated from the first by a prescribed factor. -/

theorem FieldDesign.later_pair (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n) (sn : expandAt t*n ≤ heightN t 26595942) :
    ∃ l A C, heightN t 26120000*n ≤ l ∧ RangePair (relatives s B) T (reachField η (tower t 26638940)) t l A C := by
  let q := reachField η (tower t 26638940)
  let D := relatives s B
  have one : 1 ∈ D := rel_one z.ne
  have p : 0 ≤ 2*gridTheta t := by unfold gridTheta; have := tower_pos t 26593107; positivity
  choose F h using (fun j : ℕ => best_net (normalRange D T q j) p)
  have sub : T ⊆ D^q := m.words.trans (pow_subset_pow_right one z.short_to_law)
  have u (j : ℕ) (p : 0 < j) := (h j).enough z.big g one sub m.apart m.many p
  have tp : 0 < t := by have := z.big;omega
  have dp : 0 < finrank ℝ E := lt_of_le_of_lt (Nat.zero_le _) z.high
  let e := heightN t 26120000*n
  have ep : 0 < e := Nat.mul_pos (height_pos _ _) pn
  obtain ⟨k,pk,l,v⟩ := slow_window g (fun j => Nat.log 2 (F (j*e)).card)
    (lt_of_lt_of_le (by positivity) (u (1*e) (by simpa using ep)))
    (fun j => (h _).ceiling z.big g z.dim)
  have b := z.big
  have w : n ≤ heightN t 26595942 := le_trans (Nat.le_mul_of_pos_left _ (height_pos _ _)) sn
  have ep₁ : e ≤ heightN t 26595943 := by
    refine (Nat.mul_le_mul (height_le b (by decide : 26120000 ≤ 26595942)) w).trans ?_
    rw [← sq]
    exact height_raise b (by decide) (by omega)
  have span : expandAt t*(k*e) ≤ heightN t 26595944 := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul (l.trans (height_le b (by decide : 26595942 ≤ 26595943))) ep₁).trans ?_
    rw [← sq]
    exact height_raise b (by decide) (by omega)
  rw [mul_assoc (expandAt t)] at v
  exact ⟨k*e,F (k*e),F (expandAt t*(k*e)),Nat.le_mul_of_pos_left e pk,
    Nat.mul_pos pk ep,span,h _,h _,u _ (Nat.mul_pos pk ep),v⟩

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthSeedScreen -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! A gap above one quarter for the mean of projections. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem slice_gap {ι : Type} [Fintype ι] {val₀ : ι → ℝ}
    (gp : 0 < δ) (fit : (Fintype.card ι:ℝ)*δ ≤ 1/4)
    (nn : ∀ i, 0 ≤ val₀ i) (tr : ∑ i, val₀ i ≤ (m:ℝ)) :
    ∃ s : Finset ι, s.card ≤ 4*m ∧ Separated s val₀ δ ∧ ∀ i ∉ s, |val₀ i| ≤ 1/2 := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => val₀ i-1/4) gp
  let s : Finset ι := {i | 1/4+x < val₀ i}
  have low (i) (p : i ∉ s) : val₀ i ≤ 1/4+x :=
    le_of_not_gt (fun e => p (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (h : i ∈ s) : 1/4+x+δ ≤ val₀ i := by
    have a := (mem_filter.mp h).2
    rcases gap i with y|y <;> linarith
  refine ⟨s,?_,?_,?_⟩
  · have u : (s.card:ℝ)*(1/4) ≤ m := by
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun i a => by linarith only [high i a,xp,gp])).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => nn i)).trans tr)
    exact_mod_cast (show (s.card:ℝ) ≤ 4*m by linarith only [u])
  · intro i hi j hj
    exact le_trans (by linarith only [high i hi,low j hj] : δ ≤ val₀ i-val₀ j) (le_abs_self _)
  intro i hi
  rw [abs_of_nonneg (nn i)]
  linarith only [low _ hi,bound,fit]

end

/-! Exact commutation and spectral control on the complement of the selected upper space. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem axis_orthogonal_op (P : Submodule ℝ E) :
    Pᗮ.starProjection = 1-P.starProjection := by
  ext x
  exact starProjection_orthogonal_val x

theorem upper_comm (h : Diagonal e₀ M val₀) (sep : Separated s₀ val₀ δ)
    (p : 0 < δ) (c : M*N=N*M) :
    (axis e₀ s₀)ᗮ.starProjection * N = N * (axis e₀ s₀)ᗮ.starProjection := by
  have v := h.cut (X:=N) (e:=0) sep p (by rw [c,sub_self,norm_zero])
  have g : (axis e₀ s₀).starProjection*N=N*(axis e₀ s₀).starProjection := by
    rw [mul_zero,mul_zero] at v
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm v (norm_nonneg _)))
  rw [axis_orthogonal_op,sub_mul,mul_sub,one_mul,mul_one,g]

theorem lower_cut (h : Diagonal e₀ M val₀) (sep : Separated s₀ val₀ δ)
    (p : 0 < δ) (l : ∀ i ∉ s₀, |val₀ i| ≤ 1/2) :
    ‖M*(axis e₀ s₀)ᗮ.starProjection‖ ≤ 1/2 := by
  have a := h.residual s₀ 0 (by norm_num : (0:ℝ) ≤ 1/2) (by simpa using l)
  rw [zero_smul,sub_zero,upper_comm h sep p rfl] at a
  exact a

theorem fixed_orthogonal (h : Fixed D id P.starProjection ε) :
    Fixed D id Pᗮ.starProjection ε := by
  intro U u
  rw [commError,axis_orthogonal_op,sub_mul,mul_sub,mul_one,one_mul,sub_sub_sub_cancel_left,
    norm_sub_rev]
  exact h _ u

end

/-! A large projection on which the averaged exceptional projection has norm at most one half. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

structure Screen (Q P : Submodule ℝ E) (μ : Law E) : Prop where
  rk : finrank ℝ Pᗮ ≤ 4*finrank ℝ Q
  reduce : ∀ N, μ.mean (tilted Q)*N = N*μ.mean (tilted Q) →
    P.starProjection*N = N*P.starProjection
  small : ‖μ.mean (tilted Q)*P.starProjection‖ ≤ 1/2

theorem screen_exists (μ : Law E) (Q : Submodule ℝ E)
    (gp : 0 < δ) (fit : dR E*δ ≤ 1/4)
    (fix : Fixed D id (μ.mean (tilted Q)) ε)
    (room : dR E^2*(δ⁻¹*ε) ≤ a) :
    ∃ P, Screen Q P μ ∧ Fixed D id P.starProjection a := by
  obtain ⟨f,v,h⟩ := exists_diagonal (tilted_symmetric μ Q)
  have tr := trace_tilt_mean Q μ
  rw [realTr_basis f] at tr
  simp only [diag_entry h] at tr
  have nn (i) : 0 ≤ v i := by
    rw [← diag_entry h,real_inner_comm]
    simp only [Law.mean,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right,
      tilted_inner]
    exact sum_nonneg fun j hj => mul_nonneg (μ.pos j hj) (sq_nonneg _)
  obtain ⟨u,s,c,l⟩ := slice_gap gp (by rw [Fintype.card_fin];exact fit) nn tr
  refine ⟨(axis f u)ᗮ,⟨?_,fun N e => upper_comm h c gp e,lower_cut h c gp l⟩,
    fixed_orthogonal ?_⟩
  · rw [orthogonal_orthogonal,axis_rank]
    exact s
  intro X x
  have w := h.cut (X:=op X) c gp (fix _ x)
  rw [Fintype.card_fin] at w
  exact w.trans room

end

/-! An estimate on the good columns of every conjugate transfers to the selected projection. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem Screen.absorb (s : Screen Q P μ) (h : ‖M*(1-μ.mean (tilted Q))‖ ≤ ε) :
    ‖M*P.starProjection‖ ≤ 2*ε := by
  let Z := μ.mean (tilted Q)
  let R := P.starProjection
  have c : R*Z = Z*R := s.reduce _ rfl
  have p : R*R=R := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)
  have r : ‖R‖ ≤ 1 := by simpa [R,tilted] using tilted_bound P 1
  have b := (norm_mul_le (M*R) (Z*R)).trans
    (mul_le_mul_of_nonneg_left s.small (norm_nonneg _))
  rw [← mul_assoc, mul_assoc M R, c, mul_assoc M, mul_assoc Z,p] at b
  have a : ‖M*(1-Z)*R‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) r).trans h)
  have e : M*R=M*(1-Z)*R+M*(Z*R) := by
    rw [mul_sub,mul_one,sub_mul,mul_assoc M Z,sub_add_cancel]
  have n : ‖M*R‖ ≤ ‖M*(1-Z)*R‖+‖M*(Z*R)‖ := (congrArg norm e).le.trans (norm_add_le _ _)
  change ‖M*R‖ ≤ 2*ε
  linarith only [a,b,n]

end

/-! A transfer estimate for operators that almost commute with the averaging support. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem screen_column (x : ‖M*Qᗮ.starProjection‖ ≤ a) (y : commError M X ≤ b) :
    ‖M*tilted Qᗮ X‖ ≤ a+b := by
  have p : ‖Qᗮ.starProjection‖ ≤ 1 := by simpa [tilted] using tilted_bound Qᗮ 1
  have g := (norm_mul_le (M*op X-op X*M) Qᗮ.starProjection).trans
    ((mul_le_of_le_one_right (norm_nonneg _) p).trans y)
  rw [sub_mul,mul_assoc (op X)] at g
  rw [tilted,← mul_assoc,← mul_assoc,op_right]
  refine (norm_le_norm_add_norm_sub (op X*(M*Qᗮ.starProjection))
    (M*op X*Qᗮ.starProjection)).trans ?_
  rw [op_left]
  rw [norm_sub_rev]
  exact add_le_add x g

theorem Screen.transfer (s : Screen Q P μ) (x : ‖M*Qᗮ.starProjection‖ ≤ a)
    (y : ∀ i ∈ μ.atoms, commError M i.2 ≤ b) :
    ‖M*P.starProjection‖ ≤ 2*(a+b) := by
  have e : 1-μ.mean (tilted Q)=μ.mean (tilted Qᗮ) := by
    rw [sub_eq_iff_eq_add',Law.mean,Law.mean,← sum_add_distrib]
    simp only [← smul_add,split_tilt,← sum_smul,μ.total,one_smul]
  refine s.absorb ?_
  rw [e,Law.mean,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ μ.atoms, μ.mass i*(a+b) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (μ.pos i hi)]
      exact mul_le_mul_of_nonneg_left (screen_column x (y i hi)) (μ.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,μ.total,one_mul]

end

/-! A common precision for two levels of averaging within the slow interval. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def sideSteps (t d : ℕ) :=
  heightN t 40000*(t^27187999*d^2+0+1)

theorem side_steps (big : 120000000 ≤ t) (dim : d ≤ t^74350000) :
    sideSteps t d ≤ heightN t 60000 := by
  have h : 6000001 ≤ t := by omega
  have c : t^27187999*d^2+0+1 ≤ heightN t 40000 := by
    rw [← Nat.cast_le (α:=ℝ),height_cast]
    obtain ⟨p,m,_⟩ := pair_room big
    have one : 2 ≤ pairScale t := by linarith
    have a := (show (d:ℝ) ≤ power t 74350000 from Nat.cast_le.mpr dim).trans m
    have c := ((power_mono h (by decide : 27187999 ≤ (74350000:ℕ)))).trans m
    have q : 1 ≤ pairScale t := by linarith
    rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow d]
    calc
      _ ≤ pairScale t*(pairScale t)^2+1 :=
        add_le_add (mul_le_mul c (pow_le_pow_left₀ (by positivity) a _) (by positivity)
          (zero_le_one.trans q)) le_rfl
      _ ≤ pairScale t ^ 4 := by
        rw [← pow_succ' _ 2,show (2:ℕ)+1=3 by decide,pow_succ' _ 3]
        linarith only [one_le_pow₀ q (n:=3),
          mul_le_mul_of_nonneg_right one (show 0 ≤ pairScale t^3 by positivity)]
      _ ≤ _ := tower_raise h (by decide) (by omega)
  refine (Nat.mul_le_mul_left (heightN t 40000) c).trans ?_
  rw [← sq]
  exact height_raise big (by decide) (by omega)

theorem side_length (big : 120000000 ≤ t) (dim : d ≤ t^74350000)
    (k n q : ℕ) (min : 60000 ≤ k) (next : k < j) :
    heightN t k*n*q * sideSteps t d ≤ heightN t j*n*q := by
  rw [show heightN t k*n*q*sideSteps t d=heightN t k*sideSteps t d*n*q by ring]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  refine (Nat.mul_le_mul_left _ ((side_steps big dim).trans (height_le big min))).trans ?_
  rw [← sq]
  exact height_raise big next (by omega)

end

/-! A short averaging law at any of the intermediate lengths. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def sideErr (t : ℕ) := (tower t 40000)⁻¹

theorem side_law (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74350000)
    (one : 1 ∈ D) (n q : ℕ) (lo : 60000 ≤ k) (hi : k < j) :
    ∃ μ, LawWords μ D (heightN t j*n*q) ∧
      μ.Compares (D^(heightN t k*n*q)) (sideErr t) (sideErr t) (sideErr t) := by
  have h : 6000001 ≤ t := by omega
  let c := tower t 40000
  let e := c⁻¹
  have cp : 0 < c := tower_pos _ _
  have ep : 0 < e := inv_pos.mpr cp
  have le : e ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big h _ (by decide)))
  have a : (tower t 27187998)⁻¹ ≤ e := inv_anti₀ cp (tower_mono h (by decide))
  have b : 1 ≤ (heightN t 40000:ℝ)*e := by
    rw [height_cast];exact (mul_inv_cancel₀ cp.ne').symm.le
  obtain ⟨μ,w,m⟩ := short_law (q:=sideSteps t (finrank ℝ E)) (a:=0)
    (D^(heightN t k*n*q)) ep ep (orient_box big a le) b le_rfl
  rw [pow_zero,inv_one,mul_one] at m
  refine ⟨μ,?_,m⟩
  intro r hr
  obtain ⟨a,v⟩ := mem_marks.mp (w hr)
  rw [← pow_mul] at v
  exact pow_subset_pow_right one ((Nat.mul_le_mul_left _ a).trans (side_length big dim k n q lo hi)) v

end

/-! Spending the precision of the first average on a spectral gap. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem side_accuracy (big : 120000000 ≤ t) :
    2*sideErr t+(1+sideErr t)*(2*sideErr t)+2*sideErr t ≤ 8*sideErr t := by
  have a : sideErr t ≤ 1 :=
    inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big (by omega : 6000001 ≤ t) _ (by decide)))
  have b : 0 ≤ sideErr t := inv_nonneg.mpr (tower_pos _ _).le
  linarith only [mul_le_mul_of_nonneg_right a b]

theorem side_price (big : 120000000 ≤ t) (dim : d ≤ t^74350000) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(8*sideErr t)) ≤ (tower t 10000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big dim (by decide : 3 < 20000)
    (by norm_num : (8:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(8*sideErr t))=
    (8*(d:ℝ)^2)*(tower t 20000*sideErr t) by ring]
  refine le_trans ?_ (inv_step big (by decide : 10000 ≤ 20000))
  unfold sideErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  exact (mul_le_mul_of_nonneg_right k (inv_pos.mpr (tower_pos t 40000)).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by decide) (by omega))

end

/-! The trace deficit of the selected projection is negligible relative to dimension. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem Screen.rank (v : Screen Q P μ)
    (big : 120000000 ≤ t) (low : t^73899000 < finrank ℝ E)
    (rk : finrank ℝ Q ≤ t^73825000) :
    finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E := by
  have tp : 0 < t := by omega
  refine (Nat.mul_le_mul_right _ (v.rk.trans (Nat.mul_le_mul (by omega : 4 ≤ t) rk))).trans ?_
  rw [← pow_succ',← pow_add]
  exact (Nat.pow_le_pow_right tp (by decide)).trans low.le

theorem screen_trace (v : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) :
    (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E := by
  have h : realTr Pᗮ.starProjection ≤ dR Pᗮ := by
    simpa only [dR,tilted,inv_one,map_one,one_mul,mul_one] using trace_tilt Pᗮ 1
  rw [axis_orthogonal_op,map_sub,realTr_one] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^70000)).trans ?_
  unfold dR
  exact_mod_cast v

end

/-! Choosing a large subspace for the projected energy increment. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

structure Shield (D : Finset (Rot E)) (t n q : ℕ) (Q P : Submodule ℝ E) : Prop where
  rk : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E
  fix : Fixed (D^(heightN t 70000*n*q)) id P.starProjection (tower t 10000)⁻¹
  lift : ∃ μ, Screen Q P μ ∧ LawWords μ D (heightN t 80000*n*q)

theorem FieldDesign.shield (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (n q : ℕ) :
    ∃ P, Shield (relatives s B) t n q Q P := by
  obtain ⟨μ,supp,u⟩ := side_law z.big z.dim (rel_one z.ne) n q
    (by decide : 60000 ≤ 70000) (by decide : 70000 < 80000)
  have ep : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have fix := tilted_fix Q u ep ep
  obtain ⟨fit,room⟩ := side_price z.big z.dim
  obtain ⟨P,w,f⟩ := screen_exists μ Q (inv_pos.mpr (tower_pos t 20000)) fit
    (ε:=8*sideErr t) (D:=(relatives s B)^(heightN t 70000*n*q))
    (fun _ h => (fix _ h).trans (side_accuracy z.big)) room
  exact ⟨P,w.rank z.big z.high m.rank,f,μ,w,supp⟩

theorem Shield.trace (v : Shield D t n q Q P) :
    (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E :=
  screen_trace v.rk

theorem Shield.transfer (v : Shield D t n q Q P) (x : ‖M*Qᗮ.starProjection‖ ≤ a)
    (y : Fixed (D^(heightN t 80000*n*q)) id M b) :
    ‖M*P.starProjection‖ ≤ 2*(a+b) := by
  obtain ⟨μ,scr,supp⟩ := v.lift
  exact scr.transfer x fun _ hi => y _ (supp _ hi)

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthTwirlShield -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! The two-sided conjugation operator for arbitrary contractions. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

def carryOp (M : E →L[ℝ] E) (U : Rot E) : E →L[ℝ] E :=
  op U*M*op U⁻¹

omit [FiniteDimensional ℝ E] in
theorem carryOp_bound (a : ‖M‖ ≤ 1) (U : Rot E) : ‖carryOp M U‖ ≤ 1 := by
  rw [carryOp,op_right,op_left];exact a

theorem carryOp_change (a : ‖M‖ ≤ 1) (U V : Rot E)
    (h : ‖op U-op V‖ ≤ ρ) : ‖carryOp M U - carryOp M V‖ ≤ 2*ρ := by
  have g : ‖op U⁻¹ - op V⁻¹‖ ≤ ρ := by
    change ‖op U.symm-op V.symm‖ ≤ ρ
    rw [← counit,← counit,← map_sub,adjoint.norm_map]
    exact h
  have e : carryOp M U-carryOp M V = (op U-op V)*M*op U⁻¹ +
      op V*(M*(op U⁻¹-op V⁻¹)) := by
    rw [carryOp,carryOp,sub_mul,sub_mul,← mul_assoc,mul_sub]
    abel
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [op_right]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) a).trans h)
  rw [op_left]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans g)

omit [FiniteDimensional ℝ E] in
theorem carryOp_shift (M : E →L[ℝ] E) (V U : Rot E) :
    carryOp M (V*U) = op V * carryOp M U * op V⁻¹ := by
  simp only [carryOp,mul_inv_rev,map_mul,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem carryOp_mean (law : Law E) (M : E →L[ℝ] E) (V : Rot E) :
    law.mean (fun U => carryOp M (V*U)) =
      op V * law.mean (carryOp M) * op V⁻¹ := by
  simp only [Law.mean,carryOp_shift,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem carryOp_fix (a : ‖M‖ ≤ 1)
    (h : law.Compares A₁ ρ ε ε) (p : 0 ≤ ρ) (q : 0 ≤ ε) :
    Fixed A₁ id (law.mean (carryOp M)) (2*ε+(1+ε)*(2*ρ)+2*ε) := by
  intro V hv
  have b :
      ‖law.mean (fun U => carryOp M (V*U))-law.mean (carryOp M)‖ ≤
        2*ε+(1+ε)*(2*ρ)+2*ε := by
    refine opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
    have u (U) : ‖carryOp M U z‖ ≤ 1 := (le_opNorm _ _).trans
      ((mul_le_of_le_one_right (by positivity) hz.le).trans (carryOp_bound a U))
    have g (U W : Rot E) (d : ‖op U - op W‖ ≤ ρ) :
        ‖carryOp M U z-carryOp M W z‖ ≤ 2*ρ := by
      rw [← sub_apply]
      exact (le_opNorm _ _).trans
        ((mul_le_of_le_one_right (by positivity) hz.le).trans (carryOp_change a U W d))
    simpa only [Law.mean,_root_.sum_apply,smul_apply,sub_apply] using
      h.vector q hv (f := fun U => carryOp M U z) u g (by positivity)
  rw [carryOp_mean,← op_right V,sub_mul,mul_assoc _ (op V⁻¹),← map_mul,inv_mul_cancel,
    map_one,mul_one,norm_sub_rev] at b
  exact b

end

/-! Conjugation by a ratio of two independent rotations with the same distribution. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

def twirl (μ : Law E) (M : E →L[ℝ] E) :=
  μ.mean (carryOp (μ.mean fun V => carryOp M V⁻¹))

omit [FiniteDimensional ℝ E] in
theorem twirl_contract (μ : Law E) (u : ‖M‖ ≤ 1) : ‖twirl μ M‖ ≤ 1 :=
  mean_norm μ (carryOp_bound (mean_norm μ fun _ => carryOp_bound u _))

theorem twirl_fix (u : ‖M‖ ≤ 1)
    (big : 120000000 ≤ t)
    (h : μ.Compares A₁ (sideErr t) (sideErr t) (sideErr t)) :
    Fixed A₁ id (twirl μ M) (8*sideErr t) := by
  have e : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have z : ‖μ.mean (fun V => carryOp M V⁻¹)‖ ≤ 1 :=
    mean_norm μ fun _ => carryOp_bound u _
  exact fun _ hv => (carryOp_fix z h e e _ hv).trans (side_accuracy big)

omit [FiniteDimensional ℝ E] in
theorem twirl_expand (μ : Law E) (M : E →L[ℝ] E) :
    twirl μ M = μ.mean fun U => μ.mean fun V => carryOp M (U*V⁻¹) := by
  simp only [twirl,Law.mean,carryOp,mul_inv_rev,map_mul,mul_assoc,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]

end

/-! Expressing matrix entries of a conjugate as sums of degree two tests. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem carry_entry (e : OrthonormalBasis (Fin n) ℝ E) (M : E →L[ℝ] E)
    (x y : E) (U : Rot E) :
    ⟪carryOp M U x,y⟫ =
      ∑ i, testProd ![e i,M (e i)] ![x,y] U := by
  change ⟪U (M (U.symm x)),y⟫ = _
  rw [← e.sum_repr' (U.symm x)]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,testProd,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  refine sum_congr rfl fun i _ => ?_
  rw [← U.inner_map_map (e i) (U.symm x),U.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
theorem carry_average (e : OrthonormalBasis (Fin n) ℝ E) (M : E →L[ℝ] E)
    (x y : E) (law : Law E) (f : Rot E → Rot E) :
    ⟪law.mean (fun U => carryOp M (f U)) x,y⟫ =
      ∑ i, law.mean (fun U => testProd ![e i,M (e i)] ![x,y] (f U)) := by
  simp only [Law.mean,_root_.sum_apply,smul_apply,sum_inner,real_inner_smul_left,
    carry_entry e,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]

end

/-! Second moment comparison implies commutation in operator norm. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem LeftMoments.degree_two (f : LeftMoments law Q J K k δ)
    (q : 2 ≤ k) (v : Admissible Q J K X) (u : ‖M‖ ≤ 1)
    (p : 0 ≤ δ) :
    commError (law.mean (carryOp M)) X ≤ dR E*δ := by
  let e := stdOrthonormalBasis ℝ E
  rw [commError_as_conjugate,← carryOp_mean]
  unfold dR
  refine opNorm_le_of_unit_norm (by positivity) fun x nx => norm_from_tests _ fun y ny => ?_
  rw [sub_apply,inner_sub_left,carry_average e M x y law (fun U => U),carry_average e M x y law (fun U => X*U),← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin (finrank ℝ E), δ := by
      apply sum_le_sum
      intro i _
      have h := (e.orthonormal.norm_eq_one i).le
      refine le_trans (le_abs_self _) (f X v (Ω:=Fin 2) (by simpa only [Fintype.card_fin] using q)
        ![e i,M (e i)] ![x,y] ?_ ?_)
      · intro j
        fin_cases j
        · exact h
        exact mesh_contract u h
      intro j
      fin_cases j
      · exact nx.le
      exact ny
    _ = _ := by simp

end

/-! Removing the auxiliary mean for an already almost invariant operator. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E] in
theorem mean_carry_close (w : LawWords law D n) (u : Fixed (D^n) id M ε) :
    ‖M-law.mean (carryOp M)‖ ≤ ε := by
  have e : M = ∑ i ∈ law.atoms, law.mass i • M := by
    rw [← sum_smul,law.total,one_smul]
  unfold Law.mean
  conv_lhs => arg 1;lhs;rw [e]
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ law.atoms, law.mass i*ε := by
      refine sum_le_sum fun i hi => ?_
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (law.pos i hi)]
      have b : commError M i.2 ≤ ε := u _ (w i hi)
      rw [commError_as_conjugate] at b
      exact mul_le_mul_of_nonneg_left b (law.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,law.total,one_mul]

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem carry_perturb (v : commError N X ≤ a) (w : ‖M-N‖ ≤ b) :
    commError M X ≤ a+2*b := by
  have p : ‖(M-N)*op X-op X*(M-N)‖ ≤ 2*b := by
    refine (norm_sub_le _ _).trans ?_
    rw [op_right,op_left,two_mul]
    exact add_le_add w w
  unfold commError at *
  refine (norm_le_norm_add_norm_sub (N*op X-op X*N) (M*op X-op X*M)).trans (add_le_add v ?_)
  rw [norm_sub_rev]
  rw [sub_mul,mul_sub] at p
  convert p using 2
  abel

end

/-! Testing commutation against all field rotations fixing the exceptional space pointwise. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldDesign.admissible_error (m : FieldDesign t p D T J K Q law η)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (u : ‖M‖ ≤ 1)
    (fix : Fixed (D^n) id M ε)
    (le : reachField η (tower t 26638940) ≤ n) (v : Admissible Q J K X) :
    commError M X ≤ dR E*(tower t 26628940)⁻¹+2*ε := by
  have w : LawWords law D n := fun _ h =>
    pow_subset_pow_right one le (m.atom one h)
  have q : 2 ≤ t^13343000 := le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) _)
  exact carry_perturb (m.test.degree_two q v u (inv_pos.mpr (tower_pos _ _)).le)
    (mean_carry_close w fix)

end

/-! Selecting a scalar from a possibly nonunit vector, and bounding its error at one point. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem line_fit (s : ScalarList J K) (h : y ∈ fieldLine J K x)
    (n : ‖x‖ = 1) (m : ‖y‖ ≤ 1) :
    ∃ M, LineScalar J K M ∧ M x = y ∧ ‖M‖ ≤ 1 := by
  obtain ⟨l,u,r,v,rfl⟩ := mem_sup.mp h
  obtain ⟨i,h₁,j,h₂,rfl⟩ := mem_sup.mp u
  obtain ⟨k,h₃,g,h₄,rfl⟩ := mem_sup.mp v
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp h₁
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp h₂
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp h₃
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp h₄
  let M := a • (1:E →L[ℝ] E)+b • J+c • K+d • (J*K)
  have w : M x = a • x + b • J x + (c • K x + d • J (K x)) := by
    rw [← add_assoc]
    rfl
  refine ⟨M,⟨a,b,c,d,rfl⟩,w,?_⟩
  rw [← w] at m
  obtain ⟨q,p,e⟩ : Scaled M := s.scaled a b c d
  have id : ‖M x‖^2 = q := by
    rw [← real_inner_self_eq_norm_sq,← M.adjoint_inner_left]
    change ⟪(adjoint M * M) x,x⟫ = q
    rw [e,smul_apply,real_inner_smul_left]
    change q*⟪x,x⟫ = q
    rw [real_inner_self_eq_norm_sq,n,one_pow,mul_one]
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,← norm_gram,e,norm_smul,Real.norm_of_nonneg p,← id]
  refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans (pow_le_one₀ (norm_nonneg _) m)
  exact opNorm_le_bound _ zero_le_one fun z => by simp

theorem sign_distance (r : x ∈ P) (n : ‖x‖ = 1)
    (h : commError M (negateOn P) ≤ a) :
    ‖M x-P.starProjection (M x)‖ ≤ a := by
  have v : M x-P.starProjection (M x) = Pᗮ.starProjection (M x) := by
    rw [sub_eq_iff_eq_add',starProjection_add_starProjection_orthogonal]
  have t : ‖M (negateOn P x)-negateOn P (M x)‖ ≤ a :=
    ((M*op (negateOn P)-op (negateOn P)*M).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) n.le).trans h)
  rw [negateOn_flip r,map_neg,negateOn,reflection_apply,two_smul] at t
  rw [show -M x-(Pᗮ.starProjection (M x)+Pᗮ.starProjection (M x)-M x) = -((2:ℝ) • Pᗮ.starProjection (M x))
    by rw [two_smul];abel,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at t
  rw [v]
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans t

end

/-! Field transitivity transports the one-point approximation to every good direction. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem restrict_op (p : 0 ≤ a) (u : ∀ x ∈ Q, ‖x‖ = 1 → ‖M x‖ ≤ a) :
    ‖M*Q.starProjection‖ ≤ a := by
  have z : ‖M.comp Q.subtypeL‖ ≤ a :=
    opNorm_le_of_unit_norm p fun x hx => u _ x.prop hx
  apply opNorm_le_of_unit_norm p
  intro x hx
  exact ((M.comp Q.subtypeL).le_opNorm ⟨Q.starProjection x,starProjection_apply_mem _ _⟩).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((Q.norm_starProjection_apply_le x).trans hx.le)).trans z)

theorem scalar_approx (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (u : ‖M‖ ≤ 1) (p : 0 ≤ a)
    (v : ∀ X, Admissible Q J K X → commError M X ≤ a) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ ‖(M-N)*Qᗮ.starProjection‖ ≤ 2*a := by
  obtain ⟨x,h,n⟩ := perp_unit (P:=Q) (by omega)
  let F := fieldLine J K x
  have fx : x ∈ F := (scalar_one J K).line x
  have sm := sign_distance fx n (v _ (field_sign s (field_free (Q:=Q) s (by rwa [f]))))
  obtain ⟨N,l,k,d⟩ := line_fit s (starProjection_apply_mem F (M x)) n
    ((F.norm_starProjection_apply_le _).trans (mesh_contract u n.le))
  refine ⟨N,l,d,restrict_op (by positivity) ?_⟩
  intro y g e
  obtain ⟨U,t,rfl⟩ := good_transitive s f dim h g (n.trans e.symm)
  have b : ‖M (U x)-U (M x)‖ ≤ a :=
    ((M*op U-op U*M).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) n.le).trans (v _ t))
  have j : N (U x) = U (N x) := DFunLike.congr_fun (l.comm t.left t.right) x
  rw [sub_apply,j,k,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (M x)) _).trans (add_le_add b ?_)
  rw [← map_sub,U.norm_map]
  exact sm

end

/-! Transferring scalar approximation through the averaged projection. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem comm_shift (k : N*op X = op X*N) :
    commError (M-N) X = commError M X := by
  rw [commError,commError,sub_mul,mul_sub,k,sub_sub_sub_cancel_right]

theorem Shield.scalar (v : Shield (relatives s B) t n (reachField η (tower t 26638940)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n) (u : ‖M‖ ≤ 1) (ep : 0 ≤ ε)
    (fix : Fixed ((relatives s B)^(heightN t 80000*n*reachField η (tower t 26638940))) id M ε) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ ‖(M-N)*P.starProjection‖ ≤
      2*(2*(dR E*(tower t 26628940)⁻¹+2*ε)+ε) := by
  have h := (pulse_ranks z.big z.high.le m.rank).1
  have k (X : Rot E) := m.admissible_error (X:=X) z.big (rel_one z.ne) u fix
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (height_pos _ _) r))
  have p : 0 ≤ dR E*(tower t 26628940)⁻¹+2*ε := by
    have := tower_pos t 26628940
    unfold dR
    positivity
  obtain ⟨N,l,g,a⟩ := scalar_approx z.units m.field (by omega) u p k
  refine ⟨N,l,g,v.transfer a ?_⟩
  intro X h
  rw [id_eq,comm_shift (l.comm (word_central z.left h) (word_central z.right h))]
  exact fix _ h

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthStrongLaw -/

/-! A more accurate average for the short words and one spectral cut for both errors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def earlySteps (t d : ℕ) :=
  heightN t 26020000*(t^27187999*d^2+0+1)

def earlyErr (t : ℕ) := (tower t 26020000)⁻¹

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem early_length {d : ℕ} (big : 120000000 ≤ t) (dim : d ≤ t^74350000) (n q : ℕ) :
    heightN t 150000*n*q * earlySteps t d ≤ heightN t 26120000*n*q := by
  have h : t^27187999*d^2+0+1 ≤ heightN t 26020000 :=
    le_trans (Nat.le_mul_of_pos_left _ (height_pos t 40000))
      ((side_steps big dim).trans (height_le big (by decide)))
  have e : earlySteps t d ≤ heightN t 26021000 := by
    refine (Nat.mul_le_mul_left (heightN t 26020000) h).trans ?_
    rw [← sq]
    exact height_raise big (by decide) (by omega)
  rw [show heightN t 150000*n*q*earlySteps t d=heightN t 150000*earlySteps t d*n*q by ring]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  refine (Nat.mul_le_mul (height_le big (by decide : 150000 ≤ 26021000)) e).trans ?_
  rw [← sq]
  exact height_raise big (by decide) (by omega)

theorem early_law (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^74350000)
    (one : 1 ∈ D) (n q : ℕ) :
    ∃ μ, LawWords μ D (heightN t 26120000*n*q) ∧
      μ.Compares (D^(heightN t 150000*n*q)) (earlyErr t) (earlyErr t) (earlyErr t) := by
  have h : 6000001 ≤ t := by omega
  let c := tower t 26020000
  let e := c⁻¹
  have cp : 0 < c := tower_pos _ _
  have ep : 0 < e := inv_pos.mpr cp
  have le : e ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big h _ (by decide)))
  have a : (tower t 27187998)⁻¹ ≤ e := inv_anti₀ cp (tower_mono h (by decide))
  have b : 1 ≤ (heightN t 26020000:ℝ)*e := by
    rw [height_cast];exact (mul_inv_cancel₀ cp.ne').symm.le
  obtain ⟨μ,w,m⟩ := short_law (q:=earlySteps t (finrank ℝ E)) (a:=0)
    (D^(heightN t 150000*n*q)) ep ep (orient_box big a le) b le_rfl
  rw [pow_zero,inv_one,mul_one] at m
  refine ⟨μ,?_,m⟩
  intro r hr
  obtain ⟨a,v⟩ := mem_marks.mp (w hr)
  rw [← pow_mul] at v
  exact pow_subset_pow_right one ((Nat.mul_le_mul_left _ a).trans (early_length big dim n q)) v

section
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {d : ℕ}

theorem early_accuracy (big : 120000000 ≤ t) :
    2*earlyErr t+(1+earlyErr t)*(2*earlyErr t)+2*earlyErr t ≤ 8*earlyErr t := by
  have a : earlyErr t ≤ 1 :=
    inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big (by omega : 6000001 ≤ t) _ (by decide)))
  have b : 0 ≤ earlyErr t := inv_nonneg.mpr (tower_pos _ _).le
  linarith only [mul_le_mul_of_nonneg_right a b]

theorem broad_price (big : 120000000 ≤ t) (dim : d ≤ t^74350000) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(24*sideErr t)) ≤ (tower t 10000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big dim (by decide : 3 < 20000)
    (by norm_num : (24:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(24*sideErr t))=
    (24*(d:ℝ)^2)*(tower t 20000*sideErr t) by ring]
  refine le_trans ?_ (inv_step big (by decide : 10000 ≤ 20000))
  unfold sideErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  exact (mul_le_mul_of_nonneg_right k (inv_pos.mpr (tower_pos t 40000)).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by decide) (by omega))

theorem precise_price (big : 120000000 ≤ t) (dim : d ≤ t^74350000) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(8*earlyErr t)) ≤ (tower t 25920000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big dim (by decide : 3 < 20000)
    (by norm_num : (8:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(8*earlyErr t))=
    (8*(d:ℝ)^2)*(tower t 20000*earlyErr t) by ring]
  refine le_trans ?_ (inv_step big (by decide : 25920000 ≤ 25920000))
  unfold earlyErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  have q := k.trans (pow_le_pow_left₀ (tower_pos _ _).le (tower_mono h (by decide : 20000 ≤ 25920000)) 2)
  exact (mul_le_mul_of_nonneg_right q (inv_pos.mpr (tower_pos t 26020000)).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by decide) (by omega))

end

omit [DecidableEq (Rot E)] in
theorem screen_twice (μ : Law E) (Q : Submodule ℝ E)
    (gp : 0 < δ) (fit : dR E*δ ≤ 1/4)
    (fix : Fixed D id (μ.mean (tilted Q)) ε)
    (room : dR E^2*(δ⁻¹*ε) ≤ a)
    (fine : Fixed T id (μ.mean (tilted Q)) η) (cost : dR E^2*(δ⁻¹*η) ≤ b) :
    ∃ P, Screen Q P μ ∧ Fixed D id P.starProjection a ∧ Fixed T id P.starProjection b := by
  obtain ⟨f,v,h⟩ := exists_diagonal (tilted_symmetric μ Q)
  have tr := trace_tilt_mean Q μ
  rw [realTr_basis f] at tr
  simp only [diag_entry h] at tr
  have nn (i) : 0 ≤ v i := by
    rw [← diag_entry h,real_inner_comm]
    simp only [Law.mean,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right,
      tilted_inner]
    exact sum_nonneg fun j hj => mul_nonneg (μ.pos j hj) (sq_nonneg _)
  obtain ⟨u,s,c,l⟩ := slice_gap gp (by rw [Fintype.card_fin];exact fit) nn tr
  refine ⟨(axis f u)ᗮ,⟨?_,fun N e => upper_comm h c gp e,lower_cut h c gp l⟩,
    fixed_orthogonal ?_,fixed_orthogonal ?_⟩
  · rw [orthogonal_orthogonal,axis_rank]
    exact s
  · intro X x
    have w := h.cut (X:=op X) c gp (fix _ x)
    rw [Fintype.card_fin] at w
    exact w.trans room
  intro X x
  have w := h.cut (X:=op X) c gp (fine _ x)
  rw [Fintype.card_fin] at w
  exact w.trans cost

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthTwirlEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! The price of obtaining a scalar on the selected space. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem twirl_price {d : ℕ} (big : 120000000 ≤ t) (dim : d ≤ t^74350000) :
    2*(2*((d:ℝ)*(tower t 26628940)⁻¹+2*(8*sideErr t))+8*sideErr t) ≤ (tower t 20000)⁻¹ := by
  have q : (d:ℝ) ≤ tower t 40000 := by
    simpa using dim_fee big dim (by decide : 3 < 40000)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have h := inv_fee big (by decide : 40000 < 26628940) q
  have w : (84:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (84:ℝ) ≤ 80000) (by omega : 0+1 ≤ t)
  unfold sideErr
  linarith only [h,inv_fee big (by decide : 20000 < 40000) w]

theorem Shield.twirl (v : Shield (relatives s B) t n (reachField η (tower t 26638940)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n) (u : ‖M‖ ≤ 1)
    (g : μ.Compares ((relatives s B)^(heightN t 80000*n*reachField η (tower t 26638940)))
      (sideErr t) (sideErr t) (sideErr t)) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧
       ‖(Front.ThirtyFourth.twirl μ M-N)*P.starProjection‖ ≤ (tower t 20000)⁻¹ := by
  have ep : 0 ≤ 8*sideErr t := mul_nonneg (by norm_num) (inv_pos.mpr (tower_pos _ _)).le
  obtain ⟨N,l,d,e⟩ := v.scalar m z r (twirl_contract μ u) ep (twirl_fix u z.big g)
  exact ⟨N,l,d,e.trans (twirl_price z.big z.dim)⟩

end

/-! The scalar algebra commutes with both of the projections. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)] in
theorem field_project (s : ScalarList J K) (f : forbidden J K Q = Q)
    (l : LineScalar J K N) :
    Q.starProjection*N=N*Q.starProjection := by
  ext x
  change Q.starProjection (N x) = N (Q.starProjection x)
  have h := Q.starProjection_apply_mem x
  have g : N (Qᗮ.starProjection x) ∈ Qᗮ :=
    (field_free (Q:=Q) s (by rw [f];exact Qᗮ.starProjection_apply_mem x)) (l.line _)
  have e : N x = N (Q.starProjection x)+N (Qᗮ.starProjection x) := by
    rw [← map_add,starProjection_add_starProjection_orthogonal]
  rw [e,map_add,starProjection_eq_self_iff.mpr (in_field_space f h l),
    (Q.starProjection_apply_eq_zero_iff).mpr g,add_zero]

theorem Shield.central (v : Shield (relatives s B) t n q Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (l : LineScalar J K N) :
    P.starProjection*N=N*P.starProjection := by
  obtain ⟨μ,u,w⟩ := v.lift
  apply u.reduce
  rw [Law.mean,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := w i hi
  have j := word_inv (relatives_inv s B) h
  have k := field_project z.units m.field l
  rw [smul_mul_assoc,mul_smul_comm,tilted,mul_assoc,
    ← l.comm (word_central z.left j) (word_central z.right j),
    ← mul_assoc,mul_assoc (op i.2) Q.starProjection,k,← mul_assoc,
    ← l.comm (word_central z.left h) (word_central z.right h),mul_assoc N,mul_assoc N]

end

/-! Trace preservation and symmetry of the two-sided average. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem carry_trace (M : E →L[ℝ] E) (U : Rot E) : tau (carryOp M U) = tau M := by
  rw [carryOp,tau_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

omit [FiniteDimensional ℝ E] in
theorem twirl_trace (M : E →L[ℝ] E) (μ : Law E) : tau (twirl μ M) = tau M := by
  rw [twirl_expand]
  simp only [Law.mean,map_sum,map_smul,carry_trace,← sum_smul,μ.total,one_smul]

theorem carry_sym (h : adjoint M = M) (U : Rot E) :
    adjoint (carryOp M U) = carryOp M U := by
  have e : adjoint (op U) = op U⁻¹ := counit U
  rw [carryOp,← e,transpose_mul,transpose_mul,adjoint_adjoint,h,mul_assoc]

theorem twirl_sym (h : adjoint M = M) (μ : Law E) :
    adjoint (twirl μ M) = twirl μ M := by
  rw [twirl_expand]
  simp only [Law.mean,map_sum,map_smul,carry_sym h]

end

/-! Real parts of field scalars in traces against symmetric operators. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem LineScalar.real [Nontrivial E] (l : LineScalar J K N) (s : ScalarList J K) :
    N+adjoint N=(2*tau N) • (1:E →L[ℝ] E) := by
  obtain ⟨a,b,c,d,rfl⟩ := l
  obtain ⟨j,k,h,_⟩ := field_skew s
  have f {M : E →L[ℝ] E} (v : adjoint M = -M) : tau M = 0 :=
    (tau_adj M).symm.trans (tau_skew v)
  simp only [map_add,map_smul,adjoint_one,j,k,h,tau_one,f j,f k,f h,smul_eq_mul,mul_one,
    mul_zero,add_zero,smul_neg,two_mul,add_smul]
  abel

theorem LineScalar.product_trace [Nontrivial E] (l : LineScalar J K N) (s : ScalarList J K)
    (c : P₀*N=N*P₀) (sym : adjoint M=M) (sp : adjoint P₀=P₀) :
    tau (P₀*M*N)=tau (P₀*M)*tau N := by
  have h := tau_adj (N*(P₀*M))
  rw [transpose_mul,transpose_mul,sp,sym,tau_comm N] at h
  have k := congrArg (fun W => tau (W*(P₀*M))) (l.real s)
  rw [add_mul,map_add,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,tau_comm N,
    tau_comm (adjoint N)] at k
  have a : adjoint N*P₀=P₀*adjoint N := by
    simpa only [transpose_mul,sp] using congrArg adjoint c
  rw [mul_assoc M,← a,← mul_assoc,tau_comm (M*adjoint N),← mul_assoc] at h
  linarith only [h,k]

end

/-! Bounding the missed part of the normalized trace by relative codimension. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem trace_small_side (M : E →L[ℝ] E) (P : Submodule ℝ E) :
    |realTr (M*P.starProjection)| ≤ dR P*‖M‖ := by
  change |realTr ((M.comp P.subtypeL).comp P.orthogonalProjectionOnto)| ≤ _
  rw [realTr_rect]
  refine (realTr_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by unfold dR; positivity))
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (P.norm_orthogonalProjectionOnto_apply_le (M (x:E))).trans (M.le_opNorm _)

theorem corner_error [Nontrivial E] (g : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (tp : 0 < t) (M : E →L[ℝ] E) :
    |tau (M*Pᗮ.starProjection)| ≤ ((t:ℝ)^70000)⁻¹*‖M‖ := by
  have dp := dR_pos (E:=E)
  have a : dR Pᗮ*(t:ℝ)^70000 ≤ dR E := by unfold dR; exact_mod_cast g
  rw [tau_eq,abs_mul,abs_of_pos (inv_pos.mpr dp)]
  refine (mul_le_mul_of_nonneg_left (trace_small_side _ _) (inv_pos.mpr dp).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_mul_le_iff₀ dp,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact a

theorem trace_near [Nontrivial E] (g : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (tp : 0 < t) (w : ‖M*P.starProjection‖ ≤ ε) :
    |tau M| ≤ ε + ((t:ℝ)^70000)⁻¹*‖M‖ := by
  have h : tau M = tau (M*P.starProjection) + tau (M*Pᗮ.starProjection) := by
    rw [axis_orthogonal_op,mul_sub,mul_one,map_sub,add_sub_cancel]
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add ((tau_bound _).trans w) (corner_error g tp M))

end

/-! Factoring the projected trace with a multiplicative dimension loss. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem trace_factor [Nontrivial E] (s : ScalarList J K) (l : LineScalar J K N)
    (c : P.starProjection*N=N*P.starProjection)
    (dim : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) (tp : 0 < t)
    (sym : adjoint M=M) (h : ‖M‖ ≤ 1) (u : ‖N‖ ≤ 1) (v : ‖A₀‖ ≤ 1)
    (w : ‖(A₀-N)*P.starProjection‖ ≤ ε) :
    |tau (P.starProjection*M*A₀)-tau (P.starProjection*M)*tau A₀| ≤
      2*ε+2*((t:ℝ)^70000)⁻¹*|tau (P.starProjection*M)| := by
  let a := tau (P.starProjection*M)
  have b : |a| ≤ 1 :=
    (tau_bound _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h).trans P.starProjection_norm_le))
  have d : |tau A₀-tau N| ≤ ε+((t:ℝ)^70000)⁻¹*2 := by
    rw [← map_sub]
    exact (trace_near dim tp w).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add v u).trans_eq (by norm_num))) (by positivity)))
  have e : |tau (P.starProjection*M*A₀)-a*tau N| ≤ ε := by
    rw [show a*tau N=tau (P.starProjection*M*N) from (l.product_trace s c sym (proj_adj P)).symm,
      ← map_sub,← mul_sub,tau_comm,← mul_assoc]
    exact (tau_bound _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h).trans w))
  have g : 0 ≤ ε := (norm_nonneg _).trans w
  have z : |a*tau N-a*tau A₀| ≤ ε + ((t:ℝ)^70000)⁻¹*2*|a| := by
    rw [← mul_sub,abs_mul,abs_sub_comm,mul_comm |a|]
    refine (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_of_le_one_right g b) le_rfl
  refine (abs_sub_le _ (a*tau N) _).trans ((add_le_add e z).trans ?_)
  change _ ≤ 2*ε+2*((t:ℝ)^70000)⁻¹*|a|
  exact le_of_eq (by ring)

theorem projection_lower [Nontrivial E] (dim : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (tp : 0 < t) : 1-((t:ℝ)^70000)⁻¹ ≤ tau P.starProjection := by
  have a := corner_error dim tp (1 : E →L[ℝ] E)
  rw [one_mul,axis_orthogonal_op,map_sub,tau_one,norm_one,mul_one] at a
  linarith only [(abs_le.mp a).2]

end

/-! Joint choice of a projection, a comparison law and two nested covering nets. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

structure TraceFactors (μ : Law E) (P : Submodule ℝ E) (δ ε : ℝ) : Prop where
  tr : 1-δ ≤ tau P.starProjection
  mix : ∀ M N : E →L[ℝ] E, adjoint M=M → ‖M‖ ≤ 1 → ‖N‖ ≤ 1 →
    |tau (P.starProjection*M*twirl μ N)-tau (P.starProjection*M)*tau N| ≤
      2*ε+2*δ*|tau (P.starProjection*M)|

theorem Shield.factors [Nontrivial E]
    (v : Shield (relatives s B) t n (reachField η (tower t 26638940)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n)
    (g : μ.Compares ((relatives s B)^(heightN t 80000*n*reachField η (tower t 26638940)))
      (sideErr t) (sideErr t) (sideErr t)) :
    TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹ := by
  have tp : 0 < t := by have := z.big;omega
  refine ⟨projection_lower v.rk tp,?_⟩
  intro M N sym u h
  obtain ⟨S,l,d,e⟩ := v.twirl m z r h g
  have b := trace_factor z.units l (v.central m z l) v.rk tp sym u d (twirl_contract μ h) e
  rw [twirl_trace] at b
  exact b

end

/-! Joint choice of a projection, a comparison law and two nested covering nets. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def Platform (D T : Finset (Rot E)) (t n q : ℕ) (Q P : Submodule ℝ E)
    (μ : Law E) (A C : Finset (Rot E)) : Prop :=
  RangePair D T q t n A C ∧ Shield D t n q Q P ∧
  LawWords μ D (heightN t 90000*n*q) ∧
  TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹

theorem FieldDesign.platform (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) :
    ∃ n P μ A C, expandAt t*n ≤ heightN t 26595942 ∧ Platform (relatives s B) T t n (reachField η (tower t 26638940)) Q P μ A C := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨n,A,C,small,u⟩ := m.pair z g
  let q := reachField η (tower t 26638940)
  obtain ⟨P,v⟩ := m.shield z n q
  obtain ⟨μ,w,h⟩ := side_law z.big z.dim (rel_one z.ne) n q
    (by decide : 60000 ≤ 80000) (by decide : 80000 < 90000)
  have f := Shield.factors (η:=η) v m z u.pos h
  exact ⟨n,P,μ,A,C,small,u,v,w,f⟩

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthLateScreen -/

/-! One projected space with two different commutator estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth
open Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 600000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem stable_conjugate {μ : Law E}
    (h : ∀ i ∈ μ.atoms, commError M i.2 ≤ ε) :
    ‖μ.mean (carryOp M)-M‖ ≤ ε := by
  have e : μ.mean (carryOp M)-M =
      ∑ i ∈ μ.atoms, μ.mass i • (carryOp M i.2-M) := by
    simp only [Law.mean,smul_sub,sum_sub_distrib,← sum_smul,μ.total,one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun i => μ.mass i*ε) ?_).trans_eq ?_
  · intro i hi
    rw [norm_smul,Real.norm_of_nonneg (μ.pos i hi)]
    apply mul_le_mul_of_nonneg_left _ (μ.pos i hi)
    have u := h i hi
    rw [commError,← op_right i.2⁻¹,sub_mul,mul_assoc M,← map_mul,
      mul_inv_cancel,map_one,mul_one,norm_sub_rev] at u
    exact u
  rw [← Finset.sum_mul,μ.total,one_mul]

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem near_conjugate (h : ‖N-M‖ ≤ ε) (k : commError M X ≤ ε) : commError N X ≤ 3*ε := by
  have e : N*op X-op X*N = (N-M)*op X + (M*op X-op X*M) - op X*(N-M) := by
    rw [sub_mul,mul_sub]
    abel
  rw [commError,e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [op_right,op_left]
  unfold commError at k
  linarith only [h,k]

theorem two_averages {ν : Law E} (big : 120000000 ≤ t) (Q : Submodule ℝ E)
    (first : ν.Compares D (sideErr t) (sideErr t) (sideErr t))
    (words : ∀ i ∈ μ.atoms, i.2 ∈ D)
    (next : μ.Compares T (earlyErr t) (earlyErr t) (earlyErr t)) :
    Fixed D id ((together μ ν).mean (tilted Q)) (24*sideErr t) ∧
    Fixed T id ((together μ ν).mean (tilted Q)) (8*earlyErr t) := by
  have p : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have q : 0 ≤ earlyErr t := (inv_pos.mpr (tower_pos _ _)).le
  have g : Fixed D id (ν.mean (tilted Q)) (8*sideErr t) :=
    fun _ x => (tilted_fix Q first p p _ x).trans (side_accuracy big)
  have close := stable_conjugate (μ:=μ) (M:=ν.mean (tilted Q)) (fun i hi => g _ (words i hi))
  have key : (together μ ν).mean (tilted Q) = μ.mean (carryOp (ν.mean (tilted Q))) := by
    rw [together_eval]
    exact congrArg μ.mean (funext (fun U => carryOp_mean ν Q.starProjection U))
  rw [key]
  constructor
  · intro U h
    exact (near_conjugate close (g _ h)).trans (by linarith)
  intro U h
  exact (carryOp_fix (mean_norm ν (tilted_bound Q)) next q q U h).trans (early_accuracy big)

theorem FieldDesign.later_shield
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (n l q : ℕ)
    (apart : heightN t 26120000*n ≤ l) :
    ∃ P, Shield (relatives s B) t l q Q P ∧
      Fixed ((relatives s B)^(heightN t 150000*n*q)) id P.starProjection (tower t 25920000)⁻¹ := by
  have b := z.big
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨ν,v,f⟩ := side_law b z.dim o l q
    (by decide : 60000 ≤ 70000) (by decide : 70000 < 75000)
  obtain ⟨μ,w,e⟩ := early_law b z.dim o n q
  have small : LawWords μ (relatives s B) (heightN t 70000*l*q) := by
    intro i hi
    exact pow_subset_pow_right o (Nat.mul_le_mul_right _ (apart.trans
      (Nat.le_mul_of_pos_left l (height_pos t 70000)))) (w _ hi)
  obtain ⟨g,h⟩ := two_averages b Q f small e
  obtain ⟨u,c⟩ := broad_price b z.dim
  have d := (precise_price b z.dim).2
  obtain ⟨P,w₀,c₀,h₀⟩ := screen_twice (together μ ν) Q (inv_pos.mpr (tower_pos t 20000)) u g c h d
  refine ⟨P,⟨w₀.rank b z.high m.rank,c₀,together μ ν,w₀,?_⟩,h₀⟩
  have price : heightN t 70000*l*q+heightN t 75000*l*q ≤ heightN t 80000*l*q := by
    rw [← add_mul,← add_mul]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
    refine (Nat.add_le_add_right (height_le b (by decide : 70000 ≤ 75000)) _).trans ?_
    rw [← two_mul]
    exact height_factor b le_rfl (by decide) (by decide) (by decide)
  exact fun i hi => pow_subset_pow_right o price (together_words small v i hi)

theorem FieldDesign.second_platform
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (pn : 0 < n) (sn : expandAt t*n ≤ heightN t 26595942) :
    ∃ l P μ A C, heightN t 26120000*n ≤ l ∧
      Platform (relatives s B) T t l (reachField η (tower t 26638940)) Q P μ A C ∧
      Fixed ((relatives s B)^(heightN t 150000*n*reachField η (tower t 26638940))) id
        P.starProjection (tower t 25920000)⁻¹ := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨l,A,C,apart,pair⟩ := m.later_pair z g pn sn
  let q := reachField η (tower t 26638940)
  obtain ⟨P,v,c⟩ := m.later_shield z n l q apart
  obtain ⟨μ,w,h⟩ := side_law z.big z.dim (rel_one z.ne) l q
    (by decide : 60000 ≤ 80000) (by decide : 80000 < 90000)
  have f := Shield.factors (η:=η) v m z pair.pos h
  exact ⟨l,P,μ,A,C,apart,⟨pair,v,w,f⟩,c⟩

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthEnergyBucket -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Energy of the mean after restricting its domain to the large projection. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

def lead (P : Submodule ℝ E) (C : Finset (Rot E)) := rotMean C*P.starProjection
def level (P : Submodule ℝ E) (C : Finset (Rot E)) := ‖frame (lead P C)‖^2

theorem lead_small (P : Submodule ℝ E) (h : A₁.Nonempty) : ‖lead P A₁‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans
    (small_rotMean h))

theorem level_nn (P : Submodule ℝ E) (C : Finset (Rot E)) : 0 ≤ level P C := sq_nonneg _

theorem level_le (P : Submodule ℝ E) (h : A₁.Nonempty) : level P A₁ ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((frame_small _).trans (lead_small P h)) 2).trans_eq (one_pow _)

theorem level_eq (P : Submodule ℝ E) (C : Finset (Rot E)) :
    level P C = tau (P.starProjection*squaredMean C) := by
  rw [level,frame_square,lead,transpose_mul,proj_adj,← mul_assoc,tau_comm _ P.starProjection,
    ← mul_assoc,← mul_assoc,proj_sq,squaredMean,mul_assoc]

theorem dot_mean (P : Submodule ℝ E) (C : Finset (Rot E)) (M : E →L[ℝ] E) :
    (𝔼 X ∈ C, ⟪frame (op X*P.starProjection),frame M⟫) =
      ⟪frame (lead P C),frame M⟫ := by
  simpa only [lead,frame_inner,transpose_mul,proj_adj,adj_op_inv] using
    mean_adjoint C P.starProjection M

theorem score_center (P : Submodule ℝ E) (C : Finset (Rot E)) :
    (𝔼 X ∈ C, ⟪frame (op X*P.starProjection),frame (lead P C)⟫) = level P C := by
  rw [dot_mean,level]
  exact real_inner_self_eq_norm_sq (frame (lead P C))

end

/-! Identities for the two cross terms before rounding. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem first_average (P : Submodule ℝ E) (C : Finset (Rot E)) (U X : Rot E) :
    (𝔼 Y ∈ C, ⟪frame (op X*P.starProjection),frame (shifted (lead P C) U (X*U*Y⁻¹))⟫) =
      tau (P.starProjection*carryOp (squaredMean C*P.starProjection) U) := by
  let L := lead P C * op U⁻¹
  rw [← show (𝔼 Y ∈ C, tau (P.starProjection*op U*op Y⁻¹*L)) =
      tau (P.starProjection*carryOp (squaredMean C*P.starProjection) U) by
    rw [mean_adjoint]
    simp only [L,lead,carryOp,squaredMean,mul_assoc]]
  apply expect_congr rfl
  intro Y _
  rw [frame_inner,shifted,transpose_mul,proj_adj,adj_op_inv,map_mul op,map_mul op]
  simp only [L,mul_assoc]
  rw [← mul_assoc (op X⁻¹) (op X),← map_mul op,inv_mul_cancel,map_one,one_mul]

theorem second_average (P : Submodule ℝ E) (C : Finset (Rot E)) (U : Rot E) :
    (𝔼 X ∈ C, 𝔼 Y ∈ C,
      ⟪frame (lead P C),frame (shifted (lead P C) U (X*U*Y⁻¹))⟫) =
      tau (P.starProjection*squaredMean C*carryOp (squaredMean C*P.starProjection) U) := by
  let D := rotMean C
  let N := lead P C
  let L := N * op U⁻¹
  have w (X : Rot E) : (𝔼 Y ∈ C, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) =
      tau (adjoint N * op X * (op U * adjoint D * L)) := by
    rw [← show (𝔼 Y ∈ C, tau ((adjoint N * op X * op U) * op Y⁻¹ * L)) =
      tau (adjoint N * op X * (op U * adjoint D * L)) by
        rw [mean_adjoint]; simp only [D,mul_assoc]]
    apply expect_congr rfl
    intro Y _
    simp only [shifted,frame_inner,map_mul op,mul_assoc,L]
  change (𝔼 X ∈ C, 𝔼 Y ∈ C, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) = _
  simp_rw [w]
  rw [mean_linear]
  simp only [squaredMean,carryOp,D,L,N,lead,transpose_mul,proj_adj,mul_assoc]

end

/-! The projected pair score and its exact expectation at a fixed rotation. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem carry_flip (P : Submodule ℝ E) (U : Rot E) (s : adjoint M = M) :
    tau (P.starProjection*carryOp (M*P.starProjection) U) =
      tau (P.starProjection*M*carryOp P.starProjection U⁻¹) := by
  rw [← tau_adj,transpose_mul,proj_adj,carryOp,transpose_mul,transpose_mul,transpose_mul,
    adj_op_inv,adj_op_inv,inv_inv,proj_adj,s,carryOp,inv_inv]
  simp only [mul_assoc]
  rw [tau_comm (op U)]
  simp only [mul_assoc]

def prediction (P : Submodule ℝ E) (C : Finset (Rot E)) (U Z X : Rot E) :=
  2*(1+level P C)*(⟪frame (op X*P.starProjection),frame (lead P C)⟫ +
    ⟪frame (op X*P.starProjection),frame (shifted (lead P C) U Z)⟫) -
    2*level P C-2*⟪frame (lead P C),frame (shifted (lead P C) U Z)⟫

def forecast (P : Submodule ℝ E) (C : Finset (Rot E)) (U : Rot E) (p : Rot E × Rot E) :=
  prediction P C U (p.1*U*p.2⁻¹) p.1

def middleValue (P : Submodule ℝ E) (C : Finset (Rot E)) (U : Rot E) :=
  2*(1+level P C)*(level P C +
    tau (P.starProjection*squaredMean C*carryOp P.starProjection U⁻¹)) -
    2*level P C-2*tau (P.starProjection*squaredMean C*carryOp (squaredMean C*P.starProjection) U)

theorem forecast_exact (P : Submodule ℝ E) (h : A₁.Nonempty) (U : Rot E) :
    (𝔼 p ∈ A₁ ×ˢ A₁, forecast P A₁ U p) = middleValue P A₁ U := by
  rw [expect_product]
  simp only [forecast,prediction,expect_sub_distrib,← mul_expect,expect_add_distrib,
    expect_const h,first_average,score_center,second_average,middleValue,carry_flip P U (square_adj A₁)]

end

/-! Symmetric ratio sampling and a maximizing sample in the support. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

omit [FiniteDimensional ℝ E]

def ratioMean (μ : Law E) (f : Rot E → ℝ) :=
  μ.mean fun R => μ.mean fun S => f (R*S⁻¹)

theorem ratio_sym (μ : Law E) (f : Rot E → ℝ) :
    ratioMean μ (fun X => f X⁻¹)=ratioMean μ f := by
  simp only [ratioMean,Law.mean,mul_inv_rev,inv_inv,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem ratio_trace (μ : Law E) (M N : E →L[ℝ] E) :
    ratioMean μ (fun U => tau (M*carryOp N U)) = tau (M*twirl μ N) := by
  rw [twirl_expand]
  simp only [ratioMean,Law.mean,Finset.mul_sum,mul_smul_comm,map_sum,map_smul]

theorem max_mark (μ : Law E) (f : Rot E → ℝ) :
    ∃ i ∈ μ.atoms, μ.mean f ≤ f i.2 := by
  have a : μ.atoms.Nonempty := by
    by_contra! e
    have q := μ.total
    rw [e,sum_empty] at q
    exact zero_ne_one q
  obtain ⟨i,u,p⟩ := exists_max_image μ.atoms (fun i => f i.2) a
  refine ⟨i,u,?_⟩
  rw [← μ.mean_const (f i.2),Law.mean,Law.mean]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (p j hj) (μ.pos j hj)

theorem max_pair (μ : Law E) (f : Rot E → ℝ) :
    ∃ i ∈ μ.atoms, ∃ j ∈ μ.atoms, ratioMean μ f ≤ f (i.2*j.2⁻¹) := by
  obtain ⟨i,u,e⟩ := max_mark μ (fun R => μ.mean fun S => f (R*S⁻¹))
  obtain ⟨j,v,r⟩ := max_mark μ (fun S => f (i.2*S⁻¹))
  exact ⟨i,u,j,v,e.trans r⟩

end

/-! Averaging the score over a symmetric ratio of two independent words. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem ratio_eval (μ : Law E) (W H : Rot E → ℝ) (a : ℝ) :
    ratioMean μ (fun U => 2*(1+a)*(a+W U⁻¹)-2*a-2*H U) =
      2*(1+a)*(a+ratioMean μ W)-2*a-2*ratioMean μ H := by
  have d (w h : Rot E → ℝ) :
      μ.mean (fun U => 2*(1+a)*(a+w U)-2*a-2*h U) =
        2*(1+a)*(a+μ.mean w)-2*a-2*μ.mean h := by
    have s (f g : Rot E → ℝ) : μ.mean (fun U => f U-g U) = μ.mean f-μ.mean g := by
      simp only [Law.mean,smul_sub,sum_sub_distrib]
    have m (c : ℝ) (f : Rot E → ℝ) : μ.mean (fun U => c*f U) = c*μ.mean f := by
      simp only [Law.mean,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [s,s,m,Law.mean_add,μ.mean_const,μ.mean_const,m]
  rw [← ratio_sym μ W]
  unfold ratioMean
  simp_rw [d]

theorem ratio_exact (μ : Law E) (P : Submodule ℝ E) (C : Finset (Rot E)) :
    ratioMean μ (middleValue P C) =
      2*(1+level P C)*(level P C +
        tau (P.starProjection*squaredMean C*twirl μ P.starProjection)) -
      2*level P C-2*tau (P.starProjection*squaredMean C*twirl μ (squaredMean C*P.starProjection)) := by
  rw [← ratio_trace,← ratio_trace]
  exact ratio_eval μ (fun U => tau (P.starProjection*squaredMean C*carryOp P.starProjection U))
    (fun U => tau (P.starProjection*squaredMean C*carryOp (squaredMean C*P.starProjection) U)) _

end

/-! A lower bound for the projected score with a relative loss. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem middle_algebra {c d u v : ℝ} (h : 0 ≤ a) (l : a ≤ 1) (e : 0 ≤ ε) (p : 0 ≤ δ)
    (s : 1-δ ≤ c) (w : |u-a*c| ≤ 2*ε+2*δ*|a|) (y : |v-a*a| ≤ 2*ε+2*δ*|a|)
    (loss : 16*(δ*a+ε) ≤ d) :
    2*a*(1+a)-d ≤ 2*(1+a)*(a+u)-2*a-2*v := by
  rw [abs_of_nonneg h] at w y
  have z : a-(3*δ*a+2*ε) ≤ u := by
    linarith only [(abs_le.mp w).1,mul_le_mul_of_nonneg_left s h]
  have r := mul_le_mul_of_nonneg_left z (show 0 ≤ 2*(1+a) by positivity)
  have q := mul_le_mul_of_nonneg_right l (show 0 ≤ 3*δ*a+2*ε by positivity)
  linarith only [r,q,e,(abs_le.mp y).2,loss]

theorem TraceFactors.lower (c : TraceFactors μ P δ ε) (h : A₁.Nonempty)
    (e : 0 ≤ ε) (p : 0 ≤ δ)
    (loss : 16*(δ*level P A₁+ε) ≤ b) :
    2*level P A₁*(1+level P A₁)-b ≤ ratioMean μ (middleValue P A₁) := by
  have sm := small_square h
  have s : ‖squaredMean A₁*P.starProjection‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans sm)
  have w := c.mix _ _ (square_adj A₁) sm P.starProjection_norm_le
  have y := c.mix _ _ (square_adj A₁) sm s
  rw [tau_comm (squaredMean A₁) P.starProjection] at y
  rw [← level_eq] at w y
  rw [ratio_exact]
  exact middle_algebra (level_nn _ _) (level_le _ h) e p c.tr w y loss

end

/-! The middle rotation can be taken from a controlled range of ordinary words. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped BigOperators

omit [FiniteDimensional ℝ E] in
theorem ratio_word (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ D^(heightN t 90000*n*q)) (y : Y ∈ D^(heightN t 90000*n*q)) :
    X*Y⁻¹ ∈ D^(heightN t 230000*n*q) := by
  have h := height_factor big (le_refl (heightN t 90000)) (by decide)
    (by decide : 90000 < 230000) (by decide : 2 ≤ 80000)
  refine pow_subset_pow_right one
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) ?_
  rw [two_mul,add_mul,add_mul,pow_add]
  exact mul_mem_mul x (word_inv sym y)

theorem middle_choice (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (w : LawWords μ D (heightN t 90000*n*q))
    (c : TraceFactors μ P δ ε) (h : A₁.Nonempty)
    (e : 0 ≤ ε) (p : 0 ≤ δ) (loss : 16*(δ*level P A₁+ε) ≤ b) :
    ∃ U ∈ D^(heightN t 230000*n*q),
      2*level P A₁*(1+level P A₁)-b ≤ 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ U x := by
  obtain ⟨i,u,j,v,y⟩ := max_pair μ (middleValue P A₁)
  refine ⟨_,ratio_word big one sym (w _ u) (w _ v),?_⟩
  rw [forecast_exact P h]
  exact (c.lower h e p loss).trans y

end

/-! The projected score on a rounded fibre. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

omit [DecidableEq (Rot E)] in
theorem prediction_flat (A₁ : Finset (Rot E)) (U Z : Rot E) (h : A₂.Nonempty) :
    (𝔼 X ∈ A₂, prediction P A₁ U Z X) ≤ (1+level P A₁)^2*level P A₂ := by
  simp only [prediction,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,dot_mean]
  exact test_complete _ _ _ _ (shifted_norm (lead P A₁) U Z).symm

omit [DecidableEq (Rot E)] in
theorem predict_round (h : A₁.Nonempty) (p : 0 ≤ ε)
    (cl : ‖op (X*R₀*Y⁻¹)-op Z‖ ≤ ε) :
    forecast P A₁ R₀ (X,Y) ≤ prediction P A₁ R₀ Z X + 6*ε := by
  have u : ‖op X*P.starProjection‖ ≤ 1 := by rw [op_left];exact P.starProjection_norm_le
  have w := shifted_error (lead_small P h) R₀ cl u
  have v := shifted_error (lead_small P h) R₀ cl (lead_small P h)
  simp only [forecast,prediction]
  linarith only [(abs_le.mp v).1,mul_le_mul_of_nonneg_left (abs_le.mp w).2
    (show 0 ≤ 2*(1+level P A₁) by linarith only [level_nn P A₁]),
    mul_le_mul_of_nonneg_right (level_le P h) p]

theorem predict_fibre {F : Finset (Rot E × Rot E)}
    (h : A₁.Nonempty) (p : 0 ≤ ε)
    (ne : F.Nonempty) (inj : Set.InjOn Prod.fst (↑F : Set (Rot E × Rot E)))
    (close : ∀ x ∈ F, ‖op (x.1*R₀*x.2⁻¹)-op Z‖ ≤ ε) :
    (𝔼 x ∈ F, forecast P A₁ R₀ x) ≤ (1+level P A₁)^2*level P (F.image Prod.fst)+6*ε := by
  have q := prediction_flat (P:=P) A₁ R₀ Z (ne.image Prod.fst)
  rw [expect_image inj] at q
  refine (expect_le_expect (s := F) (g := fun x => prediction P A₁ R₀ Z x.1+6*ε)
    (fun x e => predict_round h p (close x e))).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add q le_rfl

end

/-! A rounded product is indexed by the net for the normal range. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped BigOperators
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem forecast_bucket (far : HSSeparated A₁ σ) (fine : 2*δ ≤ σ)
    (p : δ ≤ ε)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹) - op (g₁ x*R₀)‖ ≤ δ) (Z : Rot E) :
    (bucket A₁ g₁ Z).image Prod.fst ⊆ A₁ ∧
    ((bucket A₁ g₁ Z).image Prod.fst).card = (bucket A₁ g₁ Z).card ∧
    ((bucket A₁ g₁ Z).Nonempty → (𝔼 x ∈ bucket A₁ g₁ Z, forecast P A₁ R₀ x) ≤
      (1+level P A₁)^2*level P ((bucket A₁ g₁ Z).image Prod.fst) + 6*ε) := by
  have sub : bucket A₁ g₁ Z ⊆ A₁ ×ˢ A₁ := filter_subset _ _
  have z : ∀ x ∈ bucket A₁ g₁ Z, ‖op (x.1*R₀*x.2⁻¹) - op (Z*R₀)‖ ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact cl x (sub e)
  have inj := round_injective (a:=A₁) (r:=σ) far fine R₀ (Z*R₀) sub
    (fun x hx => (separation_le _ _).trans (z x hx))
  have e : (bucket A₁ g₁ Z).image Prod.fst ⊆ A₁ := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have ep := (norm_nonneg _).trans ((z x w).trans p)
  exact predict_fibre ⟨x.1,(mem_product.mp (sub w)).1⟩ ep ⟨x,w⟩ inj
    (fun i y => (z i y).trans p)

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthEnergyTariff -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Keeping a large fibre at a controlled cost in the projected energy. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped BigOperators
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem forecast_large (h : A₁.Nonempty) (far : HSSeparated A₁ σ)
    (fine : 2*δ ≤ σ) (p : δ ≤ ε) (e : ε ≤ 1)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (g₁ x*R₀)‖ ≤ δ) (Z : Rot E)
    (ne : (bucket A₁ g₁ Z).Nonempty) :
    (𝔼 x ∈ bucket A₁ g₁ Z, forecast P A₁ R₀ x) ≤ 10 := by
  have w : (1+level P A₁)^2 ≤ 4 := by
    apply (pow_le_pow_left₀ (by linarith [level_nn P A₁])
      (show 1+level P A₁ ≤ 2 by linarith only [level_le P h]) 2).trans
    norm_num
  have r := level_le P (ne.image (Prod.fst : Rot E × Rot E → Rot E))
  exact ((forecast_bucket (P:=P) far fine p cl Z).2.2 ne).trans (by
    linarith only [w,mul_le_mul_of_nonneg_left r (sq_nonneg (1+level P A₁)),e])

theorem forecast_gain {G W : ℕ} (h : A₁.Nonempty) (far : HSSeparated A₁ σ)
    (fine : 2*δ ≤ σ) (p : δ ≤ ε) (e : ε ≤ 1) (ep : 0 < ε)
    (start : 10*ε ≤ level P A₁)
    (cl : ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (g₁ x*R₀)‖ ≤ δ)
    (into : ∀ x ∈ A₁ ×ˢ A₁, g₁ x ∈ A₂)
    (pos : 0 < W) (budget : A₂.card^2 ≤ G*(A₁ ×ˢ A₁).card) (pay : 10*G/W ≤ 10*ε)
    (mix : 2*level P A₁*(1+level P A₁)-ε ≤ 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ R₀ x) :
    ∃ C ⊆ A₁, C.Nonempty ∧ A₂.card ≤ W*C.card ∧
      2*level P A₁*(1+level P A₁)-19*ε < (1+level P A₁)^2*level P C := by
  let y := 2*level P A₁*(1+level P A₁)-13*ε
  have yp : 0 ≤ y := by unfold y; nlinarith only [ep,start,sq_nonneg (level P A₁)]
  have m : y+10*G/W < 𝔼 x ∈ A₁ ×ˢ A₁, forecast P A₁ R₀ x := by
    unfold y
    linarith only [pay,mix,ep]
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into pos budget yp
    (fun Z _ => forecast_large h far fine p e cl Z) m
  obtain ⟨sub,card,ub⟩ := forecast_bucket (P:=P) far fine p cl Z
  refine ⟨(bucket A₁ g₁ Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp]

end

/-! Rounding a pair at the expanded net using the ordinary word bound. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped BigOperators
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

omit [FiniteDimensional ℝ E]

theorem within_window (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (u : R₀ ∈ D^(heightN t 230000*n*q))
    (x : X ∈ normalRange D T q (heightN t 215000*n))
    (y : Y ∈ normalRange D T q (heightN t 215000*n)) :
    X*R₀*Y⁻¹*R₀⁻¹ ∈ normalRange D T q (expandAt t*n) := by
  have v := range_mul one x (range_act one sym (range_inv sym y) u)
  rw [mul_assoc X R₀, mul_assoc X]
  have b := Nat.mul_le_mul_right n (height_le big (by decide : 215000 ≤ 230000))
  have c := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t 230000))
    (by decide) (by decide : 230000 < 240000) (by decide : 4 ≤ 80000))
  rw [mul_assoc] at c
  exact range_le one (by unfold expandAt;omega) v

theorem round_window (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (w : A₁ ⊆ normalRange D T q (heightN t 215000*n))
    (u : R₀ ∈ D^(heightN t 230000*n*q)) :
    ∃ f : Rot E × Rot E → Rot E, (∀ x ∈ A₁ ×ˢ A₁, f x ∈ A₂) ∧
      ∀ x ∈ A₁ ×ˢ A₁, ‖op (x.1*R₀*x.2⁻¹)-op (f x*R₀)‖ ≤ 2*gridTheta t := by
  have h (x : Rot E × Rot E) (v : x ∈ A₁ ×ˢ A₁) :=
    net.cover _ (within_window big one sym u (w (mem_product.mp v).1) (w (mem_product.mp v).2))
  choose! f m d using h
  refine ⟨f,m,fun x hx => ?_⟩
  have b := d x hx
  rw [← ud.right R₀,mul_assoc _ R₀⁻¹,inv_mul_cancel,mul_one] at b
  exact b

end

/-! The additive precision and the price of discarded fibres. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem energy_precision (big : 120000000 ≤ t) :
    (tower t 4)⁻¹ ≤ invPower t 100000000 := by
  have dim : t ≤ t^74350000 := Nat.le_self_pow (by decide) _
  have q : power t 100000000 ≤ tower t 4 := by
    simpa only [power,one_mul,Nat.cast_pow] using dim_fee big dim (by decide : 3 < 4)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 100000000+1 ≤ t)
  exact inv_anti₀ (power_pos (by omega) _) q

theorem energy_pay (big : 120000000 ≤ t) (k : ℕ)
    (le : invPower t 100000000 ≤ ε) :
    10*((2^(2*k) : ℕ):ℝ)/((2^(2*k+t^4) : ℕ):ℝ) ≤ 10*ε := by
  rw [pow_add,Nat.cast_mul,div_mul_eq_div_div,mul_div_cancel_right₀ _
    (by positivity : ((2^(2*k) : ℕ):ℝ) ≠ 0),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (energy_precision big).trans le

theorem energy_noise (big : 120000000 ≤ t) :
    32*(tower t 20000)⁻¹ ≤ invPower t 100000000 ∧
    2*gridTheta t ≤ invPower t 100000000 := by
  have p := tower_big (by omega : 6000001 ≤ t) 4 (by decide)
  exact ⟨(inv_fee big (by decide : 4 < 20000) (by linarith only [p])).trans (energy_precision big),
    (inv_fee big (by decide : 4 < 26593107) (by linarith only [p])).trans (energy_precision big)⟩

end

/-! A scale proportional to the current score covers all error terms. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def scoreFee (t : ℕ) (a : ℝ) := a*invPower t 20000

theorem score_values (big : 120000000 ≤ t) (low : invPower t 90000000 ≤ a)
    (hi : a ≤ 1) :
    0 < scoreFee t a ∧ scoreFee t a ≤ 1 ∧ 10*scoreFee t a ≤ a ∧
    invPower t 100000000 ≤ scoreFee t a ∧ 2*gridTheta t ≤ scoreFee t a ∧
    16*(invPower t 70000*a+(tower t 20000)⁻¹) ≤ scoreFee t a ∧
    320000*scoreFee t a ≤ a*invPower t 1000 := by
  have h : 6000001 ≤ t := by omega
  have ap := (invPower_pos h _).trans_le low
  have p := invPower_pos h 20000
  have l : invPower t 100000000 ≤ a*invPower t 20000 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right low p.le)
    rw [invPower_mul];exact invPower_mono h (by decide)
  have m : 10*(a*invPower t 20000) ≤ a := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right ap.le
      (by linarith only [invPower_tiny h (by decide : 1 ≤ 20000)])
  obtain ⟨c,d⟩ := energy_noise big
  unfold scoreFee
  refine ⟨mul_pos ap p,by linarith only [m,hi],m,l,d.trans l,?_,?_⟩
  · have e := invPower_gain h (by decide : 20000 < 70000)
      (by norm_num : (32:ℝ) ≤ 6000001)
    linarith only [mul_le_mul_of_nonneg_left e ap.le,c.trans l]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (invPower_gain h (by decide) (by norm_num)) ap.le

end

/-! The one-step increase in odds using the two nets and the common projection. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped BigOperators
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem ascend_projected (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (law : LawWords μ D (heightN t 90000*n*q))
    (c : TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹)
    (w : A₁ ⊆ normalRange D T q (heightN t 215000*n)) (ne : A₁.Nonempty)
    (far : HSSeparated A₁ (1/10^11)) (cost : A₂.card ≤ 2^k*A₁.card)
    (low : invPower t 90000000 ≤ level P A₁)
    (gap : invPower t 1000 < 1-level P A₁) (odds : b*(1-level P A₁) ≤ level P A₁) :
    ∃ C ⊆ A₁, C.Nonempty ∧ A₂.card ≤ 2^(2*k+t^4)*C.card ∧
      level P A₁ ≤ level P C ∧ (15999/8000)*b*(1-level P C) ≤ level P C := by
  obtain ⟨ep,le,st,d,f,loss,h⟩ := score_values big low (level_le P ne)
  have z := grid_fit big g
  have r : 2*(2*gridTheta t) ≤ 1/10^11 := by linarith only [z.1]
  have pp : 0 ≤ (tower t 20000)⁻¹ := (inv_pos.mpr (tower_pos _ _)).le
  simp only [invPower,power,Nat.cast_pow] at loss
  obtain ⟨U,u,l⟩ := middle_choice big one sym law c ne pp (by positivity) loss
  obtain ⟨a,into,cl⟩ := round_window big one sym net w u
  have j : A₂.card^2 ≤ 2^(2*k)*(A₁ ×ˢ A₁).card := by
    rw [card_product,two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq A₂.card).le.trans (Nat.mul_le_mul cost cost)
  obtain ⟨C,v,s,p,y⟩ := forecast_gain ne far r f le ep st cl into
    (by positivity) j (energy_pay big k d) l
  exact ⟨C,v,s,p,score_odds (level_nn _ _) gap (level_le _ s) ep.le le_rfl
    (invPower_pos (by omega) _).le h y odds⟩

end

/-! Uniformly separated sets with at least three words retain variance. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem level_mean (P : Submodule ℝ E) (A₁ : Finset (Rot E)) : level P A₁ ≤ meanScore A₁ := by
  rw [level,meanScore,lead,frame,frame,norm_smul,norm_smul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (vec_right_contraction _ P.starProjection_norm_le) (norm_nonneg _)) _

theorem level_gap [Nontrivial E] (big : 120000000 ≤ t)
    (sz : 3 ≤ A₁.card) (far : HSSeparated A₁ (1/10^11)) (P : Submodule ℝ E) :
    invPower t 1000 < 1-level P A₁ := by
  by_contra! u
  have h : (10000000:ℝ) ≤ t := by exact_mod_cast (by omega : 10000000 ≤ t)
  have d : (10:ℝ)^28 ≤ power t 1000 := by
    refine le_trans ?_ (power_mono (by omega) (by decide : 4 ≤ 1000))
    rw [power,Nat.cast_pow]
    exact le_trans (by norm_num : (10:ℝ)^28 ≤ 10000000^4)
      (pow_le_pow_left₀ (by norm_num) h _)
  have b := inv_anti₀ (by norm_num : (0:ℝ) < 10^28) d
  have z : 1-meanScore A₁ ≤ (1/10^11)^2/32 := by
    change invPower t 1000 ≤ _ at b
    linarith only [level_mean P A₁,b,u]
  obtain ⟨C,w,s,k⟩ := half_diameter (card_pos.mp (by omega)) (by norm_num) z
  have e : C.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro X x Y y
    by_contra ne
    exact (far X (w x) Y (w y) ne).not_ge ((k X x Y y).trans (by norm_num))
  omega

end

/-! The number of words survives every intermediate doubling of the loss. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem charge_bound (p : m ≤ j) :
    charges t k m ≤ 2^j*(k+t^4) := by
  have s := charges_id t k m
  exact (Nat.le.intro s).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p))

theorem charge_three (room : 2^j*(k+t^4)+2 ≤ H) (p : m ≤ j)
    (size : 2^H ≤ n) (cost : n ≤ 2^charges t k m*l) :
    3 ≤ l := by
  have b := charge_bound (k:=k) (t:=t) p
  have a := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show charges t k m+2 ≤ H by omega)).trans (size.trans cost)
  rw [pow_add] at a
  exact le_trans (by decide : 3 ≤ 2^2) (Nat.le_of_mul_le_mul_left a (by positivity))

end

/-! Ascent of the projected score through a prescribed number of rounds. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

open scoped BigOperators
variable {g₁ : Rot E × Rot E → Rot E} {b₁ : ℝ}

theorem projected_rounds [Nontrivial E] (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (net : BestNet (normalRange D T q (expandAt t*n)) A₂ (2*gridTheta t))
    (law : LawWords μ D (heightN t 90000*n*q))
    (c : TraceFactors μ P ((t:ℝ)^70000)⁻¹ (tower t 20000)⁻¹)
    (w : A₁ ⊆ normalRange D T q (heightN t 215000*n))
    (far : HSSeparated A₁ (1/10^11)) (cost : A₂.card ≤ 2^k*A₁.card)
    (low : invPower t 90000000 ≤ level P A₁) (a₀ : 0 ≤ b) (start : b ≤ level P A₁)
    (room : 2^j*(k+t^4)+2 ≤ H) (size : 2^H ≤ A₂.card) (p : l ≤ j) :
    ∃ C ⊆ A₁, 3 ≤ C.card ∧ A₂.card ≤ 2^charges t k l*C.card ∧
      level P A₁ ≤ level P C ∧ ((15999/8000)^l*b)*(1-level P C) ≤ level P C := by
  induction l with
  | zero =>
    refine ⟨A₁,Subset.rfl,charge_three room p size cost,cost,le_rfl,?_⟩
    rw [pow_zero,one_mul]
    exact (mul_le_of_le_one_right a₀ (sub_le_self _ (level_nn _ _))).trans start
  | succ i ih =>
    obtain ⟨C,u,sz,k₁,l₁,y⟩ := ih (by omega)
    have sep : HSSeparated C (1/10^11) := fun _ x _ z => far _ (u x) _ (u z)
    obtain ⟨F,f,_,k₂,l₂,o⟩ := ascend_projected big g one sym net law c (u.trans w)
      (card_pos.mp (by omega)) sep k₁ (low.trans l₁) (level_gap big sz sep P) y
    rw [← charges] at k₂
    refine ⟨F,f.trans u,charge_three room p size k₂,k₂,l₁.trans l₂,?_⟩
    rw [pow_succ',mul_assoc _ _ b]
    exact o

end

/-! Charging relative to the actual size of the net. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def netPay (t H d k : ℕ) := H/testCount t+1+d*t^k

theorem net_recoup (big : 120000000 ≤ t)
    (slow : testCount t*Nat.log 2 x ≤ (testCount t+1)*Nat.log 2 y)
    (ne : y ≠ 0) (pr : y ≤ z*2^(d*t^k)) : x ≤ 2^netPay t (Nat.log 2 y) d k*z := by
  have tp : 0 < testCount t := by unfold testCount; positivity
  have b := Nat.mod_add_div (Nat.log 2 y) (testCount t)
  have f := Nat.mod_lt (Nat.log 2 y) tp
  have r : Nat.log 2 x ≤ Nat.log 2 y+Nat.log 2 y/testCount t := by
    by_contra! e
    have h := Nat.mul_le_mul_left (testCount t) (Nat.succ_le_of_lt e)
    rw [add_mul,one_mul] at slow
    rw [Nat.succ_eq_add_one,mul_add,mul_one,mul_add] at h
    omega
  have g : x ≤ 2^(Nat.log 2 x+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  refine g.trans ((Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right r 1)).trans ?_)
  rw [netPay,add_assoc (Nat.log 2 y),pow_add,pow_add _ _ (d*t^k)]
  have a := Nat.pow_log_le_self 2 ne
  exact (Nat.mul_le_mul_right _ (a.trans pr)).trans_eq (by ring)

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthTraceEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Room for the repeated doubling of bit losses in each of the two numerical cases. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem net_reserve (big : 120000000 ≤ t) (dp : 0 < d)
    (bits : d*t^27187900 ≤ H) (h : 2^n ≤ t^z)
    (length : z+1 ≤ 26355940) (fit : z+k+1 ≤ 27187900) :
    2*(2^n*(netPay t H d k+t^4)+2) ≤ H := by
  have tp : 0 < t := by omega
  have a : t*(2^n*(H/testCount t)) ≤ H := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ ?_).trans (Nat.mul_div_le H (testCount t))
    unfold testCount
    exact (Nat.mul_le_mul_left _ h).trans (by rw [← pow_succ'];exact Nat.pow_le_pow_right tp length)
  have b : t*(2^n*(d*t^k)) ≤ H := by
    rw [show t*(2^n*(d*t^k))=d*(t*(2^n*t^k)) by ring]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))).trans ?_
    rw [← pow_add,← pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp fit)).trans bits
  have c : t*(2^n*t^4) ≤ H := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans ?_
    rw [← pow_add,← pow_succ']
    exact (Nat.pow_le_pow_right tp (by omega)).trans ((Nat.le_mul_of_pos_left _ dp).trans bits)
  have q : 1 ≤ t^4 := pow_pos tp _
  have w := Nat.mul_le_mul_left (2^n) q
  rw [mul_one] at w
  have e : 1 ≤ 2^n := pow_pos (by decide : 0 < (2:ℕ)) n
  have l (x : ℕ) (p : t*x ≤ H) : 16*x ≤ H :=
    (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans p
  have A := l _ a
  have B := l _ b
  have C := l _ c
  rw [netPay,mul_add (2^n),mul_add (2^n),mul_add (2^n),mul_one]
  omega

end

/-! The smaller net supplies a lower bound for both cardinalities. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E] in
theorem RangePair.cards (g : RangePair D T q t n A₁ A₂) (one : 1 ∈ D) :
    0 < A₁.card ∧ 2^Nat.log 2 A₁.card ≤ A₁.card ∧ A₁.card ≤ A₂.card := by
  have h := g.small.positive ⟨1,range_one one _ _ _⟩
  have w : n ≤ expandAt t*n := Nat.le_mul_of_pos_left n (height_pos _ _)
  exact ⟨h,Nat.pow_log_le_self 2 h.ne',g.large.bound _ (g.small.sub.trans
    (range_le one w)) g.small.sep⟩

omit [FiniteDimensional ℝ E] in
theorem unpack_size {z : ℕ} (p : 2*(2^j*(k+t^4)+2) ≤ H)
    (c : 2^H ≤ 2^charges t k j*z) : 2^(H/2) ≤ z := by
  have a := charge_bound (k:=k) (t:=t) (le_refl j)
  have b := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show charges t k j+H/2 ≤ H by omega)).trans c
  rw [pow_add] at b
  exact Nat.le_of_mul_le_mul_left b (by positivity)

end

/-! An almost invariant projection retains the seed trace on all short conjugates. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem projected_turn (k : commError P.starProjection Y ≤ a) (X : Rot E) :
    |tau (P.starProjection*op (Y*X*Y⁻¹))-tau (P.starProjection*op X)| ≤ a := by
  have e : tau (P.starProjection*op (Y*X*Y⁻¹)) - tau (P.starProjection*op X) =
      tau ((P.starProjection*op Y-op Y*P.starProjection)*op X*op Y⁻¹) := by
    rw [sub_mul,sub_mul,map_sub,map_mul op,map_mul op,← mul_assoc,← mul_assoc,
      mul_assoc (op Y) P.starProjection,mul_assoc (op Y),tau_comm (op Y),mul_assoc _ (op Y⁻¹) (op Y),
      ← map_mul op Y⁻¹ Y,inv_mul_cancel,map_one,mul_one]
  rw [e]
  refine (tau_bound _).trans ?_
  rw [op_right,op_right]
  exact k

theorem projected_mean [Nontrivial E] (h : A₁.Nonempty)
    (c : ∀ Y ∈ A₁, |tau (P.starProjection*op Y)-b| ≤ ε) :
    |b| ≤ ‖frame (lead P A₁)‖+ε := by
  have l := expect_le (s:=A₁) h (fun U u => (abs_le.mp (c U u)).2)
  have r := le_expect (s:=A₁) h (fun U u => (abs_le.mp (c U u)).1)
  have d : (𝔼 U ∈ A₁, tau (P.starProjection*op U)) = tau (lead P A₁) := by
    simpa only [mul_one,lead,tau_comm (rotMean A₁)] using mean_linear A₁ P.starProjection 1
  rw [expect_sub_distrib,expect_const h,d] at l r
  have j := inner_estimate (frame (lead P A₁)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  exact abs_le.mpr ⟨by linarith only [l,(abs_le.mp j).1],by linarith only [r,(abs_le.mp j).2]⟩

end

/-! The initial energy of any nonempty set of the chosen conjugates. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem seed_algebra (big : 120000000 ≤ t) (lo : k ≤ 40000000)
    (h : invPower t k ≤ a+(tower t 10000)⁻¹) : invPower t (k+k+1) ≤ a^2 := by
  have g : 6000001 ≤ t := by omega
  have u : (tower t 10000)⁻¹ ≤ invPower t 100000000 :=
    (inv_step big (by decide : 4 ≤ 10000)).trans (energy_precision big)
  have v := invPower_gain g (by omega : k < 100000000) (by norm_num : (2:ℝ) ≤ 6000001)
  have w := invPower_gain g (by omega : k+k < k+k+1) (by norm_num : (4:ℝ) ≤ 6000001)
  rw [← invPower_mul t k k] at w
  have e : invPower t k ≤ 2*a := by linarith only [u,h,v]
  linarith only [w,pow_le_pow_left₀ (invPower_pos g _).le e 2]

theorem Shield.seed [Nontrivial E] (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (one : 1 ∈ D)
    (u : A₁ ⊆ normalRange D T q n)
    (r : A₂ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (ne : A₂.Nonempty)
    (lo : k ≤ 40000000) (h : invPower t k ≤ |tau (P.starProjection*op X)|) :
    invPower t (k+k+1) ≤ level P A₂ := by
  have b : n*q ≤ heightN t 70000*n*q :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (height_pos _ _))
  refine seed_algebra big lo (h.trans (projected_mean ne ?_))
  intro Y y
  obtain ⟨U,p,rfl⟩ := mem_image.mp (r y)
  have e := pow_subset_pow_right one b (in_range.mp (u p)).1
  exact projected_turn (v.fix U e) X

end

/-! The length, bit cost and number of doubling steps used for each scale. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

structure Rate (b h z : ℕ) : Prop where
  room : (h+42)*8000 ≤ z*7999
  length : z+1 ≤ 26355940
  fit : z+b+1 ≤ 27187900

theorem rate_first : Rate 830604 26349400 26354400 := by
  constructor <;> decide

theorem rate_peak : Rate 9311304 17868700 17873700 := by
  constructor <;> decide

theorem rate_long : Rate 6092304 21087700 21092700 := by
  constructor <;> decide

theorem rate_middle : Rate 17110204 10069800 10074800 := by
  constructor <;> decide

theorem odds_high (big : 6000001 ≤ t)
    (fit : n+1000 ≤ w)
    (gain : ((15999/8000)^rounds t w*invPower t n)*(1-a) ≤ a)
    (gap : invPower t 1000 < 1-a) (hi : a ≤ 1) : False := by
  have e : power t (n+1000) < (15999/8000:ℝ)^rounds t w :=
    (power_mono big fit).trans_lt (rounds_growth _ _)
  have v := mul_lt_mul e gap.le (invPower_pos big 1000) ((power_pos big (n+1000)).le.trans e.le)
  have k := mul_lt_mul_of_pos_right v (invPower_pos big n)
  have u : power t (n+1000)*invPower t 1000*invPower t n=1 := by
    rw [mul_assoc,mul_comm (invPower t 1000),invPower_mul,invPower,
      mul_inv_cancel₀ (power_pos big _).ne']
  linarith only [k,hi,gain,u]

theorem odds_lower (big : 6000001 ≤ t) {x : ℝ} {w ℓ s : ℕ}
    (fit : s ≤ w+(ℓ+2))
    (gain : ((15999/8000)^rounds t w*invPower t s)*(1-x) ≤ x) :
    invPower t (ℓ+3) ≤ x := by
  have r : invPower t (ℓ+2) ≤ (15999/8000)^rounds t w*invPower t s := by
    refine le_trans ?_ (mul_le_mul (rounds_growth t w).le (invPower_mono big fit)
      (invPower_pos big _).le (by positivity))
    rw [invPower,invPower,← power_mul t w (ℓ+2),mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]
  by_contra! z
  have k : x < 1/2 := z.trans_le ((invPower_tiny big (by omega)).trans (by norm_num))
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-x by linarith only [k])
    (invPower_pos big (ℓ+2)).le
  have b := (mul_le_mul_of_nonneg_right r (show 0 ≤ 1-x by linarith only [k])).trans gain
  linarith only [a,b,z,invPower_gain big (by omega : ℓ+2 < ℓ+3) (by norm_num : (2:ℝ) ≤ 6000001)]

end

/-! Large separated families and the alternatives after projected ascent. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def Packet (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H j : ℕ) : Prop :=
  ∃ C, C ⊆ normalRange D T q (heightN t 215000*n) ∧ HSSeparated C (1/10^11) ∧
    2^(H/2) ≤ C.card ∧ invPower t j ≤ level P C

def Boost (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H k w : ℕ) : Prop :=
  w < k+k+1+1000 ∧
  ∀ j : ℕ, k+k+1 ≤ w+(j+2) → Packet D T P t n q H (j+3)

omit [FiniteDimensional ℝ E] in
theorem RangePair.conjugates (v : RangePair D T q t n A₁ A₂)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q (heightN t 200000*n))
    (c : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) :
    G₀ ⊆ normalRange D T q (heightN t 215000*n) := by
  intro Y y
  obtain ⟨U,u,rfl⟩ := mem_image.mp (c y)
  have e := range_act one sym x (in_range.mp (v.small.sub u)).1
  have h := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t 200000)) (by decide)
    (by decide : 200000 < 215000) (by decide : 3 ≤ 80000))
  have p := Nat.le_mul_of_pos_left n (height_pos t 200000)
  rw [mul_assoc] at h
  exact range_le one (by omega) e

end

/-! A quantitative energy increment from a well-separated set of conjugates. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem Platform.boost [Nontrivial E] (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w e)
    (x : X ∈ normalRange D T q (heightN t 200000*n))
    (lo : k ≤ 40000000) (h : invPower t k ≤ |tau (P.starProjection*op X)|)
    (sub : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (far : HSSeparated G₀ (1/10^11))
    (price : A₁.card ≤ G₀.card*2^(finrank ℝ E*t^b₀)) :
    Boost D T P t n q (Nat.log 2 A₁.card) k w := by
  obtain ⟨pair,scr,supp,factor⟩ := v
  have tp : 6000001 ≤ t := by omega
  obtain ⟨pos,a,b⟩ := pair.cards one
  have ne : G₀.Nonempty := by
    by_contra! f
    rw [f,card_empty,zero_mul] at price
    omega
  have seed := scr.seed big one pair.small.sub sub ne lo h
  have l := (invPower_mono tp (by omega : k+k+1 ≤ 90000000)).trans seed
  have cost := net_recoup big pair.slow pos.ne' price
  have r := net_reserve big (show 0 < finrank ℝ E from finrank_pos) pair.bits
    (rounds_length tp rate.room) rate.length rate.fit
  have u := pair.conjugates big one sym x sub
  obtain ⟨C,z,d,y,_,f⟩ := projected_rounds big g one sym pair.large supp factor u far cost l
    (invPower_pos tp _).le seed (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))) r)
    (a.trans b) le_rfl
  have sep : HSSeparated C (1/10^11) := fun _ s _ t => far _ (z s) _ (z t)
  have gap := level_gap big d sep P
  refine ⟨lt_of_not_ge (fun q => odds_high tp q f gap (level_le P (card_pos.mp (by omega)))),?_⟩
  intro j p
  exact ⟨C,z.trans u,sep,unpack_size r ((a.trans b).trans y),odds_lower tp p f⟩

end

/-! The conjugate count supplies the input to the ascent with no other price. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def Amplify (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H j w : ℕ) : Prop :=
  ∀ X ∈ normalRange D T q (heightN t 200000*n), LightAt X t j →
    ∀ k ≤ 40000000, invPower t k ≤ |tau (P.starProjection*op X)| → Boost D T P t n q H k w

theorem Platform.amplify [Nontrivial E]
    (v : Platform D T t n (reachField η (tower t 26638940)) Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w e)
    (pay : CountAt D T η t j b₀) :
    Amplify D T P t n (reachField η (tower t 26638940)) (Nat.log 2 A₁.card) j w := by
  intro X x l k lo h
  have a := v.1
  have z := a.span.trans (height_le big (by decide : 26595944 ≤ 26601440))
  have r := Nat.mul_le_mul_right n (height_le big (by decide : 200000 ≤ 240000))
  have u : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X l (range_normal one x big (r.trans z)) A₁
    (fun _ b => range_normal one (a.small.sub b) big (u.trans z)) a.small.sep
  exact v.boost big g one sym rate x lo h sub sep p

end

/-! Trace amplification at both lengths in the same range and on the same projection. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def TwoGains (D T : Finset (Rot E)) (P : Submodule ℝ E) (t n q H : ℕ) : Prop :=
  Amplify D T P t n q H 13311000 17868700 ∧
  Amplify D T P t n q H 7620000 10069800

theorem FieldData.gains [Finite I]
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1111112 4111134) (b : r ≤ t) :
    ∃ T Q law n P μ A C,
      FieldDesign t p (relatives s B) T J K Q law η ∧
      Platform (relatives s B) T t n (reachField η (tower t 26638940)) Q P μ A C ∧
      TwoGains (relatives s B) T P t n (reachField η (tower t 26638940)) (Nat.log 2 A.card) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨T,Q,law,m,_,h⟩ := z.counts g old a cp b
  obtain ⟨n,P,μ,A,C,_,v⟩ := m.platform z g
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  exact ⟨T,Q,law,n,P,μ,A,C,m,v,v.amplify z.big g one sym rate_peak (m.peak_count z g cp b),
    v.amplify z.big g one sym rate_middle h⟩

theorem Amplify.excludes (g : Amplify D T P t n q H j w)
    (x : X ∈ normalRange D T q (heightN t 200000*n)) (l : LightAt X t j)
    (lo : k ≤ 40000000) (b : k+k+1+1000 ≤ w) :
    |tau (P.starProjection*op X)| < invPower t k :=
  lt_of_not_ge fun h => b.not_gt (g X x l k lo h).1

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthExternalEnd -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! On the good directions a linear map with small off-line columns is uniformly close to one scalar. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem line_vector (s : ScalarList J K) (h : y ∈ fieldLine J K x)
    (n : ‖x‖ = 1)  :
    ∃ M, LineScalar J K M ∧ M x = y ∧ ‖M‖ ≤ ‖y‖ := by
  obtain ⟨l,u,r,v,rfl⟩ := mem_sup.mp h
  obtain ⟨i,h₁,j,h₂,rfl⟩ := mem_sup.mp u
  obtain ⟨k,h₃,g,h₄,rfl⟩ := mem_sup.mp v
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp h₁
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp h₂
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp h₃
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp h₄
  let M := a • (1:E →L[ℝ] E)+b • J+c • K+d • (J*K)
  have w : M x = a • x + b • J x + (c • K x + d • J (K x)) := by
    rw [← add_assoc]
    rfl
  refine ⟨M,⟨a,b,c,d,rfl⟩,w,?_⟩
  rw [← w]
  obtain ⟨q,p,e⟩ : Scaled M := s.scaled a b c d
  have id : ‖M x‖^2 = q := by
    rw [← real_inner_self_eq_norm_sq,← M.adjoint_inner_left]
    change ⟪(adjoint M * M) x,x⟫ = q
    rw [e,smul_apply,real_inner_smul_left]
    change q*⟪x,x⟫ = q
    rw [real_inner_self_eq_norm_sq,n,one_pow,mul_one]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_gram,e,norm_smul,Real.norm_of_nonneg p,← id]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  exact opNorm_le_bound _ zero_le_one fun z => by simp

theorem outside_subtract (g : GoodColumns J K Q M a) (l : LineScalar J K N) :
    GoodColumns J K Q (M-N) a := by
  intro x h e
  have w : N x ∈ (fieldLine J K x)ᗮᗮ := by rw [orthogonal_orthogonal]; exact l.line x
  rw [offLine,sub_apply,map_sub,((fieldLine J K x)ᗮ.starProjection_apply_eq_zero_iff).mpr w,sub_zero]
  exact g x h e

theorem uniform_scalar (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (p : 0 ≤ a)
    (g : GoodColumns J K Q M a) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ ‖M‖ ∧
      ‖vec (M-N)‖^2 ≤ dR E*(9*a)^2+dR Q*‖M-N‖^2 := by
  obtain ⟨x,h,e⟩ := perp_unit (P:=Q) (by omega)
  let P := fieldLine J K x
  obtain ⟨N,l,m,b⟩ := line_vector s (P.starProjection_apply_mem (M x)) e
  have r : ‖N‖ ≤ ‖M‖ := b.trans ((P.norm_starProjection_apply_le _).trans
    ((M.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) e.le)))
  refine ⟨N,l,r,hs_columns ?_⟩
  intro y hy u
  have w := line_control s f dim p (outside_subtract g l) hy u h e
  change ‖(M-N) y‖ ≤ ‖P.starProjection ((M-N) x)‖+9*a at w
  rwa [sub_apply M N x,map_sub,m,starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),
    sub_self,norm_zero,zero_add] at w

end

/-! Product bounds in the normalized Hilbert–Schmidt norm. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem frame_right_bound (M N : E →L[ℝ] E) : ‖frame (M*N)‖ ≤ ‖frame M‖*‖N‖ := by
  by_cases m : N = 0
  · rw [m,mul_zero,norm_zero,mul_zero]
    exact (frame_small _).trans_eq norm_zero
  have p := norm_pos_iff.mpr m
  have b : ‖‖N‖⁻¹ • N‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_cancel₀ p.ne']
  have h := vec_right_contraction M b
  rw [mul_smul_comm,vec_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,
    inv_mul_le_iff₀ p,mul_comm ‖N‖] at h
  rw [frame,frame,norm_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem frame_complement [Nontrivial E] (small : 10000*dR Q ≤ dR E)
    (p : 0 ≤ a) (m : ‖N‖ ≤ ‖M‖)
    (q : ‖vec (M-N)‖^2 ≤ dR E*(9*a)^2+dR Q*‖M-N‖^2) :
    ‖frame (M-N)‖ ≤ 9*a+‖M‖/50 := by
  have r := (norm_sub_le M N).trans (show ‖M‖+‖N‖ ≤ 2*‖M‖ by linarith only [m])
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) r 2) (dR_nonneg Q)
  have u := mul_le_mul_of_nonneg_right small (sq_nonneg ‖M‖)
  have dp := dR_pos (E:=E)
  have w := mul_nonneg dp.le (mul_nonneg p (norm_nonneg M))
  rw [vec_scale] at q
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ dp
  linarith only [q,v,u,w]

theorem scalar_residual [Nontrivial E] (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q+8 < finrank ℝ E) (small : 10000*dR Q ≤ dR E)
    (p : 0 ≤ a) (u : GoodColumns J K Q (op X) a) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ ‖offset X‖ ∧
      ‖frame (offset X-N)‖ ≤ 9*a+‖offset X‖/50 := by
  obtain ⟨N,l,m,b⟩ := uniform_scalar s f dim p (outside_subtract u (scalar_one J K))
  exact ⟨N,l,m,frame_complement small p m b⟩

end

/-! Cancellation of an external conjugation against a commuting operator. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem external_orthogonal (X : Rot E) (w : M*op Z=op Z*M) :
    ⟪frame M,frame (op (Z⁻¹*X*Z)-op X)⟫=0 := by
  have h := congrArg (adjoint (E:=E) (F:=E)) w
  rw [transpose_mul,transpose_mul,reverse_adj] at h
  rw [frame_inner,map_mul op,map_mul op,mul_sub,map_sub,← mul_assoc,← mul_assoc,← h,
    mul_assoc (op Z⁻¹),tau_comm _ (op Z),← mul_assoc,← map_mul,mul_inv_cancel,
    map_one,one_mul,sub_self]

theorem external_le (X : Rot E) (w : M*op Z=op Z*M) :
    ‖frame (op (Z⁻¹*X*Z)-op X)‖ ≤ ‖frame (op (Z⁻¹*X*Z)-op X-M)‖ := by
  rw [frame_sub _ M]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,real_inner_comm (frame M) _,external_orthogonal X w]
  linarith only [sq_nonneg ‖frame M‖]

omit [FiniteDimensional ℝ E] in
theorem relative_offset (X Y : Rot E) :
    op X*offset (X⁻¹*Y) = op Y-op X := by
  rw [offset,mul_sub,← map_mul, mul_inv_cancel_left,mul_one]

theorem external_gap (X : Rot E) (w : M*op Z=op Z*M) :
    ‖frame (offset (X⁻¹*(Z⁻¹*X*Z)))‖ ≤ 2*‖frame (op X-M)‖ := by
  have c : op (Z⁻¹*X*Z)-M=op Z⁻¹*(op X-M)*op Z := by
    rw [mul_sub,sub_mul,map_mul op,map_mul op,mul_assoc (op Z⁻¹) M,w,← mul_assoc,
      ← map_mul op Z⁻¹ Z,inv_mul_cancel,map_one,one_mul]
  rw [← frame_left X,relative_offset,frame_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (frame M) _).trans ?_
  rw [norm_sub_rev (frame M),← frame_sub, c,frame_right,frame_left,frame_sub,two_mul]

end

/-! Trading proximity to a scalar for proximity of a relative word to the identity. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

theorem relative_bound (x : ‖frame (op X-M)‖ ≤ a) (w : M*op Z=op Z*M)
    (v : N*op Z=op Z*N)
    (u : ‖N‖ ≤ ‖offset (X⁻¹*(Z⁻¹*X*Z))‖)
    (h : ‖frame (offset (X⁻¹*(Z⁻¹*X*Z))-N)‖ ≤ b) :
    ‖frame (offset (X⁻¹*(Z⁻¹*X*Z)))‖ ≤ b+a*‖offset (X⁻¹*(Z⁻¹*X*Z))‖ := by
  have r : M*N*op Z=op Z*(M*N) := by rw [mul_assoc,v,← mul_assoc,w,mul_assoc]
  rw [← frame_left X,relative_offset]
  refine (external_le X r).trans ?_
  have e : op (Z⁻¹*X*Z)-op X-M*N =
      op X*(offset (X⁻¹*(Z⁻¹*X*Z))-N)+(op X-M)*N := by
    rw [mul_sub,relative_offset,sub_mul]
    abel
  rw [e,frame,vec_add,smul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (frame_left X _).le.trans h
  exact (frame_right_bound _ _).trans (mul_le_mul x u (norm_nonneg _) ((norm_nonneg _).trans x))

theorem relative_small [Nontrivial E] (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q+8 < finrank ℝ E) (small : 10000*dR Q ≤ dR E)
    (p : 0 ≤ a) (u : GoodColumns J K Q (op (X⁻¹*(Z⁻¹*X*Z))) a)
    (x : ‖frame (op X-M)‖ ≤ 1/100) (w : M*op Z=op Z*M)
    (j : J*op Z=op Z*J) (k : K*op Z=op Z*K) :
    ‖frame (offset (X⁻¹*(Z⁻¹*X*Z)))‖ ≤ 9*a+‖offset (X⁻¹*(Z⁻¹*X*Z))‖/25 := by
  obtain ⟨N,l,r,b⟩ := scalar_residual s f dim small p u
  exact (relative_bound x w (l.comm j k) r b).trans
    (by linarith only [norm_nonneg (offset (X⁻¹*(Z⁻¹*X*Z)))])

end

/-! Absorbing the normalized scalar residual in the energy estimate. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]

theorem external_absorb (big : 120000000 ≤ t) (p : 0 ≤ a)
    (u : b^2 ≤ 4*a^2+(tower t 26603440)⁻¹)
    (v : a ≤ 9*(tower t 26604773)⁻¹+b/25) : b ≤ (tower t 26601440)⁻¹ := by
  have l := inv_gap big (by decide : 26601440 < 26603440)
    ((by norm_num : (4:ℝ) ≤ 80000).trans (tower_big (by omega : 6000001 ≤ t) _ (by decide)))
    (by omega : 2+1 ≤ t)
  have r := inv_const big (by decide : 26601440 < 26604773)
    (by decide) (by norm_num : (100:ℝ) ≤ 80000)
  by_contra! y
  have t₁ : a ≤ b/4 := by
    linarith only [y,r,v,inv_pos.mpr (tower_pos t 26601440)]
  have k := pow_le_pow_left₀ p t₁ 2
  have w := pow_lt_pow_left₀ y (inv_pos.mpr (tower_pos t 26601440)).le (by decide : 2 ≠ 0)
  linarith only [w,l,k,u,sq_nonneg b]

theorem external_price {d : ℕ} (big : 120000000 ≤ t) (dim : d ≤ t^74350000) :
    2*(2*((d:ℝ)*(tower t 26628940)⁻¹+2*(tower t 26601440)⁻¹)+
      (tower t 26601440)⁻¹) ≤ (tower t 26568940)⁻¹ := by
  have q : (d:ℝ) ≤ tower t 26601440 := by
    simpa using dim_fee big dim (by decide : 3 < 26601440)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have h := inv_fee big (by decide : 26601440 < 26628940) q
  linarith only [h,inv_const big (by decide : 26568940 < 26601440)
    (by decide) (by norm_num : (14:ℝ) ≤ 80000)]

end

/-! The relative word stays inside the normal window. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E] in
theorem range_turn (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q l) (y : Z ∈ D^(k*q))
    (big : 120000000 ≤ t) (hl : l ≤ heightN t 26598107)
    (hk : k ≤ heightN t 26598107) :
    turnComm X Z ∈ normalRange D T q (heightN t 26601440) := by
  have r := range_act one sym x (word_inv sym y)
  rw [inv_inv] at r
  refine range_le one ?_ (range_mul one (range_inv sym x) r)
  have w := height_factor big (le_refl (heightN t 26598107)) (by decide)
    (by decide : 26598107 < 26601440) (by decide : 4 ≤ 80000)
  omega

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem external_rank (big : 120000000 ≤ t) (high : t^73899000 < finrank ℝ E)
    (rank : finrank ℝ Q ≤ t^73825000) : 10000*dR Q ≤ dR E := by
  have u : 10000*finrank ℝ Q ≤ finrank ℝ E := calc
    _ ≤ t*t^73825000 := Nat.mul_le_mul (by omega) rank
    _ = t^73825001 := (pow_succ' _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 73825001 ≤ 73899000)).trans high.le
  unfold dR
  exact_mod_cast u

end

/-! Near a scalar the external commutator is very small in operator norm. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldDesign.external_comm [Nontrivial E]
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26638940)) l)
    (y : Z ∈ (relatives s B)^(k*reachField η (tower t 26638940)))
    (hl : l ≤ heightN t 26598107) (hk : k ≤ heightN t 26598107)
    (c : M*op Z=op Z*M) (h : ‖frame (op X-M)‖ ≤ 1/10^12) :
    commError (op X) Z ≤ (tower t 26601440)⁻¹ := by
  have a : 1 ∈ relatives s B := rel_one z.ne
  have r := range_turn a (relatives_inv s B) x y z.big hl hk
  obtain ⟨i,u,v⟩ := range_normal a r z.big le_rfl
  have e : ‖vec (offset (turnComm X Z))‖^2 ≤ dR E/10^20 := by
    rw [vec_scale,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ dR_pos.le
    have f : ‖frame (offset (turnComm X Z))‖ ≤ 2*(1/10^12) :=
      (external_gap X c).trans (by gcongr)
    exact (pow_le_pow_left₀ (norm_nonneg _) f 2).trans (by norm_num)
  have p : i ≤ heightN t 26603440 := u.trans (height_le z.big (by decide))
  have d := m.normal_spread z v p e
  unfold EnergyBound at d
  rw [vec_scale,← mul_assoc,mul_comm (4:ℝ) (dR E),mul_assoc,← mul_add] at d
  have g := (m.normal_both z (v.mono (pow_subset_pow_right a
    (window_mono z.big (by decide : 26604773 ≤ 26605440) η))) p e).1
  have rk := (pulse_ranks z.big z.high.le m.rank).1
  rw [← turn_norm]
  exact external_absorb z.big (norm_nonneg _)
    (le_of_mul_le_mul_left d dR_pos) (relative_small z.units m.field (by omega)
      (external_rank z.big z.high m.rank) (inv_pos.mpr (tower_pos _ _)).le g
      (h.trans (by norm_num)) c (word_central z.left y) (word_central z.right y))

end

/-! Every return persists on the same large projection. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem Shield.approx [Nontrivial E]
    (w : Shield (relatives s B) t n (reachField η (tower t 26638940)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26638940)) l)
    (hl : l ≤ heightN t 26598107) (r : 0 < n) (k : heightN t 80000*n ≤ heightN t 26598107)
    (c : LineScalar J K M) (h : ‖frame (op X-M)‖ ≤ 1/10^12) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ P.starProjection*N=N*P.starProjection ∧
      ‖(op X-N)*P.starProjection‖ ≤ (tower t 26568940)⁻¹ := by
  have f : Fixed ((relatives s B)^(heightN t 80000*n*reachField η (tower t 26638940)))
      id (op X) (tower t 26601440)⁻¹ := by
    intro Z y
    exact m.external_comm z x y hl k (c.comm (word_central z.left y) (word_central z.right y)) h
  obtain ⟨N,L,u,v⟩ := w.scalar m z r (norm_op X) (inv_pos.mpr (tower_pos _ _)).le f
  exact ⟨N,L,u,w.central m z L,v.trans (external_price z.big z.dim)⟩

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end

/-! FrontThirtyFourthReturnFlat -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace ThirtyFourth

/-! Powers in the scalar algebra. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem LineScalar.plus (u : LineScalar J K M) (v : LineScalar J K N) :
    LineScalar J K (M+N) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  obtain ⟨e,f,g,h,rfl⟩ := v
  exact ⟨a+e,b+f,c+g,d+h,by simp only [add_smul]; abel⟩

omit [FiniteDimensional ℝ E] in
theorem LineScalar.scale (u : LineScalar J K M) (x : ℝ) : LineScalar J K (x • M) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  exact ⟨x*a,x*b,x*c,x*d,by simp only [smul_add,mul_smul]⟩

theorem LineScalar.spin (u : LineScalar J K M) (s : ScalarList J K) :
    LineScalar J K (J*M) ∧ LineScalar J K (K*M) := by
  have f {A : E →L[ℝ] E} (h : A=0 ∨ Imaginary A) : ∃ b : ℝ, A*A=b • (1:E →L[ℝ] E) := by
    rcases h with rfl|g
    · exact ⟨0,by simp⟩
    exact ⟨-1,by rw [g.square,neg_one_smul]⟩
  obtain ⟨j,w⟩ := f (scalar_cases s).1
  obtain ⟨k,v⟩ := f (scalar_cases s).2.1
  have g := (field_skew s).2.2.2
  obtain ⟨a,b,c,d,rfl⟩ := u
  constructor
  · refine ⟨b*j,a,d*j,c,?_⟩
    simp only [mul_add,mul_smul_comm,mul_one,← mul_assoc J J K,w,smul_mul_assoc,one_mul,
      smul_smul]
    abel
  · refine ⟨c*k,-(d*k),a,-b,?_⟩
    have e : K*(J*K)=-(k • J) := by rw [← mul_assoc,g,neg_mul,mul_assoc,v,mul_smul_comm,mul_one]
    simp only [mul_add,mul_smul_comm,mul_one,e,g,v,smul_neg,neg_smul,smul_smul]
    abel

theorem LineScalar.times (u : LineScalar J K M) (v : LineScalar J K N)
    (s : ScalarList J K) : LineScalar J K (M*N) := by
  obtain ⟨a,b,c,d,rfl⟩ := u
  obtain ⟨l,r⟩ := v.spin s
  simp only [add_mul,smul_mul_assoc,one_mul,mul_assoc J K N]
  exact (((v.scale a).plus (l.scale b)).plus (r.scale c)).plus (((r.spin s).1).scale d)

theorem LineScalar.power (u : LineScalar J K M) (s : ScalarList J K) (j : ℕ) :
    LineScalar J K (M^j) := by
  induction j with
  | zero => exact ⟨1,0,0,0,by simp⟩
  | succ j ih => rw [pow_succ]; exact ih.times u s

end

/-! Orthogonality to scalar matrices over the full field. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem LineScalar.blank (s : ScalarList J K) (u : LineScalar J K N)
    (c : J*M=M*J) (e : ctau J M=0) : ⟪frame N,frame M⟫=0 := by
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  rw [ctau_re,Complex.zero_re] at a
  rw [ctau_im,Complex.zero_im] at b
  obtain ⟨j,k,g,h⟩ := field_skew s
  have r : tau (adjoint K*M) = 0 ∧ tau (adjoint (J*K)*M) = 0 := by
    rcases s with ⟨rfl,rfl⟩|⟨_,rfl⟩|⟨l,_,_⟩
    · simp
    · simp
    have f : (J*K)*J = -(J*(J*K)) := by rw [mul_assoc,h,mul_neg]
    rw [k,g,neg_mul,neg_mul,map_neg,map_neg,tau_invisible l h c,tau_invisible l f c,neg_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨u,v,w,m,rfl⟩ := u
  rw [frame_inner]
  simp only [map_add,map_smul,adjoint_one,add_mul,smul_mul_assoc,one_mul,a,b,r.1,r.2,
    smul_zero,add_zero]

theorem deviation_zero [Nontrivial E] (s : ScalarList J K) :
    ctau J (deviation J X)=0 := by
  have e := ctau_scale_product s (op X) 1
  rw [ctau_one (field_skew s).1,mul_one,mul_one] at e
  rw [deviation,ctau_sub,e,sub_self]

omit [FiniteDimensional ℝ E] in
theorem LineScalar.of_complex (J K : E →L[ℝ] E) (u : ℂ) :
    LineScalar J K (scaleMatrix J u) := ⟨u.re,u.im,0,0,by simp [scaleMatrix]⟩

end

/-! Converting scalar distance to a lower bound on bias. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem return_distance [Nontrivial E] (s : ScalarList J K) (u : LineScalar J K N)
    (c : J*op X=op X*J) :
    1-bias J X ≤ ‖frame (op X-N)‖^2 := by
  let R := scaleMatrix J (ctau J (op X))
  have n : LineScalar J K (N-R) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      u.plus ((LineScalar.of_complex J K (ctau J (op X))).scale (-1))
  have j : J*deviation J X=deviation J X*J := by
    have h : J*R=R*J := by
      simp only [R,scaleMatrix,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
    rw [deviation,mul_sub,sub_mul,c,h]
  have o := LineScalar.blank s n j (deviation_zero s)
  have d : op X-N=deviation J X-(N-R) := by unfold deviation R; abel
  rw [d,frame_sub,norm_sub_sq_real,real_inner_comm (frame (N-R)),o,deviation_square s]
  have q : bias J X ≤ 1 := rotTrace_bound s X
  have p : 0 ≤ bias J X := norm_nonneg _
  nlinarith only [mul_nonneg p (sub_nonneg.mpr q),sq_nonneg ‖frame (N-R)‖]

end

/-! Following the powers on a fixed summand and paying the complementary rank once. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem contract_powers [Nontrivial E] (u : ‖N‖ ≤ 1) (i : ℕ) : ‖N^i‖ ≤ 1 :=
  (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) u)

theorem powers_near [Nontrivial E] (u : ‖N‖ ≤ 1) (j : P.starProjection*N=N*P.starProjection)
    (b : ‖(op X-N)*P.starProjection‖ ≤ ε) (i : ℕ) :
    ‖(op (X^i)-N^i)*P.starProjection‖ ≤ (i:ℝ)*ε := by
  induction i with
  | zero => simp
  | succ i ih =>
    have f : Commute P.starProjection N := j
    have h : (op (X^(i+1))-N^(i+1))*P.starProjection =
        op X*((op (X^i)-N^i)*P.starProjection)+(op X-N)*P.starProjection*N^i := by
      rw [pow_succ',pow_succ',map_mul op, mul_assoc (op X-N),(f.pow_right i).eq,
        ← mul_assoc,← mul_assoc,← add_mul,mul_sub,sub_mul (op X) N]
      abel
    rw [h,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_op X)).trans ih)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (contract_powers u i)).trans b)

theorem powers_frame [Nontrivial E] (g : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) (tp : 0 < t)
    (u : ‖N‖ ≤ 1) (j : P.starProjection*N=N*P.starProjection)
    (b : ‖(op X-N)*P.starProjection‖ ≤ ε) (i : ℕ) :
    ‖frame (op (X^i)-N^i)‖^2 ≤ 2*((i:ℝ)*ε) + ((t:ℝ)^70000)⁻¹*4 := by
  let A := op (X^i)-N^i
  have h : ‖A‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (contract_powers u _)).trans_eq (by norm_num))
  have r : ‖adjoint A‖ ≤ 2 := (adjoint.norm_map _).le.trans h
  have x : ‖adjoint A*A*P.starProjection‖ ≤ 2*((i:ℝ)*ε) := by
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul r (powers_near u j b i) (norm_nonneg _) (by norm_num))
  have v : ‖adjoint A*A‖ ≤ 4 := (norm_mul_le _ _).trans
    ((mul_le_mul r h (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  rw [frame_square]
  exact (le_abs_self _).trans ((trace_near g tp x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (by positivity))))

end

/-! Range of the scalar approximation after taking powers. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem return_price (big : 120000000 ≤ t) (l : n ≤ heightN t 25488000) :
    2*((n:ℝ)*(tower t 26568940)⁻¹)+((t:ℝ)^70000)⁻¹*4 ≤ (invPower t 32400)^2 := by
  have h : 6000001 ≤ t := by omega
  have q : (n:ℝ) ≤ tower t 25488000 := by rw [← height_cast]; exact_mod_cast l
  have a := (inv_fee big (by decide : 25488000 < 26568940) q).trans
    (inv_step big (by decide : 20000 ≤ 25488000))
  have e := (energy_noise big).1.trans (invPower_mono h (by decide : 70000 ≤ 100000000))
  have f := invPower_gain h (by decide : 32400+32400 < 70000)
    (by norm_num : (6:ℝ) ≤ 6000001)
  have w : ((t:ℝ)^70000)⁻¹ = invPower t 70000 := by rw [invPower,power,Nat.cast_pow]
  rw [w,sq,invPower_mul]
  linarith only [e,a,f,invPower_pos h 70000]

end

/-! A high bias return is flat throughout the screen for orders. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem Platform.flat (v : Platform (relatives s B) T t n
      (reachField η (tower t 26638940)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (x : X ∈ normalRange (relatives s B) T (reachField η (tower t 26638940)) l)
    (hl : l ≤ heightN t 26598107) (b : 1-bias J X ≤ 1/10^28) :
    FlatPowers J X (heightN t 25488000) (invPower t 32400) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have h : ‖frame (deviation J X)‖ ≤ 1/10^12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [deviation_square z.units]
    nlinarith only [b,sq_nonneg (bias J X-1)]
  have k : heightN t 80000*n ≤ heightN t 26598107 := by
    exact (Nat.mul_le_mul_right n (height_le z.big (by decide : 80000 ≤ 240000))).trans
      (v.1.span.trans (height_le z.big (by decide)))
  obtain ⟨N,L,u,j,g⟩ := v.2.1.approx m z x hl v.1.pos k (LineScalar.of_complex _ _ _) h
  have c : Commute J (op X) := word_central z.left (in_range.mp x).1
  intro i hi
  have d : J*op (X^i)=op (X^i)*J := by rw [map_pow];exact (c.pow_right _).eq
  exact (return_distance z.units (L.power z.units i) d).trans
    ((powers_frame v.2.1.rk (by have := z.big;omega) u j g i).trans (return_price z.big hi))

end

end ThirtyFourth
end Front
end BGT.Gap.Power.Rotations
end
