/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhGridEnd

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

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

theorem range_normal (one : 1 ∈ D) (x : X ∈ normalRange D T (reachField η (tower t 26268770)) n)
    (big : 120000000 ≤ t) (l : n ≤ heightN t 26231270) :
    AtMost (D^windowN t 26234603 η) T (heightN t 26231270) X :=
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
    (dim : finrank ℝ E ≤ t^71300000) (ap : UDSeparated A₁ (2*gridTheta t)) :
    A₁.card ≤ 2^(t^174000000) := by
  have p : 0 < gridTheta t := inv_pos.mpr (tower_pos _ _)
  have h := (grid_fit big g).2.2
  have v : 1+gridTheta t ≤ (2:ℝ)^(t^26224603)*gridTheta t := by linarith only [h]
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
def testCount (t : ℕ) := t^25985770

theorem span_window (t : ℕ) :
    expandAt t^(t^2*testCount t) = heightN t 26225772 := by
  rw [expandAt,heightN,heightN,testCount,← pow_mul,← pow_add,← pow_add]

theorem cost_under (g : ProbeSpace t) :
    t^174000000 < 2^(t^2) := by
  have b := g.large
  have u : 0 < 174000000 := by decide
  refine (Nat.pow_lt_pow_left (Nat.lt_two_pow_self : t < 2^t) u.ne').trans_le ?_
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem slow_window (g : ProbeSpace t) (f : ℕ → ℕ) (pos : 0 < f 1)
    (cap : ∀ m, f m ≤ t^174000000) :
    ∃ n : ℕ, 0 < n ∧ expandAt t*n ≤ heightN t 26225772 ∧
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
  span : expandAt t*n ≤ heightN t 26225774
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
    (dim : finrank ℝ E ≤ t^71300000)
    (net : BestNet D A₁ (2*gridTheta t)) :
    Nat.log 2 A₁.card ≤ t^174000000 := by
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
    ∃ n A C, expandAt t*n ≤ heightN t 26225772 ∧ RangePair (relatives s B) T (reachField η (tower t 26268770)) t n A C := by
  let q := reachField η (tower t 26268770)
  let D := relatives s B
  have one : 1 ∈ D := rel_one z.ne
  have p : 0 ≤ 2*gridTheta t := by unfold gridTheta; have := tower_pos t 26222937; positivity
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
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n) (sn : expandAt t*n ≤ heightN t 26225772) :
    ∃ l A C, heightN t 25850000*n ≤ l ∧ RangePair (relatives s B) T (reachField η (tower t 26268770)) t l A C := by
  let q := reachField η (tower t 26268770)
  let D := relatives s B
  have one : 1 ∈ D := rel_one z.ne
  have p : 0 ≤ 2*gridTheta t := by unfold gridTheta; have := tower_pos t 26222937; positivity
  choose F h using (fun j : ℕ => best_net (normalRange D T q j) p)
  have sub : T ⊆ D^q := m.words.trans (pow_subset_pow_right one z.short_to_law)
  have u (j : ℕ) (p : 0 < j) := (h j).enough z.big g one sub m.apart m.many p
  have tp : 0 < t := by have := z.big;omega
  have dp : 0 < finrank ℝ E := lt_of_le_of_lt (Nat.zero_le _) z.high
  let e := heightN t 25850000*n
  have ep : 0 < e := Nat.mul_pos (height_pos _ _) pn
  obtain ⟨k,pk,l,v⟩ := slow_window g (fun j => Nat.log 2 (F (j*e)).card)
    (lt_of_lt_of_le (by positivity) (u (1*e) (by simpa using ep)))
    (fun j => (h _).ceiling z.big g z.dim)
  have b := z.big
  have w : n ≤ heightN t 26225772 := le_trans (Nat.le_mul_of_pos_left _ (height_pos _ _)) sn
  have ep₁ : e ≤ heightN t 26225773 := by
    refine (Nat.mul_le_mul (height_le b (by decide : 25850000 ≤ 26225772)) w).trans ?_
    rw [← sq]
    exact height_raise b (by decide) (by omega)
  have span : expandAt t*(k*e) ≤ heightN t 26225774 := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul (l.trans (height_le b (by decide : 26225772 ≤ 26225773))) ep₁).trans ?_
    rw [← sq]
    exact height_raise b (by decide) (by omega)
  rw [mul_assoc (expandAt t)] at v
  exact ⟨k*e,F (k*e),F (expandAt t*(k*e)),Nat.le_mul_of_pos_left e pk,
    Nat.mul_pos pk ep,span,h _,h _,u _ (Nat.mul_pos pk ep),v⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
