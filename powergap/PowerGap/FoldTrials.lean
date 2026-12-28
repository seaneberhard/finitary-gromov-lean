/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldMeans

/-! Average over subproducts. Conditioning on any one letter pairs
words which differ, up to a commutator error, by that letter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Real ContinuousLinearMap InnerProductSpace Sketch
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X U V Z : Rot E} {p q k m : ℕ} {a b δ ε : ℝ} {A B D : E →L[ℝ] E} {x : E}

section
variable {G : Type} [Group G] {f : G → ℝ} {l : List G}

def trials : List G → G → (G → ℝ) → ℝ
  | [], P, f => f P
  | u::s, P, f => (trials s P f + trials s (P*u) f)/2

theorem trials_sum {I : Type} (s : Finset I) (g : I → G → ℝ) (l : List G) (P : G) :
    trials l P (fun W => ∑ i ∈ s, g i W) = ∑ i ∈ s, trials l P (g i) := by
  induction l generalizing P with
  | nil => simp only [trials]
  | cons u l ih =>
    simp only [trials, ih, ← Finset.sum_add_distrib, Finset.sum_div]

theorem select [DecidableEq G] {C : Finset G} (one : 1 ∈ C)
    (h : ∀ u ∈ l, u ∈ C) (f : G → ℝ) (P : G) :
    ∃ W ∈ C^l.length, f (P*W) ≤ trials l P f := by
  induction l generalizing P with
  | nil => exact ⟨1,one_mem_pow one,by simp [trials]⟩
  | cons u l ih =>
    have hl : ∀ z ∈ l, z ∈ C := fun z hz => h _ (List.mem_cons_of_mem _ hz)
    rw [trials,List.length_cons,pow_succ']
    by_cases e : trials l P f ≤ trials l (P*u) f
    · obtain ⟨W,w,t⟩ := ih hl P
      refine ⟨W, ?_, by linarith only [t,e]⟩
      simpa only [one_mul] using mul_mem_mul one w
    · obtain ⟨W,w,t⟩ := ih hl (P*u)
      refine ⟨u*W, mul_mem_mul (h _ List.mem_cons_self) w, ?_⟩
      rw [← mul_assoc]
      linarith only [t,e]

variable {rep : G →* Rot E}

theorem charge {P u : G} (a : ce X (rep P) + ((u::l).length:ℝ)*δ ≤ ε)
    (e : ce X (rep u) ≤ δ) :
    ce X (rep (P*u)) + (l.length:ℝ)*δ ≤ ε := by
  rw [map_mul, ce.symm]
  have b := ce.mul (rep P) (rep u) X
  rw [ce.symm (rep P),ce.symm (rep u)] at b
  rw [List.length_cons,Nat.cast_succ] at a
  linarith only [b,a,e]

theorem trial_pair (f : G → ℝ)
    (h : ∀ P Q, ce X (rep P) ≤ ε → ce X (rep Q) ≤ ε →
      ud (X*rep P) (rep Q) ≤ ε → f P + f Q ≤ 2*b)
    (small : ∀ Y ∈ l, ce X (rep Y) ≤ δ)
    {P Q : G} (u : ce X (rep P) + (l.length:ℝ)*δ ≤ ε)
    (v : ce X (rep Q) + (l.length:ℝ)*δ ≤ ε)
    (e : ud (X*rep P) (rep Q) ≤ ε) :
    trials l P f + trials l Q f ≤ 2*b := by
  induction l generalizing P Q with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at u v
    exact h _ _ u v e
  | cons Y l ih =>
    have y := small Y List.mem_cons_self
    have z := (ce.nonneg _ _).trans y
    have c : ∀ V ∈ l, ce X (rep V) ≤ δ :=
      fun V w => small _ (List.mem_cons_of_mem _ w)
    have a := charge u y
    have d := charge v y
    rw [List.length_cons,Nat.cast_succ] at u v
    have lo := ih c (P := P) (Q := Q) (by linarith only [u,z]) (by linarith only [v,z]) e
    have hi := ih c a d (by rw [map_mul,map_mul,← mul_assoc,ud.right]; exact e)
    simp only [trials]
    linarith only [lo,hi]

theorem trial_letter {Y : G} (f : G → ℝ) (hy : Y ∈ l)
    (h : ∀ P Q, ce (rep Y) (rep P) ≤ ε → ce (rep Y) (rep Q) ≤ ε →
      ud (rep Y*rep P) (rep Q) ≤ ε → f P + f Q ≤ 2*b)
    (small : ∀ W ∈ l, ce (rep Y) (rep W) ≤ δ)
    {P : G} (u : ce (rep Y) (rep P) + (l.length:ℝ)*δ ≤ ε) :
    trials l P f ≤ b := by
  induction l generalizing P with
  | nil => simp at hy
  | cons W l ih =>
    have y := small W List.mem_cons_self
    have z := (ce.nonneg _ _).trans y
    have c : ∀ V ∈ l, ce (rep Y) (rep V) ≤ δ :=
      fun V w => small _ (List.mem_cons_of_mem _ w)
    have a := charge u y
    rw [List.length_cons,Nat.cast_succ] at u
    have lo : ce (rep Y) (rep P) + (l.length:ℝ)*δ ≤ ε := by linarith only [u,z]
    rw [trials]
    rcases List.mem_cons.mp hy with (eq|e)
    · subst W
      have d : ud (rep Y*rep P) (rep (P*Y)) ≤ ε := by
        rw [map_mul]
        exact (le_add_of_nonneg_right (by positivity : 0 ≤ (l.length:ℝ)*δ)).trans lo
      linarith only [trial_pair f h c lo a d]
    · linarith only [ih e c lo, ih e c a]

end

end BGT.Gap.Power.Rotations.ShortProbes
