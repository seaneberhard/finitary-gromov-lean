/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSeventeenthPowerEnd

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Seventeenth

/-! A fixed number of steps suffices to take the bias below one per cent. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem deficit_limit : 1 < (201/200:ℝ)^20000*(1/10^28) := by
  have a : (2:ℝ) ≤ (201/200:ℝ)^200 := by norm_num
  have k := pow_le_pow_left₀ (by norm_num) a 100
  rw [← pow_mul] at k
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2^100*(1/10^28))
    (mul_le_mul_of_nonneg_right k (by norm_num))

theorem deficit_step (lo : 1/100 < a) (hi : 1/10^28 ≤ 1-a) (step : b ≤ a^2+1/10^40) :
    (201/200)*(1-a) ≤ 1-b := by
  have p := mul_nonneg (sub_nonneg.mpr lo.le) (le_trans (by norm_num) hi)
  linarith only [p,hi,step]

theorem deficit_base (i : ℕ) : (1:ℝ)/10^28 ≤ (201/200)^i*(1/10^28) :=
  le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))

end

/-! Iterating the short commutator step until the trace is small. -/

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

def SquareStep (D T : Finset (Rot E)) (J : E →L[ℝ] E) (t n q : ℕ) : Prop :=
  ∀ l, 150000 ≤ l → l ≤ 170000 → ∀ X ∈ normalRange D T q (heightN t l*n),
    ∃ Y ∈ normalRange D T q (heightN t (l+1)*n), SquaresBias 2 (1/10^40) J X Y

theorem SquareStep.descend (s : SquareStep D T J t n q)
    (x : X ∈ normalRange D T q (heightN t 150000*n)) (a : 1/100 < bias J X)
    (d : 1/10^28 ≤ 1-bias J X) :
    ∃ i ≤ 20000, ∃ Y ∈ normalRange D T q (heightN t (150000+i)*n),
      1/20000 ≤ bias J Y ∧ bias J Y ≤ 1/100 := by
  by_contra! bad
  have induct (i : ℕ) (h : i ≤ 20000) :
      ∃ Y ∈ normalRange D T q (heightN t (150000+i)*n),
        1/100 < bias J Y ∧ (201/200)^i*(1/10^28) ≤ 1-bias J Y := by
    induction i with
    | zero => exact ⟨X,x,a,by rw [pow_zero,one_mul]; exact d⟩
    | succ i ih =>
      obtain ⟨Y,y,b,c⟩ := ih (by omega)
      obtain ⟨Z,z,v⟩ := s _ (by omega) (by omega) Y y
      have g : 1/20000 ≤ bias J Z := by
        linarith only [v.lower,pow_le_pow_left₀ (by norm_num) b.le 2]
      refine ⟨Z,z,bad (i+1) h _ z g,?_⟩
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 201/200)).trans
        (deficit_step b ((deficit_base _).trans c) v.upper)
  obtain ⟨Y,_,_,b⟩ := induct 20000 le_rfl
  exact deficit_limit.not_ge (b.trans (sub_le_self _ (norm_nonneg _)))

end

/-! Projected trace after one more squaring. -/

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

theorem Shield.strong [Nontrivial E] (v : Shield D t n q Q P)
    (big : 120000000 ≤ t) (a : 1/20000 ≤ bias J X)
    (g : SquaresBias 2 (1/10^40) J X Y) :
    invPower t 2 ≤ |tau (P.starProjection*op Y)| := by
  have b : 6000001 ≤ t := by omega
  have u : invPower t 2 ≤ 1/10^15 := by
    have y : (120000000:ℝ) ≤ t := by exact_mod_cast big
    rw [invPower,power,Nat.cast_pow]
    exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) y 2)).trans (by norm_num)
  have e := corner_error v.rk (by omega) (op Y)
  rw [axis_orthogonal_op,mul_sub,mul_one,map_sub,tau_comm (op Y)] at e
  have h : |tau (op Y)-tau (P.starProjection*op Y)| ≤ invPower t 2 := by
    refine (e.trans (mul_le_of_le_one_right (by positivity) (norm_op Y))).trans ?_
    rw [← Nat.cast_pow]
    exact invPower_mono b (by decide : 2 ≤ 70000)
  linarith only [u,g.real,(abs_le.mp h).2,pow_le_pow_left₀ (by norm_num) a 2,
    le_abs_self (tau (P.starProjection*op Y))]

theorem SquareStep.high [Nontrivial E] (s : SquareStep D T J t n q)
    (a : TwoGains D T P t n q H) (v : Shield D t n q Q P)
    (p : SpreadStep D T J P t n q) (o : 1 ∈ D) (big : 120000000 ≤ t) :
    HighLaw D T J t n q := by
  intro X x k
  by_contra! bad
  obtain ⟨i,u,Y,y,b,c⟩ := s.descend x k bad.le
  obtain ⟨Z,z,f⟩ := s _ (by omega) (by omega) Y y
  obtain ⟨V,h,g,l⟩ := p _ (by omega) (by omega) Z z (f.second c) 2 (by decide) (v.strong big b f)
  have r := range_le o (Nat.mul_le_mul_right n
    (height_le big (by omega : 150000+i+1+1 ≤ 200000))) h
  exact (a.1.excludes r g (by decide : 2+2+1000 ≤ 40000000) (by decide)).not_ge l

end

/-! Reducing to two specified matrix assertions in the same configuration. -/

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

theorem FieldData.remaining [Finite I] (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (base : divisorBase ≤ t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1195220 4195244) (b : r ≤ t) :
    ∃ T Q law n P μ A C,
      FieldDesign t p (relatives s B) T J K Q law η ∧
      Platform (relatives s B) T t n (reachField η (tower t 25328770)) Q P μ A C ∧
      ¬ (SquareStep (relatives s B) T J t n (reachField η (tower t 25328770)) ∧
        SpreadStep (relatives s B) T J P t n (reachField η (tower t 25328770))) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨T,Q,law,n,P,μ,A,C,m,v,f,d⟩ := z.selection g old a cp b
  refine ⟨T,Q,law,n,P,μ,A,C,m,v,?_⟩
  rintro ⟨h,r⟩
  have hi := h.high f v.2.1 r (rel_one z.ne) z.big
  exact (d hi).forbid hi r z.units v.2.1 z.big g base (rel_one z.ne) z.high

end

end Seventeenth
end Front
end BGT.Gap.Power.Rotations
