/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSeventeenthArcResult

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Seventeenth

/-! Conjugate the inverse word so the Gram entry represents the desired commutator. -/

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

open scoped commutatorElement

def commFrame (P : Submodule ℝ E) (X U : Rot E) :=
  frame (op ((U⁻¹*X*U)⁻¹)*P.starProjection)

theorem comm_dot [Nontrivial E] (P : Submodule ℝ E) (X U V : Rot E) :
    ⟪commFrame P X U,commFrame P X V⟫ =
      tau (P.starProjection*op ((U⁻¹*X*U)*(V⁻¹*X*V)⁻¹)) := by
  rw [commFrame,commFrame,frame_inner,transpose_mul,proj_adj,adj_op_inv,inv_inv,
    ← mul_assoc,tau_comm _ P.starProjection,← mul_assoc,← mul_assoc,proj_sq,
    mul_assoc,← map_mul]

theorem comm_one [Nontrivial E] (P : Submodule ℝ E) (X U : Rot E) :
    ⟪commFrame P X U,frame (op (1 : Rot E))⟫ =
      tau (P.starProjection*op (U⁻¹*X*U)) := by
  rw [commFrame,frame_inner,transpose_mul,proj_adj,adj_op_inv,inv_inv,map_one,mul_one]

theorem comm_close [Nontrivial E] {U : Rot E}
    (h : commError P.starProjection U ≤ a) (X V : Rot E) :
    |tau (P.starProjection*op ⁅X,U*V⁻¹⁆)-⟪commFrame P X U,commFrame P X V⟫| ≤ a := by
  rw [comm_dot]
  have d : ⁅X,U*V⁻¹⁆ = U*((U⁻¹*X*U)*(V⁻¹*X*V)⁻¹)*U⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [d]
  exact projected_turn h _

end

/-! Taking expectations keeps the square of the projected trace. -/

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

open scoped commutatorElement

variable [Nontrivial E]

omit [DecidableEq (Rot E)] in
theorem comm_center (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ a) (X : Rot E) :
    |tau (P.starProjection*op X)| ≤ ‖μ.mean (commFrame P X)‖+a := by
  have d := mean_atoms μ (fun _ => tau (P.starProjection*op X))
    (fun U => ⟪commFrame P X U,frame (op (1 : Rot E))⟫) (δ := a) (by
      intro i hi
      rw [comm_one]
      have v := projected_turn (h i hi) (i.2⁻¹*X*i.2)
      rwa [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_assoc,
        mul_inv_cancel,mul_one] at v)
  erw [μ.mean_const,← μ.mean_inner (commFrame P X) (frame (op (1 : Rot E)))] at d
  have s := inner_estimate (μ.mean (commFrame P X)) (frame_unit (1 : Rot E)).le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp d).1,(abs_le.mp s).1],
    by linarith only [(abs_le.mp d).2,(abs_le.mp s).2]⟩

theorem comm_square (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ a) (X : Rot E) :
    ‖μ.mean (commFrame P X)‖^2 ≤
      (symLaw μ).mean (fun U => tau (P.starProjection*op ⁅X,U⁆))+a := by
  rw [sym_eval,← real_inner_self_eq_norm_sq]
  have d := mean_atoms μ (fun V => μ.mean (fun U => tau (P.starProjection*op ⁅X,U*V⁻¹⁆)))
    (fun V => ⟪commFrame P X V,μ.mean (commFrame P X)⟫) (δ := a) (by
      intro j _
      erw [real_inner_comm (μ.mean (commFrame P X)) (commFrame P X j.2),
        μ.mean_inner (commFrame P X) (commFrame P X j.2)]
      exact mean_atoms _ _ _ (fun i hi => comm_close (h i hi) X _))
  erw [← μ.mean_inner (commFrame P X) (μ.mean (commFrame P X))] at d
  linarith only [(abs_le.mp d).1]

end

/-! The cost of exceptional atoms is below the squared projected trace. -/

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

theorem comm_gain (big : 120000000 ≤ t) (lo : k ≤ 4850000)
    (h : invPower t k ≤ a+(tower t 10000)⁻¹) (r : a^2 ≤ b+(tower t 10000)⁻¹)
    (p : δ ≤ (power t 12500000)⁻¹) :
    invPower t (k+k+1000) ≤ b-δ := by
  have q : 6000001 ≤ t := by omega
  have u : (tower t 10000)⁻¹ ≤ invPower t 100000000 :=
    (inv_step big (by decide : 4 ≤ 10000)).trans (energy_precision big)
  have v := (seed_algebra big (by omega : k ≤ 40000000) h).trans r
  have j (i : ℕ) (d : k+k+1 < i) := invPower_gain q d (by norm_num : (3:ℝ) ≤ 6000001)
  change δ ≤ invPower t 12500000 at p
  linarith only [j 100000000 (by omega),j 12500000 (by omega),j (k+k+1000) (by omega),p,u,v]

end

/-! A single atom attains the target trace and the required projection estimates. -/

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

open scoped commutatorElement

theorem comm_atom [Nontrivial E] (big : 120000000 ≤ t) (lo : k ≤ 4850000)
    (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ (tower t 10000)⁻¹)
    (x : invPower t k ≤ |tau (P.starProjection*op X)|)
    {F : Rot E → ℝ} (p : ∀ U, 0 ≤ F U) (a : (symLaw μ).mean F ≤ (power t 12500000)⁻¹) :
    ∃ i ∈ (symLaw μ).atoms, F i.2 ≤ 1 ∧
      invPower t (k+k+1000) ≤ |tau (P.starProjection*op ⁅X,i.2⁆)| := by
  have v := comm_gain big lo (x.trans (comm_center h X)) (comm_square h X) a
  let f := fun U : Rot E => tau (P.starProjection*op ⁅X,U⁆)
  obtain ⟨i,u,b⟩ := max_mark (symLaw μ) (fun V => f V-F V)
  have d : (symLaw μ).mean (fun V => f V-F V) = (symLaw μ).mean f-(symLaw μ).mean F := by
    simp only [Law.mean,smul_sub,sum_sub_distrib]
  rw [d] at b
  have r := v.trans b
  have e : f i.2 ≤ 1 := (le_abs_self _).trans (by
    simpa only [strength,pow_one] using (strength_unit P ⁅X,i.2⁆ 1).2)
  have y := invPower_pos (by omega : 6000001 ≤ t) (k+k+1000)
  exact ⟨i,u,by linarith only [y,e,r],(r.trans (sub_le_self _ (p _))).trans (le_abs_self _)⟩

end

/-! The spectral spreading step on the surviving subspace. -/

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

theorem FieldDesign.spreads (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n)
    (w : Shield (relatives s B) t n (reachField η (tower t 25328770)) Q P) :
    SpreadStep (relatives s B) T J P t n (reachField η (tower t 25328770)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  have c (i : Mark E) (r : i ∈ law.atoms) :
      commError P.starProjection i.2 ≤ (tower t 10000)⁻¹ := by
    have j : 0 < heightN t 70000*n := Nat.mul_pos (height_pos _ _) pn
    exact w.fix i.2 (pow_subset_pow_right o (Nat.le_mul_of_pos_left _ j) (m.atom o r))
  intro l h _ X x b k lo e
  obtain ⟨F,p,y,v⟩ := m.arc g a z.high z.units (word_central z.left (in_range.mp x).1) b
  obtain ⟨i,r,j,f⟩ := comm_atom z.big lo c e p y
  have t₁ := m.diffs o (relatives_inv s B) r
  exact ⟨_,range_comm z.big o (relatives_inv s B) pn h x t₁,v i.2 (word_central z.left t₁) j,f⟩

end

/-! Contradiction in the scalar case from the two previously separated induction inputs. -/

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

theorem FieldData.false_of_prior [Finite I] (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (base : divisorBase ≤ t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1195220 4195244) (b : r ≤ t) :
    False := by
  obtain ⟨T,Q,law,n,P,μ,A,C,m,v,h⟩ := z.spread_remaining g base old a cp b
  exact h (m.spreads z g v.1.pos v.2.1)

end

end Seventeenth
end Front
end BGT.Gap.Power.Rotations
