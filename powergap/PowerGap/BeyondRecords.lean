/- Growth project. A small list detects differences of the translated units.
   Apache-2.0. -/
module
public import PowerGap.BeyondFrames

@[expose] public noncomputable section
namespace Growth.FewTests
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
theorem maximal [Fintype I] (z : I → ℝ) (x : I) :
    ∃ i, |z x| ≤ |z i| ∧ ∀ j, |z j| ≤ |z i| := by
  obtain ⟨i,_,h⟩ := exists_max_image univ (fun j => |z j|) ⟨x,mem_univ _⟩
  exact ⟨i,h _ (mem_univ _),fun j => h _ (mem_univ _)⟩

theorem count [Fintype I] (y : I → E) (p : 0 ≤ δ)
    (lo : ∀ i, (Fintype.card I:ℝ)*δ < ‖y i‖^2)
    (cross : ∀ i j, i ≠ j → |⟪y i,y j⟫| ≤ δ) :
    Fintype.card I ≤ finrank ℝ E := by
  by_contra h
  have neg : ¬LinearIndependent ℝ y := fun s => h s.fintype_card_le_finrank
  obtain ⟨z,a,x,u⟩ := Fintype.not_linearIndependent_iff.mp neg
  obtain ⟨i,v,m⟩ := maximal z x
  have b := (abs_pos.mpr u).trans_le v
  have w : (∑ j, z j*⟪y j,y i⟫) = 0 := by
    have e := congrArg (fun v => ⟪v,y i⟫) a
    simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using e
  rw [← add_sum_erase _ _ (mem_univ i),real_inner_self_eq_norm_sq] at w
  have t : |z i| *‖y i‖^2 ≤ (Fintype.card I:ℝ)*(|z i| *δ) := by
    rw [←abs_of_nonneg (sq_nonneg ‖y i‖),←abs_mul,eq_neg_of_add_eq_zero_left w,abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => |z i| *δ) ?_).trans ?_)
    · intro j hj
      rw [abs_mul]
      exact mul_le_mul (m j) (cross _ _ (mem_erase.mp hj).1) (abs_nonneg _) (abs_nonneg _)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_univ _))) (by positivity)
  exact (mul_lt_mul_of_pos_left (lo i) b).not_ge (t.trans_eq (by ring))
end Growth.FewTests
end
@[expose] public noncomputable section
namespace Growth.FewTests
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
structure Witness (φ : I → F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F)
    (P : Submodule ℝ F) (m : ℕ) (α : ℝ) where
  x : I
  y : I
  z : I
  q : Fin 4
  χ : Fin m → F
  row : Row φ J K P x y z q χ
  bad : ¬ CloseAt φ J K P x y z q α

def Checks (φ : I → F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F)
    (P : Submodule ℝ F) (D : Finset I) (α β : ℝ) :=
  ∀ x y q, (∀ z ∈ D, CloseAt φ J K P x y z q β) →
    ∀ z, CloseAt φ J K P x y z q α

variable {Y Z₀ : Witness φ J K P m α}

def Witness.test (Y Z : Witness φ J K P m α) (β : ℝ) :=
  CloseAt φ J K P Y.x Y.y Z.x Y.q β ∧ CloseAt φ J K P Y.x Y.y Z.y Y.q β

def Witness.col (Y : Witness φ J K P m α) (j : Fin m) :=
  diff φ J K Y.x Y.y Y.q (φ Y.z (Y.χ j))

theorem Witness.large (Y : Witness φ J K P m α) (s : Family φ J K P δ)
    (jk : ScalarList J K) (a : 0 ≤ α) (j : Fin m) :
    α^2 < ‖Y.col j‖^2 + 8*δ := by
  have p := Y.bad
  unfold CloseAt at p
  push Not at p
  obtain ⟨v,u,n,g⟩ := p
  exact (pow_lt_pow_left₀ g a (by decide : 2 ≠ 0)).trans_le
    (variation s jk u n (Y.row.base.mem _) (Y.row.base.norm _) _ _ _ _)

theorem Witness.orth (s : Family φ J K P δ) (jk : ScalarList J K) (p : 0 ≤ β)
    {u : Fin n → Witness φ J K P m α}
    (v : ∀ i j, i ≠ j → (u i).test (u j) β ∨ (u j).test (u i) β)
    (t : 4*δ ≤ 2*β) (i j : Fin n × Fin m) (d : i ≠ j) :
    |⟪(u i.1).col i.2,(u j.1).col j.2⟫| ≤ 2*β := by
  obtain ⟨i,x⟩ := i
  obtain ⟨j,y⟩ := j
  by_cases h : i = j
  · subst j
    have f := (u i).row.base
    exact (FieldFrames.cross s (f.mem x) (f.norm x) (f.mem y) (f.norm y)
      (f.orth x y (fun e => d (by rw [e]))) _ _ _ _).trans t
  rcases v _ _ h with ⟨a,b⟩|⟨a,b⟩
  · rw [real_inner_comm]
    exact (u j).row.later jk _ _ _ _ _ a b p ((u i).row.base.norm x)
  exact (u i).row.later jk _ _ _ _ _ a b p ((u j).row.base.norm y)
end Growth.FewTests
end
@[expose] public noncomputable section
namespace Growth.FewTests
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
theorem build (jk : ScalarList J K) (d : 4*m+3*finrank ℝ P ≤ finrank ℝ F)
    (h : ∀ D : Finset I, D.card ≤ 2*n → ¬ Checks φ J K P D α β) :
    ∃ u : Fin n → Witness φ J K P m α,
      ∀ i j, i ≠ j → (u i).test (u j) β ∨ (u j).test (u i) β := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (fun D b => h D (by omega))
    let D := univ.image (fun i => (u i).x) ∪ univ.image (fun i => (u i).y)
    have w : D.card ≤ 2*(n+1) := by
      apply (card_union_le _ _).trans
      refine (Nat.add_le_add card_image_le card_image_le).trans ?_
      simp
      omega
    have a := h D w
    unfold Checks at a
    push Not at a
    obtain ⟨x,y,q,g,z,p⟩ := a
    obtain ⟨χ,b⟩ := row jk d φ x y z q
    let Y : Witness φ J K P m α := ⟨x,y,z,q,χ,b,p⟩
    have f (j : Fin n) : Y.test (u j) β :=
      ⟨g _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))),
       g _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))⟩
    refine ⟨Fin.cons Y u,?_⟩
    intro i j l
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (l rfl).elim
    · exact .inl (f _)
    · exact .inr (f _)
    exact v _ _ (fun e => l (congrArg Fin.succ e))

theorem tests (s : Family φ J K P δ) (jk : ScalarList J K)
    (d : 4*m+3*finrank ℝ P ≤ finrank ℝ F) (k : finrank ℝ E < n*m)
    (p : 0 ≤ α) (b : 0 ≤ β) (e : 4*δ ≤ 2*β)
    (l : (n:ℝ)*m*(2*β)+8*δ ≤ α^2) :
    ∃ D : Finset I, D.card ≤ 2*n ∧ Checks φ J K P D α β := by
  by_contra! h
  obtain ⟨u,v⟩ := build jk d h
  have a := count (fun i : Fin n × Fin m => (u i.1).col i.2)
    (by positivity : 0 ≤ 2*β) (fun i => by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
      linarith only [(u i.1).large s jk p i.2,l]) (Witness.orth s jk b v e)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at a
  exact k.not_ge a
end Growth.FewTests
end


/- Growth project. A well-conditioned set of test columns must be small.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TestingProfiles
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
def Cost (Y : I → F → E) (b : ℝ) (p : F → E) : Prop :=
  ∀ (l : (F → E) →ₗ[ℝ] ℝ) (d : ℝ), 0 ≤ d → (∀ i, |l (Y i)| ≤ d) → |l p| ≤ b*d

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem Cost.seed (Y : I → F → E) (h : 1 ≤ b₀) (i : I) :
    Cost Y b₀ (Y i) := by
  intro l d e m
  exact (m i).trans (le_mul_of_one_le_left e h)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem Cost.mono (a : Cost Y b₀ p) (b : b₀ ≤ b₁) : Cost Y b₁ p :=
  fun l d e m => (a l d e m).trans (mul_le_mul_of_nonneg_right b e)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem Cost.two (a : Cost Y b₀ p) (b : Cost Y b₀ q) (r : 0 ≤ b₀) (s : 0 ≤ δ)
    (T : (F → E) → (F → E) → ℝ)
    (l : ∀ x, ∃ L : (F → E) →ₗ[ℝ] ℝ, ∀ z, L z = T z x)
    (t : ∀ x, ∃ L : (F → E) →ₗ[ℝ] ℝ, ∀ z, L z = T x z)
    (h : ∀ x y, |T (Y x) (Y y)| ≤ δ) :
    |T p q| ≤ b₀*(b₀*δ) := by
  obtain ⟨L,e⟩ := l q
  rw [←e]
  apply a _ _ (mul_nonneg r s)
  intro i
  obtain ⟨M,u⟩ := t (Y i)
  rw [e,←u]
  exact b _ _ s (fun j => by rw [u];exact h _ _)
end Growth.TestingProfiles
end
@[expose] public noncomputable section
namespace Growth.TestingProfiles
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
def column (φ : I → F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (z : I) (l : Fin 4)
    (x : I) (v : F) := member (φ x) J K l (φ z v)

theorem column_norm (jk : ScalarList J K) (φ : I → F →ₗᵢ[ℝ] E) (z : I) (l : Fin 4)
    (x : I) (v : F) : ‖column φ J K z l x v‖ ≤ ‖v‖ :=
  ((member (φ x) J K l).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (member_norm jk _ l)).trans_eq ((φ z).norm_map _))

def probe (v : F) (x : E) : (F → E) →ₗ[ℝ] ℝ where
  toFun := fun p => ⟪p v,x⟫
  map_add' := by intros;simp [inner_add_left]
  map_smul' := by intros;simp [real_inner_smul_left]

theorem across (fam : Family φ J K P δ) (z : I) (l : Fin 4)
    (a : Cost (column φ J K z l) b₀ p) (b : Cost (column φ J K z l) b₀ q)
    (r : 0 ≤ b₀) (s : 0 ≤ δ)
    (u : v ∈ Pᗮ) (pv : ‖v‖ = 1) (y : w ∈ Pᗮ) (pw : ‖w‖ = 1) (e : Apart J K v w) :
    |⟪p v,q w⟫| ≤ b₀*(b₀*δ) :=
  a.two b r s (fun x y => ⟪x v,y w⟫)
    (fun x => ⟨probe v (x w),fun _ => rfl⟩)
    (fun x => ⟨probe w (x v),fun _ => real_inner_comm ..⟩)
    (fun i j => FieldFrames.off (fam i j z l l) u pv y pw e)

theorem along (fam : Family φ J K P δ) (jk : ScalarList J K) (z : I) (l : Fin 4)
    (a : Cost (column φ J K z l) b₀ p) (b : Cost (column φ J K z l) b₀ q)
    (r : 0 ≤ b₀) (s : 0 ≤ δ)
    (u : v ∈ Pᗮ) (pv : ‖v‖ = 1) (y : w ∈ Pᗮ) (pw : ‖w‖ = 1) :
    |⟪p v,q v⟫ - ⟪p w,q w⟫| ≤ b₀*(b₀*(2*δ)) := by
  apply a.two b r (by positivity : 0 ≤ 2*δ) (fun x y => ⟪x v,y v⟫ - ⟪x w,y w⟫)
    (fun x => ⟨probe v (x v)-probe w (x w),fun _ => rfl⟩)
    (fun x => ⟨probe v (x v)-probe w (x w),fun _ => congrArg₂ (·-·) (real_inner_comm ..)
      (real_inner_comm ..)⟩)
  exact fun i j => FieldFrames.diag (fam i j z l l) jk u pv y pw
end Growth.TestingProfiles
end
@[expose] public noncomputable section
namespace Growth.TestingProfiles
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
structure BasisAt (u : Fin n → F → E) (v : F) : Prop where
  norm : ∀ i, ‖u i v‖ = 1
  off : ∀ i j, i ≠ j → ⟪u i v,u j v⟫ = 0

theorem card_bound (fam : Family φ J K P δ) (jk : ScalarList J K) (z : I) (l : Fin 4)
    (a : ∀ i, Cost (column φ J K z l) b₀ (u i))
    (e : BasisAt u v) (hv : v ∈ Pᗮ) (pv : ‖v‖ = 1)
    (r : 0 ≤ b₀) (s : 0 ≤ δ) (size : 4*m ≤ finrank ℝ Pᗮ)
    (small : ((n:ℝ)*m+1)*(b₀*(b₀*(2*δ))) < 1) : n*m ≤ finrank ℝ E := by
  obtain ⟨χ,f⟩ := frame jk size
  suffices Fintype.card (Fin n × Fin m) ≤ finrank ℝ E by simpa only
    [Fintype.card_prod,Fintype.card_fin] using this
  apply FewTests.count (fun i : Fin n × Fin m => u i.1 (χ i.2)) (by positivity :
    0 ≤ b₀*(b₀*(2*δ)))
  · rintro ⟨i,j⟩
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    have p := along fam jk z l (a i) (a i) r s hv pv (f.mem j) (f.norm j)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.norm,one_pow] at p
    change _ < ‖u i (χ j)‖^2
    linarith only [abs_le.mp p,small]
  rintro ⟨i,j⟩ ⟨i',k⟩ h
  change |⟪u i (χ j),u i' (χ k)⟫| ≤ _
  by_cases c : j = k
  · subst k
    have p := along fam jk z l (a i) (a i') r s (f.mem j) (f.norm j) hv pv
    rw [e.off _ _ (fun g => h (by rw [g])),sub_zero] at p
    exact p
  refine (across fam z l (a i) (a i') r s (f.mem _) (f.norm _) (f.mem _) (f.norm _)
    (f.orth j k c)).trans ?_
  gcongr
  linarith
end Growth.TestingProfiles
end
@[expose] public noncomputable section
namespace Growth.TestingProfiles
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
def coeff (u : Fin n → F → E) (v : F) (p : F → E) (i : Fin n) :=
  ⟪p v,u i v⟫
def rest (u : Fin n → F → E) (v : F) (p : F → E) :=
  p - ∑ i, coeff u v p i • u i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem BasisAt.coeff_le (h : BasisAt u v) (g : ‖p v‖ ≤ 1) (i) :
    |coeff u v p i| ≤ 1 := by
  rw [coeff,←Real.norm_eq_abs]
  exact (norm_inner_le_norm ..).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (h.norm i).le).trans g)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem BasisAt.orth (h : BasisAt u v) (p : F → E) (i) :
    ⟪rest u v p v,u i v⟫ = 0 := by
  rw [rest,Pi.sub_apply,Finset.sum_apply,inner_sub_left,sum_inner,sum_eq_single i]
  · rw [Pi.smul_apply,real_inner_smul_left,real_inner_self_eq_norm_sq,h.norm,one_pow,mul_one]
    exact sub_self _
  · intro j _ g
    rw [Pi.smul_apply,real_inner_smul_left,h.off _ _ g,mul_zero]
  simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem BasisAt.rest_cost (h : BasisAt u v) (g : ‖Y x₀ v‖ ≤ 1)
    (a : ∀ i, Cost Y b₀ (u i)) (r : 1 ≤ b₀) :
    Cost Y (((n:ℝ)+1)*b₀) (rest u v (Y x₀)) := by
  intro l d e m
  rw [rest,map_sub,map_sum,add_mul,one_mul,add_mul,add_comm (n*b₀*d)]
  refine (abs_sub ..).trans (add_le_add ((m _).trans (le_mul_of_one_le_left e r)) ?_)
  rw [mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have y (i : Fin n) : |l (coeff u v (Y x₀) i • u i)| ≤ b₀*d := by
    rw [map_smul,smul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.coeff_le g i)).trans (a i l d e m)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => y i)
end Growth.TestingProfiles
end
@[expose] public noncomputable section
namespace Growth.TestingProfiles
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem BasisAt.extend (h : BasisAt u v) (g : ‖Y x₀ v‖ ≤ 1)
    (a : ∀ i, Cost Y b₀ (u i)) (r : 1 ≤ b₀)
    (pos : 0 < δ) (e : δ < ‖rest u v (Y x₀) v‖) (fit : (n:ℝ)+1 ≤ b₁*δ) (b : 1 ≤ b₁) :
    ∃ t : Fin (n+1) → F → E, BasisAt t v ∧ ∀ i, Cost Y (b₀*b₁) (t i) := by
  let w := rest u v (Y x₀)
  have d : 0 < ‖w v‖ := pos.trans e
  have y : ‖(‖w v‖⁻¹ • w) v‖ = 1 := by
    rw [Pi.smul_apply,norm_smul,norm_inv,Real.norm_of_nonneg d.le,inv_mul_cancel₀ d.ne']
  have o (j) : ⟪(‖w v‖⁻¹ • w) v,u j v⟫ = 0 := by
    rw [Pi.smul_apply,real_inner_smul_left,show ⟪w v,u j v⟫ = 0 from h.orth _ _,mul_zero]
  refine ⟨Fin.cons (‖w v‖⁻¹ • w) u,⟨?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.cases
    · exact y
    exact h.norm _
  · intro i j y
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (y rfl).elim
    · exact o _
    · rw [real_inner_comm]
      exact o _
    exact h.off _ _ (fun e => y (congrArg Fin.succ e))
  intro i
  cases i using Fin.cases
  · change Cost Y _ (‖w v‖⁻¹ • w)
    intro l c cp m
    rw [map_smul,smul_eq_mul,abs_mul,abs_inv,abs_norm,inv_mul_le_iff₀ d]
    refine (h.rest_cost g a r l c cp m).trans ?_
    have q := fit.trans (mul_le_mul_of_nonneg_left e.le (by linarith : 0 ≤ b₁))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q
      (by linarith : 0 ≤ b₀)) cp).trans_eq (by unfold w;ring)
  exact (a _).mono (le_mul_of_one_le_right (by linarith) b)
end Growth.TestingProfiles
end
@[expose] public noncomputable section
namespace Growth.TestingProfiles
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem greedy (g : ∀ x, ‖Y x v‖ ≤ 1) (pos : 0 < ε)
    (b : 1 ≤ b₁) (fit : (n:ℝ) ≤ b₁*ε)
    (h : ∀ k < n, ∀ t : Fin k → F → E, BasisAt t v → ∃ x, ε < ‖rest t v (Y x) v‖) :
    ∃ t : Fin n → F → E, BasisAt t v ∧ ∀ i, Cost Y (b₁^n) (t i) := by
  induction n with
  | zero => exact ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one] at fit
    obtain ⟨t,r,a⟩ := ih (by linarith) (fun k hk => h k (by omega))
    obtain ⟨x,p⟩ := h _ (by omega : n < n+1) t r
    rw [pow_succ]
    exact r.extend (g _) a (one_le_pow₀ b) pos p fit b

theorem chart (fam : Family φ J K P δ) (jk : ScalarList J K) (z : I) (l : Fin 4)
    (hv : v ∈ Pᗮ) (pv : ‖v‖ = 1) (pos : 0 < ε)
    (b : 1 ≤ b₁) (fit : (n:ℝ) ≤ b₁*ε)
    (s : 0 ≤ δ) (size : 4*m ≤ finrank ℝ Pᗮ) (wide : finrank ℝ E < n*m)
    (small : ((n:ℝ)*m+1)*(b₁^n*(b₁^n*(2*δ))) < 1) :
    ∃ k < n, ∃ t : Fin k → F → E, BasisAt t v ∧
      ∀ x, ‖rest t v (column φ J K z l x) v‖ ≤ ε := by
  by_contra! h
  obtain ⟨t,d,e⟩ := greedy (Y:=column φ J K z l) (v:=v)
    (fun x => (column_norm jk _ _ _ x _).trans_eq pv) pos b fit h
  have y : 0 ≤ b₁ := by linarith
  exact wide.not_ge (card_bound fam jk z l e d hv pv (by positivity) s size small)
end Growth.TestingProfiles
end

/- Growth project. Integer records of a simultaneous test.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CodingTests
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
def bin (L : ℕ) (x : ℝ) : Fin (2*L+1) :=
  ⟨min ⌊(x+1)*L⌋₊ (2*L),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem valid (L : ℕ) (h : |x| ≤ 1) :
    (bin L x).val = ⌊(x+1)*L⌋₊ := by
  have w : (x+1)*L ≤ 2*(L:ℝ) := mul_le_mul_of_nonneg_right
    (by linarith only [(abs_le.mp h).2]) (Nat.cast_nonneg _)
  apply min_eq_left
  apply Nat.floor_le_of_le
  simpa using w

theorem same (p : 0 < L) (v : |x| ≤ 1) (w : |y| ≤ 1) (e : bin L x = bin L y) :
    |x-y| ≤ (L:ℝ)⁻¹ := by
  have g := congrArg Fin.val e
  rw [valid L v,valid L w] at g
  have i := Nat.floor_le (mul_nonneg (by linarith only [(abs_le.mp v).1] : 0 ≤ x+1)
    (Nat.cast_nonneg (α:=ℝ) L))
  have j := Nat.floor_le (mul_nonneg (by linarith only [(abs_le.mp w).1] : 0 ≤ y+1)
    (Nat.cast_nonneg (α:=ℝ) L))
  have m := Nat.lt_floor_add_one ((x+1)*L)
  have n := Nat.lt_floor_add_one ((y+1)*L)
  rw [g] at i m
  rw [←one_div,le_div_iff₀ (Nat.cast_pos.mpr p),← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L),←abs_mul]
  exact abs_le.mpr (by constructor <;> linarith only [m,n,i,j])

def code (v : F) (u : Fin k → F → E) (Y : I → F → E) (n L : ℕ) (x : I) :
    Fin n → Fin (2*L+1) :=
  fun j => if h : j.val < k then bin L (coeff u v (Y x) ⟨j.val,h⟩) else 0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem coord {u : Fin k → F → E} (b : BasisAt u v) (d : k < n) (g : ∀ x, ‖Y x v‖ ≤ 1)
    (p : 0 < L) (e : code v u Y n L x₀ = code v u Y n L x₁) (j : Fin k) :
    |coeff u v (Y x₀) j-coeff u v (Y x₁) j| ≤ (L:ℝ)⁻¹ := by
  apply same p (b.coeff_le (g _) j) (b.coeff_le (g _) j)
  have q := congrFun e (⟨j.val,j.isLt.trans d⟩ : Fin n)
  simpa only [code,dite_eq_left j.isLt] using q
end Growth.CodingTests
end
@[expose] public noncomputable section
namespace Growth.CodingTests
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem compare {u : Fin k → F → E} (b : BasisAt u v) (d : k < n) (g : ∀ x, ‖Y x v‖ ≤ 1)
    (z : ∀ x, ‖rest u v (Y x) v‖ ≤ (L:ℝ)⁻¹)
    (p : 0 < L) (e : code v u Y n L x₀ = code v u Y n L x₁) :
    ‖Y x₀ v-Y x₁ v‖ ≤ ((n:ℝ)+2)*(L:ℝ)⁻¹ := by
  let T (i : Fin k) := (coeff u v (Y x₀) i-coeff u v (Y x₁) i) • u i v
  have y : Y x₀ v-Y x₁ v = (rest u v (Y x₀) v-rest u v (Y x₁) v)+∑ i, T i := by
    simp only [rest,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,T,sub_smul,sum_sub_distrib]
    abel
  have t : ‖∑ i, T i‖ ≤ (n:ℝ)*(L:ℝ)⁻¹ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (L:ℝ)⁻¹) ?_).trans ?_)
    · intro i _
      unfold T
      rw [norm_smul,b.norm,mul_one,Real.norm_eq_abs]
      exact coord b d g p e _
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    gcongr
  rw [y]
  refine (norm_add_le _ _).trans ?_
  linarith only [norm_sub_le (rest u v (Y x₀) v) (rest u v (Y x₁) v),z x₀,z x₁,t]

theorem test_code (fam : Family φ J K P δ) (jk : ScalarList J K) (z : I) (l : Fin 4)
    (hv : v ∈ Pᗮ) (pv : ‖v‖ = 1) (p : 0 < L)
    (b : 1 ≤ b₁) (fit : (n:ℝ) ≤ b₁*(L:ℝ)⁻¹)
    (s : 0 ≤ δ) (size : 4*m ≤ finrank ℝ Pᗮ) (wide : finrank ℝ E < n*m)
    (small : ((n:ℝ)*m+1)*(b₁^n*(b₁^n*(2*δ))) < 1)
    (e : 0 ≤ β) (price : (((n:ℝ)+2)*(L:ℝ)⁻¹)^2+8*δ ≤ β^2) :
    ∃ c : I → Fin n → Fin (2*L+1), ∀ x y, c x = c y → CloseAt φ J K P x y z l β := by
  obtain ⟨k,u,t,d,w⟩ := chart fam jk z l hv pv (by positivity) b fit s size wide small
  refine ⟨code v t (column φ J K z l) n L,?_⟩
  intro x y h w₁ m₁ n₁
  apply le_of_sq_le_sq _ e
  have q := compare d u (fun x => (column_norm jk φ z l x v).trans_eq pv) w p h
  exact (variation fam jk m₁ n₁ hv pv x y z l).trans
    ((add_le_add (pow_le_pow_left₀ (norm_nonneg _) q 2) le_rfl).trans price)
end Growth.CodingTests
end
@[expose] public noncomputable section
namespace Growth.CodingTests
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
theorem fibre {T : Type} [Fintype T] [Nonempty T] (f : I → T) (s : Finset I) :
    ∃ V ⊆ s, s.card ≤ V.card*Fintype.card T ∧ ∀ x ∈ V, ∀ y ∈ V, f x = f y := by
  have p : 0 < (Fintype.card T:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨y,_,h⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s:=s) (t:=univ) (f:=f) (b:=(s.card:ℝ)/Fintype.card T) (fun _ _ => mem_univ _)
    univ_nonempty (by rw [card_univ,nsmul_eq_mul,mul_div_cancel₀ _ p.ne'])
  refine ⟨_,filter_subset (fun x => f x = y) s,?_,?_⟩
  · exact_mod_cast (div_le_iff₀ p).mp h
  exact fun _ g _ k => (mem_filter.mp g).2.trans (mem_filter.mp k).2.symm

abbrev Index (D : Finset I) (n L : ℕ) := D → Fin 4 → Fin n → Fin (2*L+1)

theorem volume (D : Finset I) (n L : ℕ) (h : D.card ≤ 2*n) :
    Fintype.card (Index D n L) ≤ (2*L+1)^(8*n^2) := by
  simp only [Index,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,←pow_mul]
  refine Nat.pow_le_pow_right (by omega) ?_
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

structure Budget (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : Submodule ℝ F)
    (n m L : ℕ) (α β δ b : ℝ) : Prop where
  dim : 4*m+3*finrank ℝ P ≤ finrank ℝ F
  wide : finrank ℝ E < n*m
  ap : 0 ≤ α
  bp : 0 ≤ β
  dp : 0 ≤ δ
  lp : 0 < L
  grid : 4*δ ≤ 2*β
  compare : (n:ℝ)*m*(2*β)+8*δ ≤ α^2
  base : 1 ≤ b
  fit : (n:ℝ) ≤ b*(L:ℝ)⁻¹
  small : ((n:ℝ)*m+1)*(b^n*(b^n*(2*δ))) < 1
  price : (((n:ℝ)+2)*(L:ℝ)⁻¹)^2+8*δ ≤ β^2
end Growth.CodingTests
end
@[expose] public noncomputable section
namespace Growth.CodingTests
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
theorem match_all (fam : Family φ J K P δ) (jk : ScalarList J K)
    (b : Budget E F P n m L α β δ b₁) (s : Finset I) :
    ∃ V ⊆ s, s.card ≤ V.card*(2*L+1)^(8*n^2) ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ z l, CloseAt φ J K P x y z l α := by
  obtain ⟨D,d,t⟩ := FewTests.tests fam jk b.dim b.wide b.ap b.bp b.grid b.compare
  have r : 4*m ≤ finrank ℝ Pᗮ := by
    have := P.finrank_add_finrank_orthogonal
    have := b.dim
    omega
  have mx : 0 < m := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt b.wide)
  obtain ⟨w,h,p⟩ := FieldFrames.unit Pᗮ (by omega)
  choose a g using (fun (z : D) (l : Fin 4) =>
    test_code fam jk z l h p b.lp b.base b.fit b.dp r b.wide b.small b.bp b.price)
  let cost (x : I) : Index D n L := fun z l => a z l x
  obtain ⟨V,u,v,k⟩ := fibre cost s
  refine ⟨V,u,v.trans (Nat.mul_le_mul_left _ (volume _ _ _ d)),?_⟩
  intro x hx y hy z l
  apply t x y l _ z
  intro w hw
  exact g ⟨w,hw⟩ l x y (congrFun (congrFun (k _ hx _ hy) ⟨w,hw⟩) l)
end Growth.CodingTests
end

/- Growth project. Parameter estimates for recording the shifted units.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.RecordScale
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
open CodingTests WordScales
open Real (log exp log_le_log log_le_log_iff exp_le_exp)
variable {e e₀ e₁ : ℝ}
def ampl (c : Window) := stepCount c.t 999500
def narrow (c : Window) := ⌈scale c.t 15⌉₊
def deep (c : Window) := ⌈scale c.t 2999990⌉₊
def loss (c : Window) (a : ℕ) := ((ampl c:ℝ)^a)⁻¹

theorem ceil (c : Window) (p : 0 ≤ e) :
    scale c.t e ≤ (⌈scale c.t e⌉₊:ℝ) ∧ (⌈scale c.t e⌉₊:ℝ) ≤ 2*scale c.t e := by
  have x := one_scale (NumericalWindow.positive c.time).le p
  exact ⟨Nat.le_ceil _,by linarith only [x,Nat.ceil_lt_add_one (scale_pos c.t e).le]⟩

theorem n_spec (c : Window) :
    scale c.t 15 ≤ (narrow c:ℝ) ∧ (narrow c:ℝ) ≤ 2*scale c.t 15 := ceil c (by norm_num)
theorem m_spec (c : Window) :
    scale c.t 2999990 ≤ (deep c:ℝ) ∧ (deep c:ℝ) ≤ 2*scale c.t 2999990 := ceil c (by norm_num)
theorem big (c : Window) : 10^15 ≤ (ampl c:ℝ) :=
  (by unfold scale;linarith only [c.time,Real.add_one_le_exp ((999500:ℝ)*c.t)] :
    (10:ℝ)^15 ≤ scale c.t 999500).trans (WordScales.bound c.time (by norm_num) (by norm_num))
theorem pos (c : Window) : 0 < (ampl c:ℝ) := Nat.cast_pos.mpr (WordScales.pos ..)
theorem one (c : Window) : 1 ≤ (ampl c:ℝ) := by linarith only [big c]
theorem loss_pos (c : Window) (a : ℕ) : 0 < loss c a := inv_pos.mpr (pow_pos (pos c) a)
theorem loss_anti (c : Window) (p : a ≤ b) : loss c b ≤ loss c a :=
  inv_anti₀ (pow_pos (pos _) _) (pow_le_pow_right₀ (one _) p)
theorem shift (c : Window) (a b : ℕ) :
    (ampl c:ℝ)^b*loss c (a+b) = loss c a := by
  have m := pos c
  rw [loss,loss,pow_add]
  field_simp
theorem cost (c : Window) (p : x ≤ (ampl c:ℝ)) (q : a+1 ≤ b) :
    x*loss c b ≤ loss c a := by
  refine (mul_le_mul p (loss_anti c q) (loss_pos ..).le (pos c).le).trans_eq ?_
  simpa only [pow_one] using shift c a 1
end Growth.RecordScale
end
@[expose] public noncomputable section
namespace Growth.RecordScale
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
open CodingTests WordScales
open Real (log exp log_le_log log_le_log_iff exp_le_exp)
variable {e e₀ e₁ : ℝ}
theorem wide (s : NumericalWindow.Sized c) (p : (d:ℝ) ≤ scale c.t 3000001) :
    d < narrow c*deep c := by
  have u := NumericalWindow.more s.high (by norm_num : (2:ℝ) ≤ 10^90)
    (by norm_num : (3000001:ℝ)+1 ≤ 15+2999990)
  rw [scale_add] at u
  have v := mul_le_mul (n_spec c).1 (m_spec c).1 (scale_pos ..).le (Nat.cast_nonneg _)
  have y : (d:ℝ) < (narrow c:ℝ)*(deep c:ℝ) := by
    linarith only [u,p,v,scale_pos c.t 3000001]
  exact_mod_cast y

theorem tall (s : NumericalWindow.Sized c) (p : 2*scale c.t 2999999 ≤ (d:ℝ))
    (q : k ≤ thresholdRank c) :
    4*deep c+3*k ≤ d := by
  have m := NumericalWindow.more s.high (by norm_num : (8:ℝ) ≤ 10^90)
    (by norm_num : (2999990:ℝ)+1 ≤ 2999999)
  have n := NumericalWindow.more s.high (by norm_num : (6:ℝ) ≤ 10^90)
    (by norm_num : (2999800:ℝ)+1 ≤ 2999999)
  have k₀ := (Nat.cast_le.mpr q).trans (rank_limit c)
  have y : 4*(deep c:ℝ)+3*(k:ℝ) ≤ (d:ℝ) := by
    linarith only [p,m,n,k₀,(m_spec c).2]
  exact_mod_cast y

theorem fit (s : NumericalWindow.Sized c) :
    (narrow c:ℝ)+2 ≤ ampl c ∧ (narrow c:ℝ)*deep c+1 ≤ ampl c := by
  have u := mul_le_mul (n_spec c).2 (m_spec c).2 (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (n_spec c).2)
  have p := NumericalWindow.more s.high (by norm_num : (5:ℝ) ≤ 10^90)
    (by norm_num : (15:ℝ)+2999990+1 ≤ 3000010)
  rw [scale_add] at p
  have k := WordScales.bound c.time (by norm_num : (2:ℝ) ≤ 999500)
    (by norm_num : (3000010:ℝ) ≤ 1000000000)
  have l := NumericalWindow.large s.high (by norm_num : (1:ℝ) ≤ 2999990)
  have y := (m_spec c).1
  have n := (n_spec c).1
  have v := NumericalWindow.large s.high (by norm_num : (1:ℝ) ≤ 15)
  have d := mul_le_mul_of_nonneg_left (show 2 ≤ (deep c:ℝ) by linarith only [l,y])
    (Nat.cast_nonneg (α:=ℝ) (narrow c))
  have m := one_scale (NumericalWindow.positive c.time).le (by norm_num : (0:ℝ) ≤ 15+2999990)
  rw [scale_add] at m
  unfold ampl
  constructor <;> linarith only [m,p,u,d,k,n,v]
end Growth.RecordScale
end
@[expose] public noncomputable section
namespace Growth.RecordScale
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
open CodingTests WordScales
open Real (log exp log_le_log log_le_log_iff exp_le_exp)
variable {e e₀ e₁ : ℝ}
theorem available (s : NumericalWindow.Sized c) :
    (ampl c:ℝ)^(2000*(narrow c+1)) ≤ (c.B:ℝ) := by
  have g : 2000*((narrow c:ℝ)+1)*(2*scale c.t 999500) ≤ scale c.t 999600 := by
    have h := NumericalWindow.more s.high (by norm_num : (12000:ℝ) ≤ 10^90)
      (by norm_num : (15:ℝ)+999500+1 ≤ 999600)
    rw [scale_add] at h
    have q := one_scale (NumericalWindow.positive c.time).le (by norm_num : (0:ℝ) ≤ 15)
    have v := mul_le_mul_of_nonneg_right
      (show (narrow c:ℝ)+1 ≤ 3*scale c.t 15 by linarith only [q,(n_spec c).2])
      (scale_pos c.t 999500).le
    linarith only [v,h]
  rw [s.medium]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (hi c.time (by norm_num : (0:ℝ) ≤ 999500)) _).trans ?_
  rw [←Real.exp_nat_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact (exp_le_exp.mpr g).trans (lo ..)

theorem negligible (s : NumericalWindow.Sized c) :
    16*err c 1 ≤ loss c 900 := by
  have h := available s
  have p := pos c
  have m := bp c
  rw [err,pow_one,loss,←div_eq_mul_inv,←one_div,div_le_div_iff₀ m (pow_pos p _),one_mul]
  refine (mul_le_mul_of_nonneg_right (show 16 ≤ (ampl c:ℝ) by linarith only [big c])
    (by positivity)).trans ?_
  rw [←pow_succ']
  exact (pow_le_pow_right₀ (one _) (by omega : 901 ≤ 2000*(narrow c+1))).trans h

theorem savings (s : NumericalWindow.Sized c) :
    ((narrow c:ℝ)*deep c+1)*(((ampl c:ℝ)^401)^narrow c*
      (((ampl c:ℝ)^401)^narrow c*(2*(16*err c 1)))) < 1 := by
  have h := available s
  have p := pos c
  have m := bp c
  have t := one c
  have v : 32 < (ampl c:ℝ) := by linarith only [big c]
  rw [err,pow_one,←pow_mul]
  calc
    _ = ((narrow c:ℝ)*deep c+1)*32*((ampl c:ℝ)^(401*narrow c)*(ampl c:ℝ)^(401*narrow c))/c.B := by ring
    _ < ((ampl c:ℝ)*(ampl c:ℝ))*((ampl c:ℝ)^(401*narrow c)*(ampl c:ℝ)^(401*narrow c))/c.B := by
      have a := (fit s).2
      apply div_lt_div_of_pos_right _ m
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 32)).trans_lt
        (mul_lt_mul_of_pos_left v p)
    _ ≤ 1 := by
      rw [div_le_iff₀ m,one_mul,←sq,←pow_add,←pow_add]
      exact (pow_le_pow_right₀ t (by omega)).trans h
end Growth.RecordScale
end
@[expose] public noncomputable section
namespace Growth.RecordScale
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
open CodingTests WordScales
open Real (log exp log_le_log log_le_log_iff exp_le_exp)
variable {e e₀ e₁ : ℝ}
theorem sum_price (s : NumericalWindow.Sized c) :
    4*(16*err c 1) ≤ 2*loss c 300 ∧
    (narrow c:ℝ)*deep c*(2*loss c 300)+8*(16*err c 1) ≤ (loss c 100)^2 ∧
    (((narrow c:ℝ)+2)*((ampl c:ℝ)^400)⁻¹)^2+8*(16*err c 1) ≤ (loss c 300)^2 := by
  have d := negligible s
  have a := (fit s).1
  have b := (fit s).2
  have t := big c
  have e := cost c (by linarith only [b] : (narrow c:ℝ)*deep c ≤ ampl c)
    (by decide : 299+1 ≤ 300)
  have f := cost c a (by decide : 399+1 ≤ 400)
  have i := loss_anti c (by decide : 299 ≤ 900)
  have j := cost c (by linarith only [t] : (10:ℝ) ≤ ampl c) (by decide : 200+1 ≤ 299)
  have l := cost c (by linarith only [t] : (9:ℝ) ≤ ampl c) (by decide : 600+1 ≤ 798)
  have u := cost c (by linarith only [t] : (4:ℝ) ≤ ampl c) (by decide : 300+1 ≤ 900)
  have v (a : ℕ) : (loss c a)^2 = loss c (a*2) := by rw [loss,loss,inv_pow,pow_mul]
  have g := pow_le_pow_left₀ (mul_nonneg (by positivity) (loss_pos c 400).le) f 2
  rw [v] at g
  change (((narrow c:ℝ)+2)*((ampl c:ℝ)^400)⁻¹)^2 ≤ loss c 798 at g
  rw [v,v]
  refine ⟨by linarith only [d,u,loss_pos c 300],?_,?_⟩
  · change _ ≤ loss c 200
    linarith only [e,d,i,j]
  change _ ≤ loss c 600
  linarith only [g,d,l,loss_anti c (by decide : 798 ≤ 900)]
end Growth.RecordScale
end
@[expose] public noncomputable section
namespace Growth.RecordScale
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
open CodingTests WordScales
open Real (log exp log_le_log log_le_log_iff exp_le_exp)
variable {e e₀ e₁ : ℝ}
def casesAt (c : Window) := (2*ampl c^400+1)^(8*narrow c^2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem budget (s : NumericalWindow.Sized c)
    (d : (finrank ℝ E:ℝ) ≤ scale c.t 3000001)
    (p : 2*scale c.t 2999999 ≤ (finrank ℝ F:ℝ)) (q : finrank ℝ P ≤ thresholdRank c) :
    Budget E F P (narrow c) (deep c) (ampl c^400)
      (loss c 100) (loss c 300) (16*err c 1) ((ampl c:ℝ)^401) := by
  have w := sum_price s
  have a := rp c 1
  have b : 0 < ampl c := WordScales.pos ..
  refine ⟨tall s p q,wide s d,(loss_pos ..).le,(loss_pos ..).le,by positivity,by positivity,w.1,
    w.2.1,one_le_pow₀ (one _),?_,savings s,?_⟩
  · rw [Nat.cast_pow,pow_succ,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]
    linarith only [(fit s).1]
  rw [Nat.cast_pow]
  exact w.2.2

theorem cases_pos (c : Window) : 0 < casesAt c := by unfold casesAt;positivity

theorem record (s : NumericalWindow.Sized c) : log (casesAt c) ≤ scale c.t 1010000 := by
  have p := pos c
  have t := one c
  have u : (3:ℝ) ≤ ampl c := by linarith only [big c]
  have z : 2*(ampl c:ℝ)^400+1 ≤ (ampl c:ℝ)^401 := by
    rw [pow_succ]
    linarith only [one_le_pow₀ t (n:=400),mul_le_mul_of_nonneg_left u (pow_pos p 400).le]
  have j := log_le_log (by positivity) z
  rw [Real.log_pow,Nat.cast_ofNat] at j
  have a : log (ampl c) ≤ 2*scale c.t 999500 :=
    (Real.log_le_iff_le_exp p).mpr (hi c.time (by norm_num))
  have y := NumericalWindow.more s.high (by norm_num : (25664:ℝ) ≤ 10^90)
    (by norm_num : (15:ℝ)+15+999500+1 ≤ 1010000)
  rw [scale_add,scale_add] at y
  unfold casesAt
  push_cast
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 8*(2*scale c.t 15)^2*(802*scale c.t 999500) := by
      have b := (n_spec c).2
      have g := scale_pos c.t 999500
      have l : log (2*(ampl c:ℝ)^400+1) ≤ 802*scale c.t 999500 := by linarith only [a,j]
      exact (mul_le_mul_of_nonneg_left l (by positivity)).trans (by gcongr)
    _ ≤ _ := by linarith only [y]
end Growth.RecordScale
end
@[expose] public noncomputable section
namespace Growth.RecordScale
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits
open scoped RealInnerProductSpace
variable {m t : ℕ} {Y₃ : F →L[ℝ] F} {χ : Fin n → F}
open FieldFrames
variable {x₀ x₁ : I} {α β : ℝ}
open FewTests
variable {Y : I → F → E} {p q : F → E} {u : Fin n → F → E}
  {b₀ b₁ : ℝ} {I₀ : Finset I}
open TestingProfiles
variable {q₀ : ℕ}
open CodingTests WordScales
open Real (log exp log_le_log log_le_log_iff exp_le_exp)
variable {e e₀ e₁ : ℝ}
theorem records (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h) (jk : ScalarList J K)
    (sc : IsScalar c R U ξ i r f J K h)
    (t : Correspond U f (orbitAt c R ξ (start r h+1)) B J K (tolAt c i (level h)))
    (g : Caught c i (level h+30) B J K P)
    (price : ∀ x y, (ρ₀ x)⁻¹*ρ₀ y ∈ R^(c.z^40)) (X : Finset I) :
    ∃ Y ⊆ X, X.card ≤ Y.card*casesAt c ∧
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ z l, CloseAt (fun u => shiftSpace (U (ρ₀ u)) f)
        J K P x y z l (loss c 100) :=
  match_all (family s a b jk sc t g price) jk
    (budget s a.input.dim (dims s a b).2 g.rank) X
end Growth.RecordScale
end

/- Growth project. Difference letters, transport and products on the common complement.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MatchedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
def pairs (ρ : I → Γ) (D : Finset I) : Finset Γ :=
  (D ×ˢ D).image (fun j => (ρ j.1)⁻¹*ρ j.2)

theorem pair_mem : s₀ ∈ pairs ρ₀ D₀ ↔ ∃ x ∈ D₀, ∃ y ∈ D₀, (ρ₀ x)⁻¹*ρ₀ y = s₀ := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,d,rfl⟩ := mem_image.mp h
    exact ⟨x,(mem_product.mp d).1,y,(mem_product.mp d).2,rfl⟩
  rintro ⟨x,a,y,b,rfl⟩
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨a,b⟩,rfl⟩

theorem letters (d : D₀.Nonempty) (ρ : I → Γ) :
    Alphabet (pairs ρ D₀) := by
  obtain ⟨x,h⟩ := d
  refine ⟨pair_mem.mpr ⟨x,h,x,h,inv_mul_cancel _⟩,?_⟩
  intro g e
  obtain ⟨y,a,z,b,rfl⟩ := pair_mem.mp e
  exact pair_mem.mpr ⟨z,b,y,a,by rw [mul_inv_rev,inv_inv]⟩

def bracket (N : E →L[ℝ] E) (O : Rot E) := N*op O-op O*N

def Letters (U : Γ →* Rot E) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F)
    (P : Submodule ℝ F) (D : Finset Γ) (δ : ℝ) :=
  ∀ g ∈ D, ∀ l v, v ∈ Pᗮ → ‖bracket (member f J K l) (U g) (f v)‖ ≤ δ*‖v‖

theorem read (e : ∀ x ∈ D₀, ∀ y ∈ D₀, ∀ z l,
    CloseAt (fun u => shiftSpace (U (ρ₀ u)) f) J K P x y z l ε) :
    Letters U f J K P (pairs ρ₀ D₀) ε := by
  intro g h q x u
  obtain ⟨a,p,b,r,rfl⟩ := pair_mem.mp h
  have z := FieldFrames.small (e a p b r b q) u
  rw [diff,sub_apply,member,member,shift_eq,shift_eq] at z
  rw [map_mul,map_inv]
  change ‖liftOp f (units4 J K q) ((U (ρ₀ a)).symm (U (ρ₀ b) (f x))) -
    (U (ρ₀ a)).symm (U (ρ₀ b) (liftOp f (units4 J K q) (f x)))‖ ≤ _
  rw [←(U (ρ₀ a)).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply]
  change ‖U (ρ₀ a) (liftOp f (units4 J K q) ((U (ρ₀ a)).symm (U (ρ₀ b) (f x)))) -
    U (ρ₀ b) (liftOp f (units4 J K q) ((U (ρ₀ b)).symm (U (ρ₀ b) (f x))))‖ ≤ _ at z
  rw [LinearIsometryEquiv.symm_apply_apply] at z
  exact z
end Growth.MatchedUnits
end
@[expose] public noncomputable section
namespace Growth.MatchedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
def leak (f : F →ₗᵢ[ℝ] E) := (1:E →L[ℝ] E)-liftOp f 1

theorem leak_le (f : F →ₗᵢ[ℝ] E) (x : E) : ‖leak f x‖ ≤ ‖x‖ := by
  have e : (⊤ : Submodule ℝ F).starProjection = 1 := by
    ext w
    exact Submodule.starProjection_eq_self_iff.mpr (by simp)
  rw [leak,←e,lift_projection,sub_apply,one_apply_eq_self]
  let Q := Submodule.map f.toLinearMap ⊤
  have g : x-Q.starProjection x = Qᗮ.starProjection x :=
    sub_eq_iff_eq_add'.mpr (Q.starProjection_add_starProjection_orthogonal x).symm
  rw [g]
  exact Qᗮ.norm_starProjection_apply_le x

theorem leak_on (f : F →ₗᵢ[ℝ] E) (v : F) : leak f (f v) = 0 := by
  rw [leak,sub_apply,one_apply_eq_self,lift_on,one_apply_eq_self,sub_self]

omit [FiniteDimensional ℝ E] in
theorem bracket_le (p : ‖N₀‖ ≤ 1) (O : Rot E) (x : E) :
    ‖bracket N₀ O x‖ ≤ 2*‖x‖ := by
  change ‖N₀ (O x)-O (N₀ x)‖ ≤ _
  have g (v : E) := (N₀.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) p)
  refine (norm_sub_le _ _).trans ?_
  rw [O.norm_map,two_mul]
  exact add_le_add ((g _).trans_eq (O.norm_map _)) (g _)

theorem subadd (T : E →L[ℝ] E)
    (b : ∀ x, ‖T x‖ ≤ δ*‖x‖) (p : 0 ≤ ε)
    (h : ∀ v ∈ Pᗮ, ‖T (f v)‖ ≤ ε*‖v‖) (x : E) :
    ‖T x‖ ≤ δ*‖leak f x‖ + δ*‖P.starProjection (Rotations.down f x)‖ + ε*‖x‖ := by
  let v := Rotations.down f x
  have e : x = (leak f x + f (P.starProjection v)) + f (Pᗮ.starProjection v) := by
    rw [add_assoc,←map_add,starProjection_add_starProjection_orthogonal,leak,sub_apply,
      one_apply_eq_self,lift_apply,one_apply_eq_self]
    exact (sub_add_cancel _ _).symm
  have y := h _ (Pᗮ.starProjection_apply_mem v)
  have t := (Pᗮ.norm_starProjection_apply_le v).trans (Rotations.down_le _ _)
  have d := b (f (P.starProjection v))
  rw [f.norm_map] at d
  calc
    _ = ‖T ((leak f x+f (P.starProjection v))+f (Pᗮ.starProjection v))‖ := congrArg (fun x => ‖T x‖) e
    _ ≤ _ := by
      rw [map_add,map_add]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (b _) d)) (y.trans (mul_le_mul_of_nonneg_left t p)))
end Growth.MatchedUnits
end
@[expose] public noncomputable section
namespace Growth.MatchedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
theorem Letters.outside (h : Letters U f J K P D₃ δ)
    (p : 0 ≤ δ) (b : g₀ ∈ D₃) (x : E) :
    ‖leak f (U g₀ x)‖ ≤ ‖leak f x‖+‖P.starProjection (Rotations.down f x)‖+δ*‖x‖ := by
  have y (v) (e : v ∈ Pᗮ) : ‖leak f (U g₀ (f v))‖ ≤ δ*‖v‖ := by
    have z : ‖liftOp f 1 (U g₀ (f v))-U g₀ (liftOp f 1 (f v))‖ ≤ δ*‖v‖ := h _ b 0 _ e
    rw [lift_on,one_apply_eq_self,norm_sub_rev] at z
    exact z
  have q := subadd ((leak f).comp (op (U g₀))) (δ:=1)
      (fun x => (leak_le f (U g₀ x)).trans_eq (by rw [(U g₀).norm_map,one_mul])) p y x
  rw [one_mul,one_mul] at q
  exact q

theorem Letters.mixed (h : Letters U f J K P D₃ δ)
    (p : 0 ≤ δ) (b : g₀ ∈ D₃) (s : ScalarList J K) (l : Fin 4) (x : E) :
    ‖bracket (member f J K l) (U g₀) x‖ ≤
      2*‖leak f x‖+2*‖P.starProjection (Rotations.down f x)‖+δ*‖x‖ :=
  subadd _ (bracket_le (member_norm s _ _) _) p (h g₀ b l) x

omit [FiniteDimensional ℝ E] in
theorem next (U : Γ →* Rot E) (N : E →L[ℝ] E) (a b : Γ) (x : E) :
    ‖bracket N (U (a*b)) x‖ ≤ ‖bracket N (U a) (U b x)‖ + ‖bracket N (U b) x‖ := by
  rw [map_mul]
  change ‖N (U a (U b x))-U a (U b (N x))‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U a (N (U b x))) _).trans_eq ?_
  rw [←map_sub,(U a).norm_map]
  rfl
end Growth.MatchedUnits
end
@[expose] public noncomputable section
namespace Growth.MatchedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
variable {C : Submodule ℝ F}

def Avoids (U : Γ →* Rot E) (f : F →ₗᵢ[ℝ] E)
    (P C : Submodule ℝ F) (D : Finset Γ) (n : ℕ) (δ : ℝ) :=
  ∀ g ∈ D^n, ∀ v ∈ Cᗮ, ‖P.starProjection (Rotations.down f (U g (f v)))‖ ≤ δ*‖v‖

theorem product (d : Alphabet D₃) (s : ScalarList J K)
    (l : Letters U f J K P D₃ δ) (p : 0 ≤ δ)
    (a : Avoids U f P C D₃ n δ) (b : k ≤ n)
    (u : g₀ ∈ D₃^k) (e : v ∈ Cᗮ) :
    ‖leak f (U g₀ (f v))‖ ≤ 2*k*δ*‖v‖ ∧
    ∀ i, ‖bracket (member f J K i) (U g₀) (f v)‖ ≤ 3*(k:ℝ)^2*δ*‖v‖ := by
  induction k generalizing g₀ with
  | zero =>
    rw [pow_zero,Finset.mem_one] at u
    rw [u,map_one]
    refine ⟨by change ‖leak f (f v)‖ ≤ _;rw [leak_on];simp,?_⟩
    intro i
    rw [bracket,map_one,mul_one,one_mul,sub_self]
    simp
  | succ k ih =>
    rw [pow_succ'] at u
    obtain ⟨g,w,x,q,rfl⟩ := mem_mul.mp u
    obtain ⟨m,h⟩ := ih (by omega) q
    have r := a x (d.pad q (by omega)) v e
    rw [Nat.cast_add,Nat.cast_one]
    constructor
    · have t := l.outside p w (U x (f v))
      rw [(U x).norm_map,f.norm_map] at t
      rw [map_mul]
      change ‖leak f (U g (U x (f v)))‖ ≤ _
      linarith only [t,r,m]
    intro i
    have t := l.mixed p w s i (U x (f v))
    rw [(U x).norm_map,f.norm_map] at t
    refine (next U _ _ _ _).trans ?_
    linarith only [h i,t,r,m,show 0 ≤ (k:ℝ)*δ*‖v‖ by positivity]

theorem small_err (s : NumericalWindow.Sized c) :
    16*err c 1 ≤ (loss c 100)^2 := by
  rw [loss,inv_pow,←pow_mul]
  exact (negligible s).trans (loss_anti c (by decide : 100*2 ≤ 900))
end Growth.MatchedUnits
end
@[expose] public noncomputable section
namespace Growth.MatchedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
variable {C : Submodule ℝ F}

def Aligned (U : Γ →* Rot E) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (C : Submodule ℝ F)
    (D : Finset Γ) (n : ℕ) (ε : ℝ) :=
  ∀ g ∈ D^n, ∀ v ∈ Cᗮ, ‖leak f (U g (f v))‖ ≤ ε*‖v‖ ∧
    ∀ l, ‖bracket (member f J K l) (U g) (f v)‖ ≤ ε*‖v‖

theorem align (d : Alphabet D₃) (s : ScalarList J K)
    (l : Letters U f J K P D₃ (loss c 100))
    (a : Avoids U f P C D₃ (ampl c^20) (loss c 100)) :
    Aligned U f J K C D₃ (ampl c^20) (loss c 59) := by
  intro g h v e
  have p := (loss_pos c 100).le
  obtain ⟨u,w⟩ := product d s l p a le_rfl h e
  have m : 3*(((ampl c^20:ℕ):ℝ))^2*loss c 100 ≤ loss c 59 := by
    rw [Nat.cast_pow,←pow_mul,mul_assoc,show 20*2=40 by decide]
    rw [show (ampl c:ℝ)^40*loss c 100 = loss c 60 from RecordScale.shift c 60 40]
    exact cost c (by linarith only [RecordScale.big c]) (by decide)
  have k : 1 ≤ (((ampl c^20:ℕ):ℝ)) := by rw [Nat.cast_pow];exact one_le_pow₀ (RecordScale.one _)
  refine ⟨u.trans (mul_le_mul_of_nonneg_right (le_trans ?_ m) (norm_nonneg _)),
    fun i => (w i).trans (mul_le_mul_of_nonneg_right m (norm_nonneg _))⟩
  exact mul_le_mul_of_nonneg_right (by nlinarith only [k]) p

theorem length (s : NumericalWindow.Sized c) :
    c.z^20*ampl c^20 ≤ c.z^40 := by
  have p : ampl c ≤ c.z := by
    apply le_trans _ c.base
    rw [s.medium]
    exact WordScales.order c.time (by norm_num)
  rw [show 40=20+20 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _)
end Growth.MatchedUnits
end
@[expose] public noncomputable section
namespace Growth.MatchedUnits
open BGT.Gap BGT.Gap.Power.Rotations
open BGT.Gap.Power hiding level
open Module Submodule Finset
open OrbitWindow SuccessiveOrbits MarkedWindows
open CornerBounds MovingLetters MatchingAlphabet
open LabelCaps LogCosts
open scoped Classical Pointwise InnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2000000000
variable {G Γ E F Q : Type} [Group G] [Group Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  {S : Finset G} {R X Y : Finset Γ} {σ : Γ →* G} {U : Γ →* Rot E} {V : Γ →* Rot Q}
  {W : Submodule ℝ E} {H : Submodule ℝ E} {P : Submodule ℝ F}
  {f : F →ₗᵢ[ℝ] E} {D L r i j k n h : ℕ} {c : Window} {ξ : ℕ → Γ}
  {J K T M : F →L[ℝ] F} {δ ε η τ g ρ : ℝ}
  {A : Γ → Rot F} {B : Finset (Rot F)} {Z Z' : Rot F} {O : Rot E}
open TrackedBlocks SplittingTimes
variable {a b d l : ℕ} {x y : ℝ}
open ScalarPrices
open FieldWindow
open Rotations.Sketch hiding turn
open FieldCapture
open ContinuousLinearMap
open CommonRemainder
variable {Y₀ Y₁ : F →L[ℝ] F} {C : Submodule ℝ F} {v w : F}
variable {N₀ N₁ N₂ : E →L[ℝ] E} {g₀ g₁ g₂ : Γ} {O₁ O₂ : Rot E}
open TransportCuts
variable {I : Type} {D₀ D₁ : Finset I} {φ : I → F →ₗᵢ[ℝ] E} {ρ₀ : I → Γ}
  {u₀ u₁ u₂ : I} {ι₀ ι₁ ι₂ : Fin 4} {f₁ f₂ : F →ₗᵢ[ℝ] E}
open ShiftedUnits FieldFrames RecordScale
open scoped RealInnerProductSpace
variable {s₀ s₁ : Γ} {D₃ : Finset Γ} {n₀ : ℕ} {x₃ : E}
variable {C : Submodule ℝ F}

structure Matched (c : Window) (R : Finset Γ) (U : Γ →* Rot E) (ξ : ℕ → Γ)
    (i r : ℕ) (f : F →ₗᵢ[ℝ] E) (J K : F →L[ℝ] F) (h : ℕ)
    (C : Submodule ℝ F) (D : Finset Γ) : Prop where
  words : Alphabet D
  size : D^(ampl c^20) ⊆ R^(c.z^40)
  rank : finrank ℝ C ≤ thresholdRank c
  field : forbidden J K C = C
  fixed : Stays U (liftOp f C.starProjection) (orbitAt c R ξ (start r h+2))
     (tolAt c i (level h+93))
  product : Aligned U f J K C D (ampl c^20) (loss c 59)

theorem select (s : NumericalWindow.Sized c) (a : Common c S D L R σ U V H ξ i r)
    (b : Block c R U H ξ i r f J K h) (jk : ScalarList J K)
    (sc : IsScalar c R U ξ i r f J K h)
    (price : ∀ x y, (ρ₀ x)⁻¹*ρ₀ y ∈ R^(c.z^20)) (d : D₀.Nonempty) :
    ∃ D₁ ⊆ D₀, D₁.Nonempty ∧ D₀.card ≤ D₁.card*casesAt c ∧
      ∃ C, Matched c R U ξ i r f J K h C (pairs ρ₀ D₁) := by
  obtain ⟨B,P,t,g,u⟩ := catch_at s a b jk (j:=start r h+1) (by omega)
    (by omega) (by decide : 30 ≤ 100)
  obtain ⟨B',C,t',g',u'⟩ := catch_at s a b jk (j:=start r h+2) (by omega)
    (by omega) (by decide : 70 ≤ 100)
  obtain ⟨Y,v,w,e⟩ := records s a b jk sc t g
    (fun x y => a.input.first.pad (price x y) (c.up (by decide : 20 ≤ 40))) D₀
  have ne : Y.Nonempty := by
    apply card_pos.mp
    exact Nat.pos_of_mul_pos_right ((card_pos.mpr d).trans_le w)
  have short : pairs ρ₀ Y ⊆ R^(c.z^20) := by
    intro z hz
    obtain ⟨x,_,y,_,rfl⟩ := pair_mem.mp hz
    exact price _ _
  have m := (MovingLetters.compress (j:=ampl c^20) short).trans
    (pow_subset_pow_right a.input.first.unit (length s))
  refine ⟨Y,v,ne,w,C,letters ne _,m,g'.rank,g'.field,u',align (letters ne _) jk (read e) ?_⟩
  intro z hz x hx
  have q := transfer s a b (j:=start r h+1) (by omega) (by omega) g.rank u t' g' (m hz) hx
  exact le_of_sq_le_sq (q.trans ((mul_le_mul_of_nonneg_right (small_err s)
    (sq_nonneg _)).trans_eq (mul_pow ..).symm)) (mul_nonneg (loss_pos ..).le (norm_nonneg _))
end Growth.MatchedUnits
end
