/- Growth project. Commutator estimates on a subspace with leakage.
   Apache-2.0. -/
module
public import PowerGap.BeyondObstruction
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace Growth.CornerBounds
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
open MatrixDetection MovingLetters
variable {R₀ W₀ : Finset Γ} {e p q h j₀ : ℕ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
structure Screen (P : E →L[ℝ] E) : Prop where
  idem : P*P = P
  norm : ‖P‖ ≤ 1

theorem crude (Y : Rot E) : ‖op Y-1‖ ≤ 2 := by
  have s := norm_op (1 : Rot E)
  rw [map_one] at s
  linarith only [norm_sub_le (op Y) 1,norm_op Y,s]

theorem bridge (p : Screen P) (a : ‖(op Y-1)*P‖ ≤ ε₁)
    (b : ‖(op Z-1)*P‖ ≤ ε₂) (c : commError P Z ≤ δ) :
    ‖(op Y-1)*(op Z-1)*P‖ ≤ ε₁*ε₂+2*δ := by
  have e : (op Y-1)*(op Z-1)*P =
      (op Y-1)*P*((op Z-1)*P) - (op Y-1)*(P*op Z-op Z*P)*P := by
    calc
      _ = (op Y-1)*(op Z-1)*(P*P) := by rw [p.idem]
      _ = (op Y-1)*P*((op Z-1)*P) - (op Y-1)*(P*op Z-op Z*P)*P := by noncomm_ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a))
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p.norm).trans
    ((norm_mul_le _ _).trans (mul_le_mul (crude _) c (norm_nonneg _) (by norm_num))))

theorem square (p : Screen P) (a : ‖(op (U g)-1)*P‖ ≤ ε₁)
    (b₀ : ‖(op (U b)-1)*P‖ ≤ ε₂)
    (c : commError P (U g) ≤ δ₁) (d : commError P (U b) ≤ δ₂) :
    ‖(op (U (twist g b))-1)*P‖ ≤ 2*ε₁*ε₂+2*(δ₁+δ₂) := by
  rw [twist_small,show (op (U g)*op (U b)-op (U b)*op (U g))*P =
    (op (U g)-1)*(op (U b)-1)*P-(op (U b)-1)*(op (U g)-1)*P by noncomm_ring]
  exact (norm_sub_le _ _).trans ((add_le_add (bridge p a b₀ d) (bridge p b₀ a c)).trans
    (le_of_eq (by ring)))
end Growth.CornerBounds
end
@[expose] public noncomputable section
namespace Growth.CornerBounds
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
open MatrixDetection MovingLetters
variable {R₀ W₀ : Finset Γ} {e p q h j₀ : ℕ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
theorem top (p : Screen P) (Y : Rot E) : ‖(op Y-1)*P‖ ≤ 2 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p.norm).trans (crude _))

theorem shift (a : ‖(op (U b)-1)*P‖ ≤ ε)
    (c : commError P (U g⁻¹) ≤ δ) :
    ‖(op (U (g*b*g⁻¹))-1)*P‖ ≤ ε+2*δ := by
  rw [map_mul,map_mul,map_mul,map_mul,show
      (op (U g)*op (U b)*op (U g⁻¹)-1)*P =
        op (U g)*((op (U b)-1)*P*op (U g⁻¹)-(op (U b)-1)*(P*op (U g⁻¹)-op (U g⁻¹)*P)) by
      have e : op (U g)*op (U g⁻¹) = 1 := by rw [←map_mul,←map_mul,mul_inv_cancel,map_one,map_one]
      calc
        _ = (op (U g)*op (U b)*op (U g⁻¹)-op (U g)*op (U g⁻¹))*P := by rw [e]
        _ = _ := by noncomm_ring,op_left]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [op_right];exact a
  exact (norm_mul_le _ _).trans (mul_le_mul (crude _) c (norm_nonneg _) (by norm_num))

theorem reverse (U : Γ →* Rot E) (P : E →L[ℝ] E) (g : Γ) :
    ‖(op (U g⁻¹)-1)*P‖ = ‖(op (U g)-1)*P‖ := by
  rw [←op_left (U g),←mul_assoc,mul_sub,mul_one,←map_mul,←map_mul,
    mul_inv_cancel,map_one,map_one,←neg_sub,neg_mul,norm_neg]

theorem accum (U : Γ →* Rot E) (P : E →L[ℝ] E)
    (h : ∀ a ∈ F, ‖(op (U a)-1)*P‖ ≤ ε) (l : g ∈ F^j) :
    ‖(op (U g)-1)*P‖ ≤ j*ε := by
  induction j generalizing g with
  | zero =>
    rw [pow_zero,mem_one] at l
    simp [l]
  | succ j ih =>
    rw [pow_succ] at l
    obtain ⟨x,u,y,v,rfl⟩ := mem_mul.mp l
    rw [map_mul,map_mul,show (op (U x)*op (U y)-1)*P =
      (op (U x)-1)*P+op (U x)*((op (U y)-1)*P) by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    rw [op_left,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih u) (h _ v)
end Growth.CornerBounds
end
@[expose] public noncomputable section
namespace Growth.CornerBounds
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
open MatrixDetection MovingLetters
variable {R₀ W₀ : Finset Γ} {e p q h j₀ : ℕ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
def Brackets (σ : Γ →* G) (F : Finset Γ) (j k : ℕ) : Prop :=
  ∀ a ∈ F^k, σ a ≠ 1 → ∀ b ∈ F^k, σ b ≠ 1 →
    ∃ g ∈ F^j, σ (twist a (g*b*g⁻¹)) ≠ 1

theorem two (m : Marking S n D t) (v : ShortNormalTests.Reserve r n t)
    (u : X ⊆ S^r) (l : Alphabet X) (d : (gen X).Normal)
    (x₀ : x ∈ gen X) (xe : x ≠ 1) (x₁ : x ∈ S^r)
    (y₀ : y ∈ gen X) (ye : y ≠ 1) (y₁ : y ∈ S^r) :
    ∃ z ∈ X^(moves t), ⁅x,z*y*z⁻¹⁆ ≠ 1 := by
  let L := OriginalAction.length m.alphabet m.full
  have h : SeriesTransfer.Short L r X := fun _ h => (OriginalAction.ball ..).mpr (u h)
  have bd : r+2*(r*moves t) ≤ 4*r+2*(r*moves t) := by omega
  obtain ⟨p,g⟩ := sized (m.room v) l h ((OriginalAction.ball ..).mpr x₁) bd
  obtain ⟨q,k⟩ := sized (m.room v) l h ((OriginalAction.ball ..).mpr y₁) bd
  have i : r+2*(r*moves t) ≤ n := by have := slack v;omega
  obtain ⟨z,hz,hne⟩ := force m.rigid (fun _ hx => m.alphabet.pad (u hx) (by omega)) d
    x₀ xe l (fun _ hy => (OriginalAction.ball ..).mp ((p _ hy).trans i)) g
    (fun _ hy => (OriginalAction.ball ..).mp ((q _ hy).trans i)) (spin_in y₀) k
    (not_trivial (spin_base l (mem_singleton_self _)) ye)
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_spin.mp hz
  rw [mem_singleton.mp hb] at hne
  exact ⟨a,ha,hne⟩

theorem brackets (m : Marking S n D t) (v : ShortNormalTests.Reserve r n t)
    (b : Alphabet F) (pk : 0 < k) (u : (F.image σ)^k ⊆ S^r)
    (d : (gen (F.image σ)).Normal) : Brackets σ F (moves t) k := by
  have l := alpha_image σ b
  intro a ha ea c hc ec
  have x : σ a ∈ (F.image σ)^k := by rw [←image_pow];exact mem_image_of_mem _ ha
  have y : σ c ∈ (F.image σ)^k := by rw [←image_pow];exact mem_image_of_mem _ hc
  have into : gen ((F.image σ)^k) ≤ gen (F.image σ) := gen_power (by exact Finset.Subset.refl _)
  obtain ⟨z,hz,e⟩ := two m v (fun _ h => u (BGT.Walks.in_power l.unit h pk)) l d
    (into (BGT.Gap.letter x)) ea (u x) (into (BGT.Gap.letter y)) ec (u y)
  rw [←image_pow] at hz
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
  refine ⟨g,hg,fun h => e ?_⟩
  simpa only [map_mul,map_inv] using MatrixDetection.commutes h

theorem spin_length (a : Alphabet F) (u : g ∈ F^j) (v : b ∈ F^i) :
    g*b*g⁻¹ ∈ F^(j+i+j) :=
  BGT.Walks.mem_power (BGT.Walks.mem_power u v) ((a.power _).inv _ u)

theorem twist_length (l : Alphabet F) (v : a ∈ F^i) (u : g ∈ F^j) (w : b ∈ F^i) :
    twist a (g*b*g⁻¹) ∈ F^(4*(i+j)) := by
  have y := spin_length l u w
  have z := BGT.Walks.mem_power ((l.power _).inv _ v) (BGT.Walks.mem_power
    (BGT.Walks.mem_power ((l.power _).inv _ y) v) y)
  unfold twist
  rw [show 4*(i+j) = i+(j+i+j+i+(j+i+j)) by omega]
  exact z
end Growth.CornerBounds
end
@[expose] public noncomputable section
namespace Growth.CornerBounds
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
open MatrixDetection MovingLetters
variable {R₀ W₀ : Finset Γ} {e p q h j₀ : ℕ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
def Stays (U : Γ →* Rot E) (P : E →L[ℝ] E) (F : Finset Γ) (δ : ℝ) :=
  ∀ s ∈ F, commError P (U s) ≤ δ

theorem Stays.letters (s : Stays U P F δ) (a : Alphabet F) (m : (k:ℝ)*δ ≤ ε)
    (l : g ∈ F^i) (h : i ≤ k) : commError P (U g) ≤ ε :=
  (advance U P F s (a.pad l h)).trans m

theorem Stays.twisted (s : Stays U P F δ) (l : Alphabet F)
    (m : (k:ℝ)*δ ≤ ε) (c : Screen P)
    (v : a ∈ F^i) (u : g ∈ F^j) (w : b ∈ F^i)
    (d : 4*(i+j) ≤ k)
    (x : ‖(op (U a)-1)*P‖ ≤ ε₁)
    (y : ‖(op (U b)-1)*P‖ ≤ ε₂) :
    ‖(op (U (twist a (g*b*g⁻¹)))-1)*P‖ ≤ 2*ε₁*(ε₂+2*ε)+4*ε := by
  have z := shift y (s.letters l m ((l.power _).inv _ u) (by omega))
  refine (square c x z (s.letters l m v (by omega))
    (s.letters l m (spin_length l u w) (by omega))).trans (le_of_eq ?_)
  ring

theorem Stays.halve (s : Stays U P F δ) (l : Alphabet F)
    (m : (k:ℝ)*δ ≤ 1/10^5) (c : Screen P)
    (v : a ∈ F^i) (u : g ∈ F^j) (w : b ∈ F^i)
    (d : 4*(i+j) ≤ k)
    (near : ‖(op (U a)-1)*P‖ ≤ 1/1000 ∨ ‖(op (U b)-1)*P‖ ≤ 1/1000) :
    ‖(op (U (twist a (g*b*g⁻¹)))-1)*P‖ ≤ 1/200 := by
  cases near with
  | inl x => exact (s.twisted l m c v u w d x (top c _)).trans (by norm_num)
  | inr y => exact (s.twisted l m c v u w d (top c _) y).trans (by norm_num)

theorem Stays.again (s : Stays U P F δ) (l : Alphabet F)
    (m : (k:ℝ)*δ ≤ 1/10^5) (c : Screen P)
    (v : a ∈ F^i) (u : g ∈ F^j)
    (d : 4*(i+j) ≤ k)
    (near : ‖(op (U a)-1)*P‖ ≤ 1/200) :
    ‖(op (U (twist a (g*a*g⁻¹)))-1)*P‖ ≤ 1/2000 :=
  (s.twisted l m c v u v d near near).trans (by norm_num)

theorem divide (s : Stays U P F δ) (s' : Stays U T F δ)
    (l : Alphabet F) (m : (k:ℝ)*δ ≤ 1/10^5)
    (p : Screen P) (q : Screen T) (b : Brackets σ F j k)
    (v : Sees U σ (P+T) F k) (w : j ≤ i) (h : 64*i ≤ k) :
    Sees U σ P F i ∨ Sees U σ T F i := by
  by_contra! bad
  unfold Sees at bad
  push Not at bad
  obtain ⟨⟨x,u,hx,nx⟩,y,r,hy,ny⟩ := bad
  obtain ⟨z,e,hz⟩ := b x (l.pad u (by omega)) nx y (l.pad r (by omega)) ny
  have o := twist_length l u e r
  have a₁ := s.halve l m p u e r (by omega) (.inl hx)
  have a₂ := s'.halve l m q u e r (by omega) (.inr hy)
  obtain ⟨z',e',k'⟩ := b _ (l.pad o (by omega)) hz _ (l.pad o (by omega)) hz
  refine k' (v _ (l.pad (twist_length l o e' o) (by omega)) ?_)
  rw [mul_add]
  refine (norm_add_le _ _).trans ((add_le_add
    (s.again l m p o e' (by omega) a₁)
    (s'.again l m q o e' (by omega) a₂)).trans ?_)
  norm_num
end Growth.CornerBounds
end


/- Growth project. Simultaneous estimates from short commutators with leakage.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.QuietBrackets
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

open MatrixDetection MovingLetters
variable {R₀ W₀ : Finset Γ} {e p q h j₀ : ℕ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
open CornerBounds Module
variable {d η τ : ℝ} {m : ℕ}
def rate (q : ℕ) := ((2:ℝ)^(2^q))⁻¹/8

theorem shrinks (q : ℕ) (h : 0 ≤ δ) (u : δ ≤ 1/1000) :
    2*(rate q+12*δ)*(rate q+12*δ+2*δ)+4*δ ≤ rate (q+1)+12*δ := by
  have e : rate (q+1) = 8*rate q^2 := by
    unfold rate
    rw [pow_succ,pow_mul,←inv_pow]
    ring
  rw [e]
  nlinarith only [sq_nonneg (rate q-7*δ),sq_nonneg (rate q),h,
    mul_le_mul_of_nonneg_left u h]

def Handles (U : Γ →* Rot E) (F : Finset Γ) (g : Γ) (d τ ε : ℝ) (k : ℕ) :=
  ∀ (W : Submodule ℝ E) (δ : ℝ), (finrank ℝ W:ℝ) ≤ d → 0 ≤ δ → δ ≤ τ →
    Stays U W.starProjection F δ → ‖(op (U g)-1)*W.starProjection‖ ≤ ε+12*(k*δ)


theorem screen (W : Submodule ℝ E) : Screen W.starProjection := by
  refine ⟨?_,W.starProjection_norm_le⟩
  ext x
  exact W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)

theorem burn (l : Alphabet F) (b : Brackets σ F j k) (u : j ≤ i) (h : 8^q*i ≤ k)
    (price : (k:ℝ)*τ ≤ 1/1000)
    (y : ∃ g ∈ F^i, σ g ≠ 1 ∧ Handles U F g d τ (rate 0) k) :
    ∃ g ∈ F^(8^q*i), σ g ≠ 1 ∧ Handles U F g d τ (rate q) k := by
  induction q with
  | zero => simpa only [pow_zero,one_mul]
  | succ q ih =>
    rw [pow_succ',mul_assoc] at h ⊢
    obtain ⟨x,hx,nx,z⟩ := ih (by omega)
    have le : j ≤ 8^q*i := u.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have m := l.pad hx (show 8^q*i ≤ k by omega)
    obtain ⟨g,hg,ne⟩ := b x m nx x m nx
    refine ⟨_,l.pad (twist_length l hx hg hx) (by omega),ne,?_⟩
    intro W δ hd a e s
    have f := z W δ hd a e s
    have v := (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k)).trans price
    exact (s.twisted l le_rfl (screen W) hx hg hx (by omega) f f).trans
      (shrinks _ (by positivity) v)
end Growth.QuietBrackets
end
@[expose] public noncomputable section
namespace Growth.QuietBrackets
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

open MatrixDetection MovingLetters
variable {R₀ W₀ : Finset Γ} {e p q h j₀ : ℕ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
open CornerBounds Module
variable {d η τ : ℝ} {m : ℕ}
def Initial (U : Γ →* Rot E) (σ : Γ →* G) (F : Finset Γ) (m : ℕ) (d : ℝ) :=
  ∃ g ∈ F^(m^2), σ g ≠ 1 ∧ ∀ W : Submodule ℝ E,
    (finrank ℝ W:ℝ) ≤ d → Stays U W.starProjection F ((m:ℝ)^8)⁻¹ →
    ‖(op (U g)-1)*W.starProjection‖ ≤ (m:ℝ)⁻¹

omit [FiniteDimensional ℝ E] in
theorem Stays.up (s : Stays U P F ε) (g : ε ≤ δ) : Stays U P F δ := fun _ a => (s _ a).trans g

theorem small (l : Alphabet F) (b : Brackets σ F j (m^3)) (u : j ≤ m^2)
    (h : 8^q ≤ m) (mp : 16 ≤ m)
    (hi : τ ≤ ((m:ℝ)^8)⁻¹) (price : ((m^3:ℕ):ℝ)*τ ≤ 1/1000)
    (y : Initial U σ F m d) :
    ∃ g ∈ F^(m^3), σ g ≠ 1 ∧ Handles U F g d τ (rate q) (m^3) := by
  have r : 8^q*m^2 ≤ m^3 := by
    rw [show m^3=m*m^2 by ring];exact Nat.mul_le_mul_right _ h
  obtain ⟨x,hx,nx,all⟩ := y
  have p : (m:ℝ)⁻¹ ≤ rate 0 := by
    have i : (16:ℝ) ≤ m := by exact_mod_cast mp
    exact ((inv_le_inv₀ (by positivity) (by norm_num)).mpr i).trans (by norm_num [rate])
  obtain ⟨z,f,n,w⟩ := burn (U:=U) (d:=d) l b u r price
    ⟨x,hx,nx,fun W δ a g e s => (all W a (Stays.up s (e.trans hi))).trans
      (p.trans (le_add_of_nonneg_right (by positivity)))⟩
  exact ⟨z,l.pad f r,n,w⟩
end Growth.QuietBrackets
end
@[expose] public noncomputable section
namespace Growth.QuietBrackets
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

open MatrixDetection MovingLetters
variable {R₀ W₀ : Finset Γ} {e p q h j₀ : ℕ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
open CornerBounds Module
variable {d η τ : ℝ} {m : ℕ}
def frame (U : Γ →* Rot E) (g : Γ) (W : Submodule ℝ E) :=
  W.map ((U g).symm.toLinearEquiv : E →ₗ[ℝ] E)

omit [FiniteDimensional ℝ E] in
theorem rank (U : Γ →* Rot E) (g : Γ) (W : Submodule ℝ E) :
    finrank ℝ (frame U g W) = finrank ℝ W :=
  LinearEquiv.finrank_map_eq ..

theorem pull (U : Γ →* Rot E) (g : Γ) (W : Submodule ℝ E) :
    (frame U g W).starProjection = op (U g⁻¹)*W.starProjection*op (U g) := by
  rw [map_inv]
  ext x
  exact Submodule.starProjection_map_apply (U g).symm W x

omit [FiniteDimensional ℝ E] in
theorem move (U : Γ →* Rot E) (g a : Γ) (P : E →L[ℝ] E) :
    commError (op (U g⁻¹)*P*op (U g)) (U a) = commError P (U (g*a*g⁻¹)) := by
  rw [commError,commError,←op_left (U g),←op_right (U g⁻¹),mul_sub,sub_mul]
  simp only [map_mul,map_inv,←mul_assoc]
  have h : op (U g)*op (U g)⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel,map_one]
  rw [h,one_mul]
  simp only [mul_assoc, h, mul_one]

omit [FiniteDimensional ℝ E] in
theorem action (U : Γ →* Rot E) (g a : Γ) (P : E →L[ℝ] E) :
    ‖(op (U a)-1)*(op (U g⁻¹)*P*op (U g))‖ = ‖(op (U (g*a*g⁻¹))-1)*P‖ := by
  rw [←op_left (U g),←mul_assoc (op (U a)-1),←mul_assoc (op (U g)),op_right]
  rw [←mul_assoc,←mul_assoc,mul_sub,mul_one,sub_mul,
    ←map_mul,←map_mul,←map_mul,←map_mul,←map_mul,←map_mul,mul_inv_cancel,map_one,map_one]

theorem Handles.change (h : Handles U F a d τ ε k)
    (p : (finrank ℝ W:ℝ) ≤ d) (u : 0 ≤ δ) (v : δ ≤ τ)
    (f : ∀ y ∈ F, commError W.starProjection (U (g*y*g⁻¹)) ≤ δ) :
    ‖(op (U (g*a*g⁻¹))-1)*W.starProjection‖ ≤ ε+12*(k*δ) := by
  rw [←action,←pull]
  refine h _ δ (by rw [rank];exact p) u v ?_
  intro y hy
  rw [pull,move]
  exact f y hy
end Growth.QuietBrackets
end
@[expose] public noncomputable section
namespace Growth.QuietBrackets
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

open MatrixDetection MovingLetters
variable {R₀ W₀ : Finset Γ} {e p q h j₀ : ℕ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
open CornerBounds Module
variable {d η τ : ℝ} {m : ℕ}
def ball (R₀ : Finset Γ) (a : Γ) (i : ℕ) := spin R₀ {1,a,a⁻¹} i

theorem member : b ∈ ball R₀ a i ↔
    ∃ g ∈ R₀^i, b = 1 ∨ b = g*a*g⁻¹ ∨ b = (g*a*g⁻¹)⁻¹ := by
  constructor
  · intro h
    obtain ⟨g,hg,y,hy,rfl⟩ := mem_spin.mp h
    refine ⟨g,hg,?_⟩
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> simp [mul_inv_rev,mul_assoc]
  rintro ⟨g,hg,rfl|rfl|rfl⟩
  · exact mem_spin.mpr ⟨_,hg,1,by simp,by simp⟩
  · exact mem_spin.mpr ⟨_,hg,a,by simp,rfl⟩
  exact mem_spin.mpr ⟨_,hg,a⁻¹,by simp,by simp [mul_inv_rev,mul_assoc]⟩

theorem base (l : Alphabet R₀) : a ∈ ball R₀ a i :=
  spin_base l (by simp)

theorem letters (l : Alphabet R₀) : Alphabet (ball R₀ a i) := by
  refine ⟨spin_base l (by simp),?_⟩
  intro y hy
  obtain ⟨g,hg,rfl|rfl|rfl⟩ := member.mp hy
  · simpa using (show 1 ∈ ball R₀ a i from spin_base l (by simp))
  · exact member.mpr ⟨g,hg,.inr (.inr rfl)⟩
  rw [inv_inv]
  exact member.mpr ⟨g,hg,.inr (.inl rfl)⟩

theorem inside (l : Alphabet R₀) (h : a ∈ R₀^i) (e : i+2*j ≤ w) :
    ball R₀ a j ⊆ R₀^w := by
  intro x hx
  obtain ⟨g,hg,u⟩ := member.mp hx
  have v := l.pad (spin_length l hg h) (show j+i+j ≤ w by omega)
  rcases u with rfl|rfl|rfl
  · exact one_mem_pow l.unit
  · exact v
  exact (l.power _).inv _ v

theorem normal (m : Marking S n D t) (v : ShortNormalTests.Reserve r n t)
    (l : Alphabet R₀) (j₀ : R₀.image σ = S) (p : 0 < r)
    (ne : σ a ≠ 1) (z : a ∈ R₀^r) (h : moves t ≤ i) :
    Family σ ((ball R₀ a i).image σ) (ball R₀ a i) := by
  have s : σ a ∈ S^r := by rw [←j₀,←image_pow];exact mem_image_of_mem _ z
  let K := gen (spin S {σ a} (moves t))
  have d : K.Normal := orbit_normal (m.room v) m.alphabet m.full
    (fun _ hx => (OriginalAction.ball ..).mpr (by simpa using hx))
    ((OriginalAction.ball ..).mpr s) (by have := Nat.le_mul_of_pos_left (moves t) p;omega)
  have act : σ a ∈ K := BGT.Gap.letter (spin_base m.alphabet (mem_singleton_self _))
  have eq : gen ((ball R₀ a i).image σ) = K := by
    refine le_antisymm (gen_le.mpr ?_) (gen_le.mpr ?_)
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨g,hg,u⟩ := member.mp hx
      have j := d.conj_mem _ act (σ g)
      rcases u with rfl|rfl|rfl
      · rw [map_one];exact K.one_mem
      · rw [map_mul,map_mul,map_inv];exact j
      rw [map_inv,map_mul,map_mul,map_inv];exact K.inv_mem j
    intro y hy
    obtain ⟨g,hg,x,hx,rfl⟩ := mem_spin.mp hy
    rw [mem_singleton.mp hx]
    rw [←j₀,←image_pow] at hg
    obtain ⟨g',gmem,rfl⟩ := mem_image.mp hg
    exact BGT.Gap.letter (mem_image.mpr ⟨_,member.mpr
      ⟨g',l.pad gmem h,.inr (.inl rfl)⟩,by rw [map_mul,map_mul,map_inv]⟩)
  exact ⟨rfl,by rw [eq];exact d,not_trivial (mem_image_of_mem _ (base l)) ne⟩
end Growth.QuietBrackets
end
@[expose] public noncomputable section
namespace Growth.QuietBrackets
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

open MatrixDetection MovingLetters
variable {R₀ W₀ : Finset Γ} {e p q h j₀ : ℕ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
open CornerBounds Module
variable {d η τ : ℝ} {m : ℕ}
theorem shifted (l : Alphabet R₀) (h : g ∈ R₀^j) (e : j+i ≤ k)
    (u : b ∈ ball R₀ a i) : g*b*g⁻¹ ∈ ball R₀ a k := by
  obtain ⟨s,hs,p⟩ := member.mp u
  refine member.mpr ⟨_,l.pad (BGT.Walks.mem_power h hs) e,?_⟩
  rcases p with rfl|rfl|rfl
  · simp
  · exact .inr (.inl (by simp [mul_inv_rev,mul_assoc]))
  exact .inr (.inr (by simp [mul_inv_rev,mul_assoc]))

theorem rotate (l : Alphabet R₀) (h : g ∈ R₀^j) (e : j+i ≤ k)
    (u : b ∈ (ball R₀ a i)^w) : g*b*g⁻¹ ∈ (ball R₀ a k)^w := by
  induction w generalizing b with
  | zero =>
    rw [pow_zero,mem_one] at u
    simp [u]
  | succ w ih =>
    rw [pow_succ] at u ⊢
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp u
    exact mem_mul.mpr ⟨_,ih hx,_,shifted l h e hy,by simp [mul_assoc]⟩

theorem slide (l : Alphabet R₀) (h : b ∈ (ball R₀ a i)^w) (e : j+p+i ≤ k) :
    Slide R₀ (ball R₀ b p) (ball R₀ a k) j w := by
  intro g hg y hy
  obtain ⟨s,hs,u⟩ := member.mp hy
  have z := rotate l (BGT.Walks.mem_power ((l.power _).inv _ hg) hs) e h
  rcases u with rfl|rfl|rfl
  · simpa using (show 1 ∈ (ball R₀ a k)^w from one_mem_pow (letters l).unit)
  · simpa only [mul_inv_rev,inv_inv,mul_assoc] using z
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using ((letters l).power _).inv _ z

theorem Handles.orbit (l : Alphabet R₀) (h : Handles U (ball R₀ a i) b d τ ε k)
    (en : 0 ≤ ε) (e : j+i ≤ w) (p : (finrank ℝ W:ℝ) ≤ d) (u : 0 ≤ δ) (v : δ ≤ τ)
    (f : Stays U W.starProjection (ball R₀ a w) δ) (y : g ∈ ball R₀ b j) :
    ‖(op (U g)-1)*W.starProjection‖ ≤ ε+12*(k*δ) := by
  obtain ⟨s,hs,r⟩ := member.mp y
  have m := h.change (g:=s) p u v (fun _ hy => f _ (shifted l hs e hy))
  rcases r with rfl|rfl|rfl
  · simp only [map_one,sub_self,zero_mul,norm_zero];positivity
  · exact m
  rw [CornerBounds.reverse]
  exact m
end Growth.QuietBrackets
end

/- Growth project. The complete exclusion for a lifted alphabet and an original detector.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.JoinedAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
def cap (t : ℝ) := stepCount t 999480
def slack (t : ℝ) := error t 999490
def piece : ℝ := 1/10^12

theorem slack_pos (t : ℝ) : 0 < slack t := ep ..

theorem tiny (ht : 1000000000000 ≤ t) :
    (cap t:ℝ)*slack t+slack t ≤ OrderSearch.precision t ∧
    (cap t:ℝ)*slack t ≤ piece ∧ piece ≤ MatrixDetection.tol/2 := by
  have p : 2*error t 999480 ≤ error t 999450 :=
    fast ht (by norm_num) (by norm_num) (by norm_num)
  have q : error t 999450 ≤ OrderSearch.precision t :=
    (eu ..).trans (Real.exp_le_exp.mpr (neg_le_neg
      (scale_mono (positive ht).le (by norm_num))))
  have a : (cap t:ℝ)*slack t ≤ error t 999480 := offset ht (by norm_num) (by norm_num)
  have c : slack t ≤ error t 999480 := WordScales.antitone ht (by norm_num)
  refine ⟨by linarith only [a,c,p,q],a.trans ?_,by norm_num [piece,MatrixDetection.tol]⟩
  unfold error piece
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast huge ht (by norm_num : (2:ℝ) ≤ 999480))

theorem below_cap (ht : 1000000000000 ≤ t) (l : ε ≤ 999480) :
    stepCount t ε ≤ cap t := WordScales.order ht l

theorem close_fit (ht : 1000000000000 ≤ t) :
    stepCount t 999450*slack t+slack t ≤ OrderSearch.precision t :=
  le_trans (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (below_cap ht (by norm_num : (999450:ℝ) ≤ 999480))) (slack_pos t).le) le_rfl) (tiny ht).1

theorem slack_small (ht : 1000000000000 ≤ t) : slack t ≤ piece :=
  le_trans (le_mul_of_one_le_left (slack_pos t).le
    (show 1 ≤ (cap t:ℝ) by exact_mod_cast (pos t 999480 : 1 ≤ stepCount t 999480))) (tiny ht).2.1
end Growth.JoinedAlphabet
end
@[expose] public noncomputable section
namespace Growth.JoinedAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
structure Joined (Ω : Finset Λ) (ι : Λ →* Γ) (R₀ F : Finset Γ) (w q R : ℕ) : Prop where
  alpha : Alphabet Ω
  wide : ∀ x ∈ Ω, ι x ∈ R₀^R
  form : ∀ x ∈ Ω, ι x ∈ R₀^w ∨ ι x ∈ F^q
  reach : ∀ y ∈ F^q, ∃ x ∈ Ω, ι x = y

structure Design (Ω : Finset Λ) (V₀ : Λ →* Rot F₀) (Q₀ : Submodule ℝ F₀)
    (J K : F₀ →L[ℝ] F₀) (μ : Law F₀) (t : ℝ) : Prop where
  size : Size t (Module.finrank ℝ F₀)
  high : 10^90 ≤ t
  small : dR Q₀ ≤ scale t 2999800
  units : ScalarList J K
  central : ∀ z ∈ Ω, Commute J (op (V₀ z)) ∧ Commute K (op (V₀ z))
  support : ∀ i ∈ μ.atoms, ∃ z ∈ Ω, V₀ z = i.2
  moments : LeftMoments μ Q₀ J K (Steps t 450000) (OrderSearch.precision t)
  field : forbidden J K Q₀ = Q₀

structure Shielded (R₀ F W₀ Y₀ : Finset Γ) (U : Γ →* Rot E) (P T : E →L[ℝ] E)
    (w q k p e : ℕ) (δ t : ℝ) : Prop where
  first : Alphabet R₀
  second : Alphabet F
  third : Alphabet W₀
  slide : Slide R₀ F W₀ (w*cap t) e
  tests : Y₀ ⊆ F^p
  length : 2*(e*q*cap t)+2*(e*p) ≤ k
  bound : p ≤ q
  fixed : ∀ y ∈ W₀, commError P (U y) ≤ δ ∧ commError T (U y) ≤ δ
  after : ∀ y ∈ Y₀, ∀ a ∈ R₀^(w*cap t), ‖(op (U y)-1)*op (U a)*T‖ ≤ MatrixDetection.tol/2
  price : ((e*q*cap t:ℕ):ℝ)*δ ≤ MatrixDetection.tol/4
  cost : 0 ≤ δ

omit [FiniteDimensional ℝ F₀] in
theorem Joined.labels (d : Joined Ω ι R₀ F w q R) (a : Alphabet R₀) (b : R₀.image σ = S)
    (le : R*cap t ≤ r) (c : i ≤ cap t) (u : z ∈ Ω^i) :
    σ (ι z) ∈ S^r := by
  rw [←b,←image_pow]
  exact mem_image_of_mem _ (a.pad (lift_length d.wide u)
    ((Nat.mul_le_mul_left _ c).trans le))
end Growth.JoinedAlphabet
end
@[expose] public noncomputable section
namespace Growth.JoinedAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
omit [FiniteDimensional ℝ F₀] in
theorem Joined.anchors (d : Joined Ω ι R₀ F w q R) (a : Alphabet F)
    (b : Family σ C Y₀)
    (n : (gen (F.image σ)).Normal)
    (p : 0 < q) (s : Y₀ ⊆ F^q)
    (h : ∀ y ∈ Ω, Track f (U (ι y)) (V₀ y) (slack t))
    (ht : 1000000000000 ≤ t)
    (g : ∀ y ∈ Y₀, ‖(op (U y)-1)*N‖ ≤ piece)
    (c : ∀ x ∈ Q₀, N (f x) = f x) :
    Anchors Ω (σ.comp ι) V₀ Q₀ (F.image σ) C := by
  refine ⟨alpha_image σ a,?_,n,?_,?_,b.normal,b.active⟩
  · intro x hx
    obtain ⟨u,l,rfl⟩ := mem_image.mp hx
    obtain ⟨y,w,e⟩ := d.reach u (BGT.Walks.in_power a.unit l p)
    exact ⟨y,w,congrArg σ e⟩
  · apply gen_power (n:=q)
    rw [←image_pow,←b.image]
    exact image_subset_image s
  intro x hx
  rw [←b.image] at hx
  obtain ⟨u,l,rfl⟩ := mem_image.mp hx
  obtain ⟨y,w,z⟩ := d.reach u (s l)
  refine ⟨y,w,congrArg σ z,?_⟩
  intro x hx
  have r := g _ l
  rw [←z] at r
  refine ((h y w).on_part r (c _ hx)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have e := slack_small ht
  unfold piece at *
  linarith only [e]

omit [FiniteDimensional ℝ F₀] in
theorem Shielded.enough (b : Shielded R₀ F W₀ Y₀ U P T w q k p e δ t) :
    ((e*p:ℕ):ℝ)*δ ≤ MatrixDetection.tol := by
  refine (mul_le_mul_of_nonneg_right (show ((e*p:ℕ):ℝ) ≤ ((e*q*cap t:ℕ):ℝ) by
    exact_mod_cast (Nat.mul_le_mul_left e b.bound).trans (Nat.le_mul_of_pos_right _ (pos ..)))
      b.cost).trans (b.price.trans ?_)
  linarith only [MatrixDetection.budget]
end Growth.JoinedAlphabet
end
@[expose] public noncomputable section
namespace Growth.JoinedAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
omit [FiniteDimensional ℝ F₀] in
theorem Shielded.detected (d : Joined Ω ι R₀ F w q R)
    (m : Marking S n D t) (b : ShortNormalTests.Reserve r n t) (u : 0 < r)
    (image : R₀.image σ = S) (le : R*cap t ≤ r)
    (j : Family σ C Y₀)
    (s : Shielded R₀ F W₀ Y₀ U P T w q k p e δ t)
    (see : Sees U σ (P+T) W₀ k) (pr : Projects f P)
    (tr : ∀ y ∈ Ω, Track f (U (ι y)) (V₀ y) (slack t))
    (mem : z ∈ Ω^cap t)
    (near : ‖op (V₀ z)-1‖ ≤ 1/100000) :
    σ (ι z) = 1 := by
  have c := tiny m.time
  have a : C ⊆ S^r := by
    intro y hy
    rw [←j.image] at hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨l,h,rfl⟩ := d.reach _ (s.second.pad (s.tests hx) s.bound)
    exact d.labels s.first image le (le_refl _) (BGT.Walks.in_power d.alpha.unit h (pos ..))
  exact apply_test m b u j a (d.labels s.first image le le_rfl mem) s.first s.third s.slide
    d.form s.tests mem see s.length rfl pr (tracks tr mem)
    (mul_nonneg (Nat.cast_nonneg _) (slack_pos ..).le)
    (c.2.1.trans (c.2.2.trans (by linarith only [MatrixDetection.budget]))) near
    s.fixed s.after s.enough s.price
end Growth.JoinedAlphabet
end
@[expose] public noncomputable section
namespace Growth.JoinedAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
theorem excludes [Nontrivial F₀] (d : Joined Ω ι R₀ F w q R)
    (m : Marking S n D t) (b : ShortNormalTests.Reserve r n t) (u : 0 < r)
    (image : R₀.image σ = S) (le : R*cap t ≤ r)
    (j : Family σ C Y₀) (normal : (gen (F.image σ)).Normal) (q₀ : 0 < q)
    (s : Shielded R₀ F W₀ Y₀ U P T w q k p e δ t)
    (see : Sees U σ (P+T) W₀ k) (pr : Projects f P)
    (tr : ∀ y ∈ Ω, Track f (U (ι y)) (V₀ y) (slack t))
    (g : ∀ y ∈ Y₀, ‖(op (U y)-1)*N‖ ≤ piece)
    (c : ∀ x ∈ Q₀, N (f x) = f x)
    (a : ∀ x ∈ R₀^r, σ x = 1 → ‖op (U x)-1‖ ≤ slack t)
    (l : Design Ω V₀ Q₀ J K μ t)
    (res : ResistantSet.Resistant P₀ t) (ma : Match Ω (σ.comp ι) P₀ t)
    (v : scale t 3999999 ≤ Real.log V.card)
    (short : ∀ x ∈ V, ∃ y ∈ F^q, σ y = x) : False := by
  have w : Weights Ω V₀ Q₀ J K μ t :=
    ⟨d.alpha,l.size,l.high,l.small,l.units,l.central,l.support,l.moments,l.field⟩
  have sub : Y₀ ⊆ F^q := fun _ y => s.second.pad (s.tests y) s.bound
  refine FiniteAlphabet.excludes m b u res w (d.anchors s.second j normal q₀ sub tr m.time g c)
    (fun _ hz => s.detected d m b u image le j see pr tr hz)
    (fun _ hz => MovingLetters.close tr (slack_pos ..).le d.wide s.first
      ((Nat.mul_le_mul_left R (below_cap m.time (by norm_num))).trans le)
      a (close_fit m.time) hz) v ?_
    (fun _ hz => d.labels s.first image le (below_cap m.time (by norm_num)) hz) ma
  intro x hx
  obtain ⟨y,i,e⟩ := short x hx
  obtain ⟨z,b,g⟩ := d.reach y i
  exact ⟨z,b,(congrArg σ g).trans e⟩
end Growth.JoinedAlphabet
end

/- Growth project. Forming a finite alphabet that preserves matched labels and the moment law.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MatchingAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
omit [FiniteDimensional ℝ F₀]
def word (Γ E : Type) [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Γ × Rot E →* Γ := MonoidHom.fst _ _

def rot (Γ E : Type) [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Γ × Rot E →* Rot E := MonoidHom.snd _ _

def Linear (J K : F₀ →L[ℝ] F₀) (X : Rot F₀) :=
  Commute J (op X) ∧ Commute K (op X)

theorem Linear.inv {X : Rot F₀} (l : Linear J K X) : Linear J K X⁻¹ := by
  have aux (M : F₀ →L[ℝ] F₀) (e : Commute M (op X)) : Commute M (op X⁻¹) := by
    change M*op X⁻¹ = op X⁻¹*M
    calc
      _ = op X⁻¹*(op X*M)*op X⁻¹ := by rw [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]
      _ = _ := by rw [←e.eq,mul_assoc,mul_assoc M,←map_mul,mul_inv_cancel,map_one,mul_one]
  exact ⟨aux _ l.1,aux _ l.2⟩

theorem Linear.mul {X Y : Rot F₀} (l : Linear J K X) (u : Linear J K Y) : Linear J K (X*Y) := by
  unfold Linear
  rw [map_mul]
  exact ⟨l.1.mul_right u.1,l.2.mul_right u.2⟩

theorem Linear.one (J K : F₀ →L[ℝ] F₀) : Linear J K 1 := by
  rw [Linear,map_one];exact ⟨Commute.one_right _,Commute.one_right _⟩

def joint (U : Γ →* Rot E) (f : F₀ →ₗᵢ[ℝ] E)
    (F : Finset Γ) (B : Finset (Rot F₀)) (ε : ℝ) :=
  (F ×ˢ B).filter fun u => Track f (U u.1) u.2 ε

theorem mem_joint {x : Γ × Rot F₀} :
    x ∈ joint U f F B₁ ε ↔ (x.1 ∈ F ∧ x.2 ∈ B₁) ∧ Track f (U x.1) x.2 ε := by
  simp only [joint,mem_filter,mem_product]

theorem alphabet (a : Alphabet F) (b : Alphabet B₁) (p : 0 ≤ ε) :
    Alphabet (joint U f F B₁ ε) := by
  refine ⟨mem_joint.mpr ⟨⟨a.unit,b.unit⟩,?_⟩,?_⟩
  · change Track f (U 1) 1 ε
    rw [map_one]
    intro v
    change ‖f v-f v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg p (norm_nonneg _)
  intro x hx
  obtain ⟨⟨l,r⟩,s⟩ := mem_joint.mp hx
  refine mem_joint.mpr ⟨⟨a.inv _ l,b.inv _ r⟩,?_⟩
  change Track f (U x.1⁻¹) x.2⁻¹ ε
  rw [map_inv]
  exact s.inv
end Growth.MatchingAlphabet
end
@[expose] public noncomputable section
namespace Growth.MatchingAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
omit [FiniteDimensional ℝ F₀]
structure Correspond (U : Γ →* Rot E) (f : F₀ →ₗᵢ[ℝ] E)
    (F : Finset Γ) (B : Finset (Rot F₀)) (J K : F₀ →L[ℝ] F₀) (ε : ℝ) : Prop where
  alpha : Alphabet B
  pos : 0 ≤ ε
  linear : ∀ Y ∈ B, Linear J K Y
  left : ∀ x ∈ F, ∃ Y ∈ B, Track f (U x) Y ε
  right : ∀ Y ∈ B, ∃ x ∈ F, Track f (U x) Y ε

theorem Correspond.word_eq (c : Correspond U f F B₁ J K ε) :
    (joint U f F B₁ ε).image (word Γ F₀) = F := by
  ext x
  constructor
  · intro g
    obtain ⟨y,l,rfl⟩ := mem_image.mp g
    exact (mem_joint.mp l).1.1
  intro g
  obtain ⟨y,l,r⟩ := c.left _ g
  exact mem_image.mpr ⟨(x,y),mem_joint.mpr ⟨⟨g,l⟩,r⟩,rfl⟩

theorem Correspond.rot_eq (c : Correspond U f F B₁ J K ε) :
    (joint U f F B₁ ε).image (rot Γ F₀) = B₁ := by
  ext x
  constructor
  · intro g
    obtain ⟨y,l,rfl⟩ := mem_image.mp g
    exact (mem_joint.mp l).1.2
  intro g
  obtain ⟨y,l,r⟩ := c.right _ g
  exact mem_image.mpr ⟨(y,x),mem_joint.mpr ⟨⟨l,g⟩,r⟩,rfl⟩

theorem Correspond.long (c : Correspond U f F B₁ J K ε) (q : ℕ) {x}
    (l : x ∈ (joint U f F B₁ ε)^q) : Linear J K (rot Γ F₀ x) := by
  induction q generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at l
    rw [l,map_one]
    exact Linear.one ..
  | succ q ih =>
    rw [pow_succ] at l
    obtain ⟨u,g,v,h,rfl⟩ := mem_mul.mp l
    rw [map_mul]
    exact (ih g).mul (c.linear _ (mem_joint.mp h).1.2)
end Growth.MatchingAlphabet
end
@[expose] public noncomputable section
namespace Growth.MatchingAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
omit [FiniteDimensional ℝ F₀]
structure Differences (P : Finset G) (σ : Γ →* G) (U : Γ →* Rot E)
    (f : F₀ →ₗᵢ[ℝ] E) (R₀ : Finset Γ) (J K : F₀ →L[ℝ] F₀) (w : ℕ) (t : ℝ) : Prop where
  lift : ∃ R : Finset G, R ⊆ P ∧ R.Nonempty ∧ (P.card:ℝ) ≤ Real.exp (scale t 3500000)*R.card ∧
    ∃ x : G, ∀ y ∈ R, ∃ g ∈ R₀^w, σ g = x*y ∧
      ∃ X, Linear J K X ∧ Track f (U g) X (JoinedAlphabet.slack t)

theorem Differences.pairs (v : Differences P₀ σ U f R₀ J K w t)
    (a : Alphabet R₀) :
    ∃ O : Finset (Γ × Rot F₀), Alphabet O ∧ Match O (σ.comp (word Γ F₀)) P₀ t ∧
      ∀ y ∈ O, word Γ F₀ y ∈ R₀^w ∧ Linear J K (rot Γ F₀ y) ∧
        Track f (U (word Γ F₀ y)) (rot Γ F₀ y) (JoinedAlphabet.slack t) := by
  obtain ⟨R,l,p,b,u,d⟩ := v.lift
  choose g h e Y s m using fun r : ↥R => d r.val r.prop
  let Z := univ.image (fun r => (g r,Y r))
  let O := insert (1:Γ × Rot F₀) (Z ∪ Z⁻¹)
  refine ⟨O,⟨mem_insert_self ..,?_⟩,⟨R,l,p,b,u,?_⟩,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|j₀
    · simp [O]
    apply mem_insert_of_mem
    rcases mem_union.mp j₀ with e|e
    · exact mem_union_right _ (mem_inv.mpr ⟨_,e,rfl⟩)
    obtain ⟨u,h,rfl⟩ := mem_inv.mp e
    rw [inv_inv]
    exact mem_union_left _ h
  · intro y hy
    let r : ↥R := ⟨y,hy⟩
    exact ⟨(g r,Y r),mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ r))),e r⟩
  intro y hy
  rcases mem_insert.mp hy with rfl|j₀
  · rw [map_one,map_one,map_one]
    refine ⟨one_mem_pow a.unit,Linear.one ..,?_⟩
    intro x
    change ‖f x-f x‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg (JoinedAlphabet.slack_pos ..).le (norm_nonneg _)
  rcases mem_union.mp j₀ with i|i
  · obtain ⟨r,_,rfl⟩ := mem_image.mp i
    exact ⟨h r,s r,m r⟩
  obtain ⟨a,ha,rfl⟩ := mem_inv.mp i
  obtain ⟨r,_,rfl⟩ := mem_image.mp ha
  rw [map_inv,map_inv,map_inv]
  exact ⟨(a.power _).inv _ (h r),(s r).inv,(m r).inv⟩
end Growth.MatchingAlphabet
end
@[expose] public noncomputable section
namespace Growth.MatchingAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
omit [FiniteDimensional ℝ F₀]
structure Record (B₁ : Finset (Rot F₀)) (Q₀ : Submodule ℝ F₀) (J K : F₀ →L[ℝ] F₀)
    (μ : Law F₀) (q : ℕ) (t : ℝ) : Prop where
  size : Size t (Module.finrank ℝ F₀)
  high : 10^90 ≤ t
  small : dR Q₀ ≤ scale t 2999800
  units : ScalarList J K
  support : ∀ i ∈ μ.atoms, i.2 ∈ B₁^q
  moments : LeftMoments μ Q₀ J K (Steps t 450000) (OrderSearch.precision t)
  field : forbidden J K Q₀ = Q₀

theorem enlarge [DecidableEq Λ] {A B : Finset Λ} (a : Alphabet A) (b : Alphabet B) :
    Alphabet (A ∪ B) := by
  refine ⟨mem_union_left _ a.unit,?_⟩
  intro x hx
  exact mem_union.mpr ((mem_union.mp hx).imp (a.inv x) (b.inv x))

theorem matched [DecidableEq Λ] {A B : Finset Λ} (h : Match A π P₀ t) : Match (A ∪ B) π P₀ t := by
  obtain ⟨R,i,c,d,x,e⟩ := h
  refine ⟨R,i,c,d,x,?_⟩
  intro y hy
  obtain ⟨z,l,u⟩ := e y hy
  exact ⟨z,mem_union_left _ l,u⟩
end Growth.MatchingAlphabet
end
@[expose] public noncomputable section
namespace Growth.MatchingAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
omit [FiniteDimensional ℝ F₀] in
theorem tracked (q : ℕ) {x}
    (l : x ∈ (joint U f F B₁ ε)^q) : Track f (U (word Γ F₀ x)) (rot Γ F₀ x) (q*ε) := by
  induction q generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at l
    simp [l,Track]
  | succ q ih =>
    rw [pow_succ] at l
    obtain ⟨u,g,v,h,rfl⟩ := mem_mul.mp l
    rw [map_mul,map_mul,map_mul,Nat.cast_succ,add_mul,one_mul]
    exact (ih g).mul (mem_joint.mp h).2

theorem combine (c : Correspond U f F B₁ J K ε)
    (v : Differences P₀ σ U f R₀ J K w t) (l : Record B₁ Q₀ J K μ q t)
    (a : Alphabet R₀) (b : Alphabet F)
    (w₀ : w ≤ R) (size : F^q ⊆ R₀^R)
    (err : q*ε ≤ JoinedAlphabet.slack t) :
    ∃ Ω : Finset (Γ × Rot F₀), Joined Ω (word Γ F₀) R₀ F w q R ∧
      Design Ω (rot Γ F₀) Q₀ J K μ t ∧ Match Ω (σ.comp (word Γ F₀)) P₀ t ∧
      ∀ x ∈ Ω, Track f (U (word Γ F₀ x)) (rot Γ F₀ x) (JoinedAlphabet.slack t) := by
  obtain ⟨O,alp,ma,cond⟩ := v.pairs a
  let Y := joint U f F B₁ ε
  have s : (Y^q).image (word Γ F₀) = F^q := by rw [image_pow,c.word_eq]
  have u : (Y^q).image (rot Γ F₀) = B₁^q := by rw [image_pow,c.rot_eq]
  have ok : Alphabet (O ∪ Y^q) := enlarge alp ((alphabet (U:=U) (f:=f) b c.alpha c.pos).power q)
  have form (x) (y : x ∈ O ∪ Y^q) : word Γ F₀ x ∈ R₀^w ∨ word Γ F₀ x ∈ F^q := by
    rcases mem_union.mp y with z|z
    · exact Or.inl (cond _ z).1
    exact Or.inr (s ▸ mem_image_of_mem (word Γ F₀) z)
  refine ⟨O ∪ Y^q,⟨ok,?_,form,?_⟩,⟨l.size,l.high,l.small,l.units,?_,?_,l.moments,l.field⟩,
    matched ma,?_⟩
  · intro x y
    exact (form x y).elim (fun h => a.pad h w₀) (fun h => size h)
  · intro y hy
    rw [←s] at hy
    obtain ⟨x,e,h⟩ := mem_image.mp hy
    exact ⟨x,mem_union_right _ e,h⟩
  · intro x y
    exact (mem_union.mp y).elim (fun h => (cond _ h).2.1) (c.long q)
  · intro i hi
    have z := l.support _ hi
    rw [←u] at z
    obtain ⟨x,e,h⟩ := mem_image.mp z
    exact ⟨x,mem_union_right _ e,h⟩
  intro x y
  rcases mem_union.mp y with z|z
  · exact (cond _ z).2.2
  exact (tracked q z).relax err
end Growth.MatchingAlphabet
end
@[expose] public noncomputable section
namespace Growth.MatchingAlphabet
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
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
theorem excludes [Nontrivial F₀] (m : Marking S n D t)
    (b : ShortNormalTests.Reserve r n t) (u : 0 < r)
    (image : R₀.image σ = S) (le : R*cap t ≤ r)
    (j : Family σ C Y₀) (normal : (gen (F.image σ)).Normal) (q₀ : 0 < q)
    (s : Shielded R₀ F W₀ Y₀ U P T w q k p e δ t)
    (see : Sees U σ (P+T) W₀ k) (pr : Projects f P)
    (g : ∀ y ∈ Y₀, ‖(op (U y)-1)*N‖ ≤ JoinedAlphabet.piece)
    (c : ∀ x ∈ Q₀, N (f x) = f x)
    (a : ∀ x ∈ R₀^r, σ x = 1 → ‖op (U x)-1‖ ≤ JoinedAlphabet.slack t)
    (res : ResistantSet.Resistant P₀ t)
    (v : scale t 3999999 ≤ Real.log V.card)
    (short : ∀ x ∈ V, ∃ y ∈ F^q, σ y = x)
    (z : Correspond U f F B₁ J K ε)
    (ma : Differences P₀ σ U f R₀ J K w t) (l : Record B₁ Q₀ J K μ q t)
    (w₀ : w ≤ R) (size : F^q ⊆ R₀^R)
    (err : q*ε ≤ JoinedAlphabet.slack t) : False := by
  obtain ⟨Ω,d,y,h,tr⟩ := combine z ma l s.first s.second w₀ size err
  exact JoinedAlphabet.excludes d m b u image le j normal q₀ s see pr tr g c a y res h v short
end Growth.MatchingAlphabet
end

/- Growth project. Quiet words and the marked group test.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TestingOrbit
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

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Λ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
omit [FiniteDimensional ℝ E] in
theorem translated (U : Γ →* Rot E) (g b : Γ) (T : E →L[ℝ] E) :
    ‖(op (U b)-1)*op (U g)*T‖ = ‖(op (U (g⁻¹*b*g))-1)*T‖ := by
  rw [←op_left (U g⁻¹),←mul_assoc,←mul_assoc,mul_sub,mul_one,sub_mul,
    ←map_mul,←map_mul,←map_mul,←map_mul,←map_mul,←map_mul,inv_mul_cancel,map_one,map_one]

theorem uniform (l : Alphabet R₀)
    (u : Initial U σ (ball R₀ a j) m d) (slot : h+j ≤ i) :
    ∃ b ∈ (ball R₀ a j)^(m^2), σ b ≠ 1 ∧
      ∀ W : Submodule ℝ E, (finrank ℝ W:ℝ) ≤ d →
        Stays U W.starProjection (ball R₀ a i) ((m:ℝ)^8)⁻¹ →
        ∀ g ∈ ball R₀ b h, ‖(op (U g)-1)*W.starProjection‖ ≤ (m:ℝ)⁻¹ := by
  obtain ⟨b,hb,nb,z⟩ := u
  have y : Handles U (ball R₀ a j) b d ((m:ℝ)^8)⁻¹ (m:ℝ)⁻¹ 0 := by
    intro W δ p _ e s
    simpa using z W p (QuietBrackets.Stays.up s e)
  refine ⟨b,hb,nb,fun W p s g v => ?_⟩
  simpa using y.orbit l (by positivity) slot p (by positivity) le_rfl s v

theorem activate (m₀ : Marking S n D t) (v : ShortNormalTests.Reserve r n t)
    (l : Alphabet R₀) (image : R₀.image σ = S) (p : 0 < r)
    (ha : a ∈ R₀^r) (na : σ a ≠ 1)
    (u : Initial U σ (ball R₀ a (moves t)) m d)
    (high : (m:ℝ)⁻¹ ≤ piece) (slot : w*cap t+2*moves t ≤ i)
    (q₀ : m^2 ≤ q) (size : (ball R₀ a i)^q ⊆ R₀^r)
    (small₁ : (finrank ℝ W₁:ℝ) ≤ d) (small₂ : (finrank ℝ W₂:ℝ) ≤ d)
    (fixed₁ : Stays U W₁.starProjection (ball R₀ a i) ((m:ℝ)^8)⁻¹)
    (fixed₂ : Stays U W₂.starProjection (ball R₀ a i) ((m:ℝ)^8)⁻¹) :
    (gen ((ball R₀ a i).image σ)).Normal ∧
      ∃ (Y : Finset Γ) (C : Finset G), Family σ C Y ∧ Y ⊆ (ball R₀ a i)^(m^2) ∧
        (∀ y ∈ Y, ‖(op (U y)-1)*W₁.starProjection‖ ≤ piece) ∧
        (∀ y ∈ Y, ∀ g ∈ R₀^(w*cap t),
          ‖(op (U y)-1)*op (U g)*W₂.starProjection‖ ≤ MatrixDetection.tol/2) := by
  obtain ⟨b,z,nb,h⟩ := uniform (i:=i) (h:=w*cap t+moves t) l u (by omega)
  have sub := QuietBrackets.slide (j:=0) (k:=i) (p:=moves t) l z (by omega)
  have c : ball R₀ b (moves t) ⊆ (ball R₀ a i)^(m^2) := by
    intro y hy
    simpa using sub _ (one_mem_pow l.unit) y hy
  have bs := size ((letters l).pad (c (base l)) q₀)
  refine ⟨(QuietBrackets.normal m₀ v l image p na ha (by omega)).normal,_,_,
    QuietBrackets.normal m₀ v l image p nb bs le_rfl,c,?_,?_⟩
  · intro y hy
    exact (h _ small₁ fixed₁ _ (spin_mono l (Nat.le_add_left _ _) hy)).trans high
  intro y hy g hg
  rw [translated]
  have f := shifted l ((l.power _).inv _ hg) (le_refl _) hy
  rw [inv_inv] at f
  exact (h _ small₂ fixed₂ _ f).trans (high.trans (tiny m₀.time).2.2)
end Growth.TestingOrbit
end
@[expose] public noncomputable section
namespace Growth.TestingOrbit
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

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Λ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open ContinuousLinearMap
omit [FiniteDimensional ℝ F₀] in
theorem from_leaks (b : ‖op Y*W.starProjection-W.starProjection*op Y*W.starProjection‖ ≤ δ)
    (c : ‖op Y⁻¹*W.starProjection-W.starProjection*op Y⁻¹*W.starProjection‖ ≤ δ) :
    commError W.starProjection Y ≤ 2*δ := by
  rw [←adjoint.norm_map (op Y⁻¹*W.starProjection-W.starProjection*op Y⁻¹*W.starProjection),
    map_sub,transpose_mul,transpose_mul,transpose_mul,proj_adj,counit] at c
  rw [commError,show W.starProjection*op Y-op Y*W.starProjection =
    (W.starProjection*op Y-W.starProjection*(op Y*W.starProjection))-
    (op Y*W.starProjection-W.starProjection*op Y*W.starProjection) by noncomm_ring,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add c b)

omit [FiniteDimensional ℝ F₀] in
theorem leak (p : 0 ≤ δ) (h : ∀ x ∈ W, ∃ y ∈ W, ‖Y x-y‖ ≤ δ*‖x‖) :
    ‖op Y*W.starProjection-W.starProjection*op Y*W.starProjection‖ ≤ 2*δ := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  let x := W.starProjection v
  obtain ⟨y,hy,b⟩ := h x (W.starProjection_apply_mem _)
  change ‖Y x-W.starProjection (Y x)‖ ≤ _
  have d := b.trans (mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le v) p)
  rw [show Y x-W.starProjection (Y x) = (Y x-y)-W.starProjection (Y x-y) by
    rw [map_sub,W.starProjection_eq_self_iff.mpr hy];abel,mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add d ((W.norm_starProjection_apply_le _).trans d))

omit [FiniteDimensional ℝ E] in
theorem compare {X : Rot F₀} (tr : Track f Y X ε)
    (b : commError Q₀.starProjection X ≤ δ) :
    ∀ x ∈ Q₀.map f.toLinearMap, ∃ y ∈ Q₀.map f.toLinearMap, ‖Y x-y‖ ≤ (ε+δ)*‖x‖ := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
  refine ⟨f (Q₀.starProjection (X u)),
    Submodule.mem_map.mpr ⟨_,Q₀.starProjection_apply_mem _,rfl⟩,?_⟩
  change ‖Y (f u)-_‖ ≤ _*‖f u‖
  rw [f.norm_map,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (X u)) _).trans (add_le_add (tr _) ?_)
  rw [←map_sub,f.norm_map,norm_sub_rev]
  have e := ((Q₀.starProjection*op X-op X*Q₀.starProjection).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  change ‖Q₀.starProjection (X u)-X (Q₀.starProjection u)‖ ≤ _ at e
  rwa [Q₀.starProjection_eq_self_iff.mpr hu] at e

theorem transfer (z : Correspond U f F B₁ J K ε)
    (s : ∀ x ∈ B₁, commError Q₀.starProjection x ≤ δ)
    (le : 2*(2*(ε+δ)) ≤ η) :
    Stays U (Q₀.map f.toLinearMap).starProjection F η := by
  intro a ha
  obtain ⟨x,hx,r⟩ := z.left _ ha
  have p := add_nonneg z.pos ((norm_nonneg _).trans (s x hx))
  exact (from_leaks (leak p (compare r (s x hx)))
    (leak p (compare r.inv (s _ (z.alpha.inv _ hx))))).trans le
end Growth.TestingOrbit
end
@[expose] public noncomputable section
namespace Growth.TestingOrbit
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

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Λ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
structure Costs (w i q k e m R r : ℕ) (ε δ η t : ℝ) : Prop where
  cap_le : R*cap t ≤ r
  lower : w ≤ R
  length : 2*(e*q*cap t)+2*(e*(m^2)) ≤ k
  bound : m^2 ≤ q
  positive : 0 < q
  after : w*cap t+2*moves t ≤ i
  price : ((e*q*cap t:ℕ):ℝ)*δ ≤ MatrixDetection.tol/4
  cost : 0 ≤ δ
  track : q*ε ≤ JoinedAlphabet.slack t
  tiny : (m:ℝ)⁻¹ ≤ piece
  left : 2*(2*(ε+η)) ≤ ((m:ℝ)^8)⁻¹
  right : e*δ ≤ ((m:ℝ)^8)⁻¹

structure Site (U : Γ →* Rot E) (σ : Γ →* G) (R₀ W₀ : Finset Γ) (a : Γ)
    (S : Finset G) (P : E →L[ℝ] E) (W : Submodule ℝ E)
    (n D r R w i q k e m : ℕ) (ε δ η t : ℝ) : Prop where
  costs : Costs w i q k e m R r ε δ η t
  marking : Marking S n D t
  reserve : ShortNormalTests.Reserve r n t
  pos : 0 < r
  first : Alphabet R₀
  image : R₀.image σ = S
  third : Alphabet W₀
  seed : a ∈ R₀^r
  live : σ a ≠ 1
  small : (finrank ℝ W:ℝ) ≤ scale t 2999900
  slide : Slide R₀ (ball R₀ a i) W₀ (w*cap t) e
  fixed : ∀ y ∈ W₀, commError P (U y) ≤ δ ∧ commError W.starProjection (U y) ≤ δ
  see : Sees U σ (P+W.starProjection) W₀ k
  test : Initial U σ (ball R₀ a (moves t)) m (scale t 2999900)
  agree : ∀ x ∈ R₀^r, σ x = 1 → ‖op (U x)-1‖ ≤ JoinedAlphabet.slack t
  size : (ball R₀ a i)^q ⊆ R₀^R
  supply : scale t 3999999 ≤ Real.log (((ball R₀ a i).image σ)^q).card

theorem excludes [Nontrivial F₀]
    (s : Site U σ R₀ W₀ a S P W n D r R w i q k e m ε δ η t)
    (pr : Projects f P) (res : ResistantSet.Resistant P₀ t)
    (z : Correspond U f (ball R₀ a i) B₁ J K ε)
    (ma : Differences P₀ σ U f R₀ J K w t) (l : Record B₁ Q₀ J K μ q t)
    (comm : ∀ x ∈ B₁, commError Q₀.starProjection x ≤ η) : False := by
  have h := s.costs
  have size := (Nat.le_mul_of_pos_right R (show 0 < cap t from pos ..)).trans h.cap_le
  have d : (finrank ℝ (Q₀.map f.toLinearMap):ℝ) ≤ scale t 2999900 :=
    (Nat.cast_le.mpr (Submodule.finrank_map_le ..)).trans
      (l.small.trans (scale_mono (positive s.marking.time).le (by norm_num)))
  have d' : Stays U W.starProjection (ball R₀ a i) ((m:ℝ)^8)⁻¹ := by
    intro y hy
    have c : y ∈ W₀^e := by simpa using s.slide _ (one_mem_pow s.first.unit) y hy
    exact (advance U _ W₀ (fun _ g => (s.fixed _ g).2) c).trans h.right
  obtain ⟨d₀,Y,C,j₁,short,g,after⟩ :=
    activate s.marking s.reserve s.first s.image s.pos s.seed s.live s.test h.tiny
      h.after h.bound (fun _ y => s.first.pad (s.size y) size)
      d s.small (transfer z comm h.left) d'
  have u : Shielded R₀ (ball R₀ a i) W₀ Y U P W.starProjection w q k (m^2) e δ t :=
    ⟨s.first,letters s.first,s.third,s.slide,short,h.length,h.bound,s.fixed,after,h.price,h.cost⟩
  refine MatchingAlphabet.excludes s.marking s.reserve s.pos s.image h.cap_le j₁ d₀
    h.positive u s.see pr g ?_ s.agree res s.supply ?_ z ma l h.lower s.size h.track
  · exact fun x hx => Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  intro x hx
  rw [←image_pow] at hx
  exact mem_image.mp hx
end Growth.TestingOrbit
end

/- Growth project. Inputs for the common subspace on successive alphabets.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.OrbitWindow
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

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
structure Window where
  t : ℝ
  z : ℕ
  B : ℕ
  p : ℕ
  m : ℕ
  q : ℕ
  C : ℕ
  time : 1000000000000 ≤ t
  big : 10^15 ≤ B
  moves_le : moves t ≤ p
  start : 16 ≤ p
  spin : 8^q ≤ p
  squeeze : QuietBrackets.rate q ≤ ((z:ℝ)^100)⁻¹
  ratio : p^1000 ≤ B
  lower : B ≤ m
  upper : m^100 ≤ z
  many : scale t 3000001 < C * scale t 2999800
  room : 100*(C+2) ≤ B
  budget : B^(10^10*(C+2)) ≤ z
  cap : JoinedAlphabet.cap t ≤ B
  last : JoinedAlphabet.slack t ≤ JoinedAlphabet.piece
  weight : 4*scale t 2999800 ≤ scale t 2999900

variable {c : Window}

theorem Window.small (c : Window) : c.p ≤ c.B :=
  (Nat.le_self_pow (by decide : 1000 ≠ 0) _).trans c.ratio

theorem Window.middle (c : Window) : c.m ≤ c.z :=
  (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans c.upper

theorem Window.base (c : Window) : c.B ≤ c.z := c.lower.trans c.middle
theorem Window.top (c : Window) : 10^15 ≤ c.z := c.big.trans c.base
theorem Window.active (c : Window) : moves c.t ≤ c.z := c.moves_le.trans (c.small.trans c.base)
theorem Window.bp (c : Window) : 0 < c.B := by have := c.big;omega
theorem Window.zp (c : Window) : 0 < c.z := by have := c.top;omega

theorem Window.tower (c : Window) {j : ℕ} (h : j ≤ 10^10*(c.C+2)) :
    c.B^j ≤ c.z := (Nat.pow_le_pow_right c.bp h).trans c.budget

theorem Window.up (c : Window) {j i : ℕ} (h : j ≤ i) : c.z^j ≤ c.z^i :=
  Nat.pow_le_pow_right c.zp h

theorem Window.add (c : Window) {j : ℕ} {u : ℕ} (s : u ≤ c.z) :
    u*c.z^j ≤ c.z^(j+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ s

theorem Window.pads (c : Window) {i : ℕ} (p : 0 < i) : c.z ≤ c.z^i :=
  Nat.le_self_pow p.ne' _

theorem Window.basic (c : Window) :
    c.z^100*c.z^100 ≤ c.z^220 ∧ 2*c.z^80+c.z ≤ c.z^100 := by
  have x := c.top
  have b : 3*c.z^80 ≤ c.z^100 := (c.add (by omega : 3 ≤ c.z)).trans (c.up (by decide))
  have y := c.pads (by decide : 0 < 80)
  rw [←pow_add]
  exact ⟨c.up (by decide),by omega⟩

theorem Window.mono (c : Window) (h : j ≤ i) :
    (c.z:ℝ)^j ≤ (c.z:ℝ)^i := by exact_mod_cast c.up h
end Growth.OrbitWindow
end
@[expose] public noncomputable section
namespace Growth.OrbitWindow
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

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
structure LocalSet (c : Window) (R₀ : Finset Γ) (σ : Γ →* G) (F : Finset Γ) : Prop where
  alpha : Alphabet F
  size : F ⊆ R₀^(c.z^100)
  normal : (gen (F.image σ)).Normal
  live : gen (F.image σ) ≠ ⊥

structure Ground (c : Window) (S : Finset G) (D n : ℕ) (R₀ : Finset Γ) (σ : Γ →* G)
    (U : Γ →* Rot E) (V₀ : Γ →* Rot F₀) : Prop where
  marking : Marking S n D c.t
  reserve : ShortNormalTests.Reserve (c.z^220) n c.t
  first : Alphabet R₀
  image : R₀.image σ = S
  seed : ∃ x ∈ R₀, σ x ≠ 1
  dim : (finrank ℝ E:ℝ) ≤ scale c.t 3000001
  detect : ∀ x ∈ R₀^(c.z^220), ‖op (U x)-1‖ ≤ 1/200 → σ x = 1
  agree : ∀ x ∈ R₀^(c.z^220), σ x = 1 → ‖op (U x)-1‖ ≤ JoinedAlphabet.slack c.t
  tensor : ∀ F, LocalSet c R₀ σ F → Initial V₀ σ F c.p (scale c.t 2500000)
  test : ∀ F, LocalSet c R₀ σ F → Initial U σ F c.m (scale c.t 2999900)
  high : ∀ F, LocalSet c R₀ σ F → Initial U σ F c.z (4*scale c.t 2999999)
  supply : ∀ F, LocalSet c R₀ σ F →
    scale c.t 3999999 ≤ Real.log (((F.image σ)^c.z).card)

variable {c : Window}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀] in
theorem LocalSet.short (u : LocalSet c R₀ σ F) (l : Alphabet R₀) (h : i ≤ c.z^100) :
    F^i ⊆ R₀^(c.z^220) := by
  have v := (Nat.mul_le_mul_left (c.z^100) h).trans c.basic.1
  have b : F^i ⊆ (R₀^(c.z^100))^i := pow_subset_pow_left u.size
  rw [←pow_mul] at b
  exact b.trans (pow_subset_pow_right l.unit v)

theorem Ground.bracket (h : Ground c S D n R₀ σ U V₀) (f : LocalSet c R₀ σ F)
    (p : 0 < k) (l : k ≤ c.z^100) : Brackets σ F (moves c.t) k := by
  refine brackets h.marking h.reserve f.alpha p ?_ f.normal
  rw [←h.image,←image_pow,←image_pow]
  exact image_subset_image (f.short h.first l)

theorem Ground.orbit (h : Ground c S D n R₀ σ U V₀)
    (ne : σ a ≠ 1) (s : a ∈ R₀^c.z) (l : moves c.t ≤ i) (u : i ≤ c.z^80) :
    LocalSet c R₀ σ (ball R₀ a i) := by
  have v := QuietBrackets.normal h.marking h.reserve h.first h.image
    (pow_pos c.zp _) ne (h.first.pad s (c.pads (by decide))) l
  refine ⟨letters h.first,inside h.first s ?_,v.normal,v.active⟩
  have := c.basic.2
  omega

theorem Ground.short (h : Ground c S D n R₀ σ U V₀)
    (ne : σ a ≠ 1) (s : a ∈ R₀^c.z) :
    LocalSet c R₀ σ (ball R₀ a (moves c.t)) :=
  h.orbit ne s le_rfl (c.active.trans (c.pads (by decide)))
end Growth.OrbitWindow
end
@[expose] public noncomputable section
namespace Growth.OrbitWindow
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

open MatrixDetection
variable {Ω : Finset Λ} {R₀ W₀ : Finset Γ} {ι : Λ →* Γ} {e p q h j₀ : ℕ}
  {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] {V₀ : Γ →* Rot F₀}
  {f : F₀ →ₗᵢ[ℝ] E}
open MovingLetters FiniteAlphabet
variable [FiniteDimensional ℝ F₀] {Q₀ : Submodule ℝ F₀}
  {J K : F₀ →L[ℝ] F₀} {μ : Law F₀} {P₀ : Finset G} {ε₀ δ₀ : ℝ}
open JoinedAlphabet
variable {B₁ : Finset (Rot F₀)} {R₁ : Finset G}
  {O O₁ : Finset (Γ × Rot F₀)}
open CornerBounds QuietBrackets MatchingAlphabet Module
variable {d : ℝ} {m : ℕ} {W₁ W₂ : Submodule ℝ E}
open TestingOrbit
open BGT.Walks
variable {Y₂ : Submodule ℝ E} {S₀ : Finset Γ} {L₀ : ℕ}
variable {c : Window}

def cut (c : Window) : ℝ := ((c.z:ℝ)^30)⁻¹
def gain (c : Window) : ℝ := ((c.z:ℝ)^100)⁻¹

theorem Window.cast (c : Window) : (10:ℝ)^15 ≤ c.z := by exact_mod_cast c.top
theorem Window.pos (c : Window) : (0:ℝ) < c.z := Nat.cast_pos.mpr c.zp
theorem Window.tiny (c : Window) : 0 ≤ gain c := by unfold gain;positivity

theorem Window.fast (c : Window) (h : m ≤ c.z) (p : 0 < m) : cut c ≤ ((m:ℝ)^8)⁻¹ := by
  apply (inv_le_inv₀ (by have := c.pos;positivity) (by positivity)).mpr
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 8).trans (c.mono (by decide))

theorem Window.burn (c : Window) (h : m ≤ c.z) :
    ((m^3:ℕ):ℝ)*cut c ≤ 1/1000 := by
  have j : ((m^3:ℕ):ℝ) ≤ (c.z:ℝ)^3 := by exact_mod_cast Nat.pow_le_pow_left h 3
  rw [cut,←div_eq_mul_inv,div_le_div_iff₀ (by have := c.pos;positivity) (by norm_num),one_mul]
  exact (mul_le_mul j (show (1000:ℝ) ≤ c.z by linarith only [c.cast])
      (by norm_num) (by positivity)).trans (by rw [←pow_succ];exact c.mono (by decide))

theorem Window.m3 (c : Window) : c.m^3 ≤ c.z :=
  (Nat.pow_le_pow_right (c.bp.trans_le c.lower) (by decide : 3 ≤ 100)).trans c.upper

theorem Window.price (c : Window) : c.p^3 ≤ c.B :=
  (Nat.pow_le_pow_right (by have := c.start;omega : 0 < c.p) (by decide : 3 ≤ 1000)).trans c.ratio

theorem Ground.smaller {F' : Type} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    [FiniteDimensional ℝ F'] {A₀ : Γ →* Rot F'} (h : Ground c S D n R₀ σ U V₀) (l : LocalSet c R₀ σ F)
    (lo : c.p ≤ m) (hi : m ≤ c.m) (y : Initial A₀ σ F m d) :
    ∃ g ∈ F^(m^3), σ g ≠ 1 ∧ Handles A₀ F g d (cut c) (QuietBrackets.rate c.q) (m^3) := by
  have start := c.start.trans lo
  have mp : 0 < m := by omega
  have s := hi.trans c.middle
  have z : m^3 ≤ c.z^100 := (Nat.pow_le_pow_left s _).trans (c.up (by decide))
  exact QuietBrackets.small l.alpha (h.bracket l (pow_pos mp _) z)
    ((c.moves_le.trans lo).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    (c.spin.trans lo) start (c.fast s mp) (c.burn s) y

theorem Ground.next (h : Ground c S D n R₀ σ U V₀)
    (ne : σ a ≠ 1) (s : a ∈ R₀^c.z) :
    ∃ b ∈ (ball R₀ a (moves c.t))^(c.p^3), σ b ≠ 1 ∧
      Handles V₀ (ball R₀ a (moves c.t)) b (scale c.t 2500000) (cut c)
        (QuietBrackets.rate c.q) (c.p^3) :=
  h.smaller (h.short ne s) le_rfl (c.small.trans c.lower) (h.tensor _ (h.short ne s))

theorem Ground.quiet (h : Ground c S D n R₀ σ U V₀)
    (ne : σ a ≠ 1) (s : a ∈ R₀^c.z) :
    ∃ b ∈ (ball R₀ a (moves c.t))^(c.m^3), σ b ≠ 1 ∧
      Handles U (ball R₀ a (moves c.t)) b (scale c.t 2999900) (cut c)
        (QuietBrackets.rate c.q) (c.m^3) :=
  h.smaller (h.short ne s) (c.small.trans c.lower) le_rfl (h.test _ (h.short ne s))
end Growth.OrbitWindow
end

/- Growth project. Power and logarithm budgets for the common space.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.NumericalWindow
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales OrderSum
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t a b x y : ℝ} {n j D : ℕ}
def z (t : ℝ) := ⌈exp (scale t 1000000 / 10^12)⌉₊
def rounds (t : ℝ) := ⌈scale t 250⌉₊
def depth (t : ℝ) := ⌈10000000*t⌉₊

theorem zp (t : ℝ) : 0 < z t := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem ht (p : 10^90 ≤ t) : 1000000000000 ≤ t := by linarith only [p]

theorem positive (p : 1000000000000 ≤ t) : 0 < t := by linarith only [p]

theorem large (p : 10^90 ≤ t) (h : 1 ≤ a) : 10^90 ≤ scale t a := by
  have s : 0 < t := positive (ht p)
  exact p.trans ((le_mul_of_one_le_left s.le h).trans
    (by unfold scale;linarith only [Real.add_one_le_exp (a*t)]))

theorem more (p : 10^90 ≤ t) (h : x ≤ 10^90) (r : a+1 ≤ b) :
    x*scale t a ≤ scale t b := by
  have v := scale_mono (positive (ht p)).le r
  rw [scale_add] at v
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (h.trans (large p le_rfl)) (scale_pos ..).le).trans v

theorem log_range (p : 10^90 ≤ t) :
    scale t 1000000/10^12 ≤ log (z t) ∧ log (z t) ≤ 2*scale t 1000000/10^12 := by
  let y := scale t 1000000 / 10^12
  have a : 1 ≤ y := by unfold y;linarith only [large p (by norm_num : (1:ℝ) ≤ 1000000)]
  have b : exp y ≤ (z t:ℝ) := Nat.le_ceil _
  have d : (z t:ℝ) < exp y+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have u : 2 ≤ exp y := by linarith only [Real.add_one_le_exp y,a]
  have v : (z t:ℝ) ≤ exp (y+y) := by rw [Real.exp_add];nlinarith only [u,d]
  exact ⟨(Real.le_log_iff_exp_le (Nat.cast_pos.mpr (zp t))).mpr b,
    ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr (zp t))).mpr v).trans (by unfold y;linarith)⟩

theorem crush (p : 10^90 ≤ t) (j₀ : (j:ℝ) ≤ scale t b)
    (low : 0 ≤ a) (r : a+b+1 ≤ 1000000) : stepCount t a^j ≤ z t := by
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_pow,
    ←log_le_log_iff (pow_pos (Nat.cast_pos.mpr (pos ..)) _) (Nat.cast_pos.mpr (zp _)),Real.log_pow]
  have h := log_le_log (Nat.cast_pos.mpr (pos ..)) (hi (ht p) low)
  rw [Real.log_exp] at h
  refine le_trans ?_ (log_range p).1
  refine (mul_le_mul j₀ h (Real.log_natCast_nonneg _) (scale_pos ..).le).trans ?_
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ = (2*10^12)*scale t (a+b) := by rw [scale_add];ring
    _ ≤ _ := more p (by norm_num) r
end Growth.NumericalWindow
end
@[expose] public noncomputable section
namespace Growth.NumericalWindow
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales OrderSum
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t a b x y : ℝ} {n j D : ℕ}
theorem steps (p : 10^90 ≤ t) :
    8^depth t ≤ stepCount t 840000 ∧
      QuietBrackets.rate (depth t) ≤ ((z t:ℝ)^100)⁻¹ := by
  have h := ht p
  have s : 0 < t := positive h
  have a : 10000000*t ≤ (depth t:ℝ) := Nat.le_ceil _
  have u : (depth t:ℝ) < 10000000*t+1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · have e : (8:ℝ)^depth t ≤ scale t 40000000 := by
      rw [scale,←Real.log_le_iff_le_exp (by positivity),Real.log_pow]
      have v := mul_le_mul_of_nonneg_left unit_log_two (Nat.cast_nonneg (α:=ℝ) (depth t))
      rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow,Nat.cast_ofNat]
      linarith only [v,u,h]
    exact_mod_cast e.trans (bound h (by norm_num : (2:ℝ) ≤ 840000) (by norm_num))
  have q : scale t 1000000 ≤ (2:ℝ)^depth t := by
    rw [scale,←Real.le_log_iff_exp_le (by positivity),Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left half_log_two
      (Nat.cast_nonneg (α:=ℝ) (depth t)),a,s]
  have pos₀ : (0:ℝ) < z t := Nat.cast_pos.mpr (zp _)
  have d : (z t:ℝ)^100 ≤ 2^(2^depth t) := by
    rw [←log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [(log_range p).2,q,scale_pos t 1000000,
      mul_le_mul_of_nonneg_left half_log_two (by positivity : (0:ℝ) ≤ 2^depth t)]
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans (inv_anti₀ (by positivity) d)
end Growth.NumericalWindow
end
@[expose] public noncomputable section
namespace Growth.NumericalWindow
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales OrderSum
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t a b x y : ℝ} {n j D : ℕ}
theorem tall (p : 10^90 ≤ t) :
    ((10^10*(rounds t+2):ℕ):ℝ) ≤ scale t 300 := by
  have h : (rounds t:ℝ) ≤ scale t (250+1) := ImagePrices.round (ht p) (by norm_num)
  push_cast
  linarith only [h,one_scale (positive (ht p)).le (by norm_num : (0:ℝ) ≤ 250+1),
    more p (by norm_num : (3*10^10:ℝ) ≤ 10^90) (by norm_num : (250:ℝ)+1+1 ≤ 300)]

theorem many (p : 10^90 ≤ t) : scale t 3000001 < rounds t * scale t 2999800 := by
  have h : scale t 3000001 < scale t (250+2999800) := by
    unfold scale
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by norm_num) (positive (ht p)))
  rw [scale_add] at h
  exact h.trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (scale_pos ..).le)

structure Sized (c : Window) : Prop where
  high : 10^90 ≤ c.t
  base : c.z = z c.t
  small : c.p = stepCount c.t 840000
  medium : c.B = stepCount c.t 999600
  wide : c.m = stepCount c.t 999980

theorem make (p : 10^90 ≤ t) : ∃ c : Window, c.t = t ∧ Sized c := by
  have h := ht p
  have v : 10^15 ≤ stepCount t 999600 := by
    have r := (large p (le_refl _)).trans (bound h
      (by norm_num : (2:ℝ) ≤ 999600) (by norm_num))
    exact_mod_cast (show (10:ℝ)^15 ≤ (stepCount t 999600:ℝ) by linarith only [r])
  have m : moves t ≤ stepCount t 840000 :=
    Nat.ceil_le.mpr (bound h (by norm_num) (by norm_num))
  have j : 16 ≤ stepCount t 840000 :=
    le_trans (by decide) (huge h (by norm_num))
  have s : stepCount t 999980^100 ≤ z t :=
    crush p (b:=2) (by push_cast;linarith only [large p (by norm_num : (1:ℝ) ≤ 2)])
      (by norm_num) (by norm_num)
  have r : 100*(rounds t+2) ≤ stepCount t 999600 :=
    (Nat.mul_le_mul_right _ (by decide : 100 ≤ 10^10)).trans (Nat.cast_le (α:=ℝ) |>.mp
      ((tall p).trans (bound h (by norm_num) (by norm_num))))
  let c : Window := ⟨t,z t,stepCount t 999600,stepCount t 840000,stepCount t 999980,depth t,
    rounds t,h,v,m,j,(steps p).1,(steps p).2,power h (by norm_num) (by norm_num) _ (by decide),
    order h (by norm_num),s,many p,r,crush p (tall p) (by norm_num) (by norm_num),
    order h (by norm_num),JoinedAlphabet.slack_small h,
    (enlarge h (by norm_num) (by norm_num)).le⟩
  exact ⟨c,rfl,p,rfl,rfl,rfl,rfl⟩
end Growth.NumericalWindow
end
@[expose] public noncomputable section
namespace Growth.NumericalWindow
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales OrderSum
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
set_option maxHeartbeats 880000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t a b x y : ℝ} {n j D : ℕ}
theorem Sized.log_z (p : Sized c) : scale c.t (9999999/10) ≤ log c.z ∧
    log c.z ≤ 2*scale c.t 1000000/10^12 := by
  rw [p.base]
  have e := log_range p.high
  refine ⟨le_trans ?_ e.1,e.2⟩
  have y : (10:ℝ)^12 ≤ scale c.t (1/10) := by
    unfold scale
    linarith only [Real.add_one_le_exp (1/10*c.t),p.high]
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_left y (scale_pos ..).le).trans
    (by rw [←scale_add];exact (scale_mono (positive c.time).le (by norm_num)))

theorem log_count (t a : ℝ) : scale t a ≤ log (stepCount t a) :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (pos ..))).mpr (lo ..)

theorem Sized.log_m (p : Sized c) : scale c.t 999980 ≤ log c.m := by rw [p.wide];exact log_count ..
theorem Sized.log_p (p : Sized c) : scale c.t 840000 ≤ log c.p := by rw [p.small];exact log_count ..

theorem Sized.age (p : Sized c) (h : c.p ≤ n) : scale c.t 1000000 ≤ (log n)^2 := by
  have a : 0 < c.p := by have := c.start;omega
  refine le_trans ?_ (pow_le_pow_left₀ (scale_pos ..).le
    (p.log_p.trans (log_le_log (Nat.cast_pos.mpr a) (Nat.cast_le.mpr h))) 2)
  rw [scale_mul]
  exact scale_mono (positive c.time).le (by norm_num)

theorem Sized.room (p : Sized c) (g : scale c.t 1000000 ≤ 1000000001*log n)
    (b : 0 < n) : c.z^400 ≤ n := by
  rw [←Nat.cast_le (α:=ℝ),Nat.cast_pow,
    ←log_le_log_iff (pow_pos c.pos _) (Nat.cast_pos.mpr b),Real.log_pow,Nat.cast_ofNat]
  linarith only [p.log_z.2,g,scale_pos c.t 1000000]

theorem reserve (c : Window) (u : c.z^400 ≤ n) : Reserve (c.z^220) n c.t := by
  have big := c.top
  have a := c.active
  have h : 4*c.z^220+2*(c.z^220*moves c.t) ≤ c.z^222 := by
    rw [show 4*c.z^220+2*(c.z^220*moves c.t) = c.z^220*(4+2*moves c.t) by ring,
      show 222=220+2 by decide,pow_add]
    exact Nat.mul_le_mul_left _ (by nlinarith only [a,big])
  have y : moves c.t+3 ≤ c.z^2 := by nlinarith only [a,big]
  exact (Nat.mul_le_mul h y).trans (by rw [←pow_add];exact (c.up (by decide)).trans u)
end Growth.NumericalWindow
end

/- Growth project. Short conjugates in noncommuting normal closures.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ShortNormal
open Subgroup
open scoped Classical

variable {Γ G : Type*} [Group Γ] [Group G]
    {A : ℕ → Set Γ} {π : Γ →* G} {m n t L : ℕ} {x y : Γ}
def turn (u x : Γ) := u*x*u⁻¹

def bracket (x y : Γ) := (y*x)⁻¹*(x*y)

def seed (A : ℕ → Set Γ) (π : Γ →* G) (t : ℕ) (x : Γ) : Set G :=
  {g | ∃ u ∈ A t, π (turn u x) = g}

def span (A : ℕ → Set Γ) (π : Γ →* G) (t : ℕ) (x : Γ) : Subgroup G :=
  Subgroup.closure (seed A π t x)

def Active (A : ℕ → Set Γ) (π : Γ →* G) (L t : ℕ) : Prop :=
  ∀ x ∈ A L, π x ≠ 1 → ∀ y ∈ A L, π y ≠ 1 →
    ¬ span A π t x ≤ Subgroup.centralizer (span A π t y : Set G)

structure Words (A : ℕ → Set Γ) : Prop where
  one : ∀ n, (1 : Γ) ∈ A n
  inv : ∀ {n x}, x ∈ A n → x⁻¹ ∈ A n
  mul : ∀ {n m x y}, x ∈ A n → y ∈ A m → x*y ∈ A (n+m)

theorem mono (w : Words A) (i : n ≤ m) (p : x ∈ A n) : x ∈ A m := by
  have a := w.mul p (w.one (m-n))
  rwa [mul_one,Nat.add_sub_of_le i] at a

theorem pair (p : Active A π L t) (a : x ∈ A L) (b : π x ≠ 1)
    (c : y ∈ A L) (d : π y ≠ 1) :
    ∃ u ∈ A t, ∃ v ∈ A t, π (bracket (turn u x) (turn v y)) ≠ 1 := by
  by_contra! bad
  apply p _ a b _ c d
  unfold span
  rw [centralizer_closure,closure_le]
  rintro z ⟨u,hu,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro k ⟨v,hv,rfl⟩
  have e := bad u hu v hv
  rw [bracket,map_mul,map_inv,inv_mul_eq_one,map_mul,map_mul] at e
  exact e
end Growth.ShortNormal
end
@[expose] public noncomputable section
namespace Growth.ShortNormal
open Subgroup
open scoped Classical

variable {Γ G : Type*} [Group Γ] [Group G]
    {A : ℕ → Set Γ} {π : Γ →* G} {m n t L : ℕ} {x y : Γ}
theorem length (w : Words A) (i : 2*t ≤ n) (a : x ∈ A n) (b : y ∈ A n)
    {u v : Γ} (c : u ∈ A t) (d : v ∈ A t) :
    bracket (turn u x) (turn v y) ∈ A (8*n) := by
  have l := w.mul (w.mul c a) (w.inv c)
  have r := w.mul (w.mul d b) (w.inv d)
  exact mono w (by omega) (w.mul (w.inv (w.mul r l)) (w.mul l r))

theorem work (w : Words A) (p : Active A π L t)
    (i : 2*t ≤ n) (j : n ≤ L) (a : x ∈ A n) (b : π x ≠ 1)
    (c : y ∈ A n) (d : π y ≠ 1) :
    ∃ u v, bracket (turn u x) (turn v y) ∈ A (8*n) ∧
         π (bracket (turn u x) (turn v y)) ≠ 1 := by
  obtain ⟨u,hu,v,hv,e⟩ := pair p (mono w j a) b (mono w j c) d
  exact ⟨u,v,length w i a c hu hv,e⟩
end Growth.ShortNormal
end

/- Growth project. A faithful member of a family of local tests.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.JointDetector
open ShortNormal Finset
set_option maxHeartbeats 320000
open scoped Classical

variable {Γ G : Type*} [Group Γ] [Group G]
    {A : ℕ → Set Γ} {π : Γ →* G} {m n t L : ℕ} {x y : Γ}
variable {ι : Type*} {d : ι → Γ → ℝ} {I J : Finset ι} {r : ℕ}
structure Angles (d : ι → Γ → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ d i x
  bound : ∀ i x, d i x ≤ 2
  comm : ∀ i u v x y, d i (bracket (turn u x) (turn v y)) ≤ 2*d i x*d i y

def Miss (A : ℕ → Set Γ) (π : Γ →* G) (d : ι → Γ → ℝ)
    (n : ℕ) (I : Finset ι) : Prop :=
  ∃ x ∈ A n, π x ≠ 1 ∧ ∀ i ∈ I, d i x ≤ 1/100

theorem step (w : Words A) (p : Active A π L t) (a : Angles d)
    (lo : 2*t ≤ n) (hi : 64*n ≤ L) (ex : Miss A π d n I) (ey : Miss A π d n J) :
    Miss A π d (64*n) (I ∪ J) := by
  obtain ⟨x,hx,px,sx⟩ := ex
  obtain ⟨y,hy,py,sy⟩ := ey
  obtain ⟨u,v,k,q⟩ := work w p lo (by omega) hx px hy py
  let z := bracket (turn u x) (turn v y)
  have sm (i) (hi : i ∈ I ∪ J) : d i z ≤ 4/100 := by
    apply (a.comm i u v x y).trans
    rcases mem_union.mp hi with ix|iy
    · nlinarith [a.bound i y,sx _ ix,a.nonneg i x]
    · nlinarith [a.bound i x,sy _ iy,a.nonneg i y]
  obtain ⟨b,c,l,r⟩ := work w p (by omega) (by omega) k q k q
  refine ⟨_,ShortNormal.mono w (by omega) l,r,?_⟩
  intro i hi
  apply (a.comm i b c z z).trans
  nlinarith [a.nonneg i z,sm i hi]
end Growth.JointDetector
end
@[expose] public noncomputable section
namespace Growth.JointDetector
open ShortNormal Finset
set_option maxHeartbeats 320000
open scoped Classical

variable {Γ G : Type*} [Group Γ] [Group G]
    {A : ℕ → Set Γ} {π : Γ →* G} {m n t L : ℕ} {x y : Γ}
variable {ι : Type*} {d : ι → Γ → ℝ} {I J : Finset ι} {r : ℕ}
theorem all_miss (w : Words A) (p : Active A π L t) (a : Angles d)
    (lo : 2*t ≤ n) (hi : 64^r*n ≤ L) (sz : I.card ≤ 2^r) (nonempty : I.Nonempty)
    (miss : ∀ i ∈ I, Miss A π d n {i}) : Miss A π d (64^r*n) I := by
  induction r generalizing I with
  | zero =>
    obtain ⟨i,hi⟩ := nonempty
    have e : I = {i} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (by simpa using sz) |>.symm
    simpa [e] using miss i hi
  | succ r ih =>
    rw [pow_succ',mul_assoc] at hi ⊢
    have old : 64^r*n ≤ L := by omega
    by_cases sm : I.card ≤ 2^r
    · obtain ⟨z,hz,q,s⟩ := ih old sm nonempty miss
      exact ⟨z,ShortNormal.mono w (by omega) hz,q,s⟩
    obtain ⟨J,sub,eq⟩ := exists_subset_card_eq (le_of_not_ge sm)
    have jc : J.Nonempty := card_pos.mp (by rw [eq];positivity)
    have kc : (I \ J).card = I.card - 2^r := by rw [card_sdiff_of_subset sub,eq]
    have k : (I \ J).Nonempty := card_pos.mp (by omega)
    rw [pow_succ'] at sz
    have jx := ih old eq.le jc (fun i hi => miss _ (sub hi))
    have ky := ih old (by rw [kc]; omega) k (fun i hi => miss _ (mem_sdiff.mp hi).1)
    have z := step w p a (show 2*t ≤ 64^r*n from
      lo.trans (Nat.le_mul_of_pos_left _ (by positivity))) hi jx ky
    rwa [union_sdiff_of_subset sub] at z
end Growth.JointDetector
end
@[expose] public noncomputable section
namespace Growth.JointDetector
open ShortNormal Finset
set_option maxHeartbeats 320000
open scoped Classical

variable {Γ G : Type*} [Group Γ] [Group G]
    {A : ℕ → Set Γ} {π : Γ →* G} {m n t L : ℕ} {x y : Γ}
variable {ι : Type*} {d : ι → Γ → ℝ} {I J : Finset ι} {r : ℕ}
theorem one_block (w : Words A) (p : Active A π L t) (a : Angles d)
    (lo : 2*t ≤ n) (hi : 64^r*n ≤ L) (sz : I.card ≤ 2^r) (ne : I.Nonempty)
    (joint : ∀ x ∈ A L, (∀ i ∈ I, d i x ≤ 1/100) → π x = 1) :
    ∃ i ∈ I, ∀ x ∈ A n, d i x ≤ 1/100 → π x = 1 := by
  by_contra! bad
  have miss (i) (h : i ∈ I) : Miss A π d n {i} := by
    obtain ⟨x,hx,s,z⟩ := bad i h
    exact ⟨x,hx,z,by simpa using s⟩
  obtain ⟨x,hx,z,s⟩ := all_miss w p a lo hi sz ne miss
  exact z (joint _ (ShortNormal.mono w hi hx) s)
end Growth.JointDetector
end

/- Growth project. Operator norm and returns on one summand.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.RingDetector
open JointDetector
open ShortNormal Finset
set_option maxHeartbeats 320000
open scoped Classical

variable {Γ G : Type*} [Group Γ] [Group G]
    {A : ℕ → Set Γ} {π : Γ →* G} {m n t L : ℕ} {x y : Γ}
variable {ι : Type*} {d : ι → Γ → ℝ} {I J : Finset ι} {r : ℕ}
variable {R : Type*} [NormedRing R] {ρ : Γ →* R}
theorem sandwich (p : ∀ a, ‖ρ a‖ ≤ 1) (u v : Γ) (T : R) :
    ‖ρ u * T * ρ v‖ ≤ ‖T‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (p v)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (p u))

theorem conjugate (p : ∀ a, ‖ρ a‖ ≤ 1) (u x : Γ) :
    ‖ρ (turn u x)-1‖ ≤ ‖ρ x-1‖ := by
  have a := sandwich p u u⁻¹ (ρ x-1)
  rwa [mul_sub,sub_mul,mul_one,← map_mul,← map_mul,← map_mul,mul_inv_cancel,map_one] at a

theorem compare (p : ∀ a, ‖ρ a‖ ≤ 1) (x y : Γ) :
    ‖ρ (bracket x y)-1‖ ≤ ‖ρ x * ρ y - ρ y * ρ x‖ := by
  have e : ρ (bracket x y)-1 = ρ ((y*x)⁻¹) * (ρ x * ρ y - ρ y * ρ x) := by
    rw [mul_sub,← map_mul,← map_mul,← map_mul,← map_mul,inv_mul_cancel,map_one]
    rfl
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (p _))

theorem basic (p : ∀ a, ‖ρ a‖ ≤ 1) (x y : Γ) :
    ‖ρ (bracket x y)-1‖ ≤ 2*‖ρ x-1‖*‖ρ y-1‖ := by
  have e : ρ x * ρ y - ρ y * ρ x =
      (ρ x-1)*(ρ y-1) - (ρ y-1)*(ρ x-1) := by
    simp only [mul_sub,sub_mul,mul_one,one_mul]
    abel
  apply (compare p x y).trans
  rw [e]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  exact le_of_eq (by ring)
end Growth.RingDetector
end
@[expose] public noncomputable section
namespace Growth.RingDetector
open JointDetector
open ShortNormal Finset
set_option maxHeartbeats 320000
open scoped Classical

variable {Γ G : Type*} [Group Γ] [Group G]
    {A : ℕ → Set Γ} {π : Γ →* G} {m n t L : ℕ} {x y : Γ}
variable {ι : Type*} {d : ι → Γ → ℝ} {I J : Finset ι} {r : ℕ}
variable {R : Type*} [NormedRing R] {ρ : Γ →* R}
theorem angles {B : ι → Type*} [∀ i, NormedRing (B i)]
    (f : ∀ i, Γ →* B i) (p : ∀ i a, ‖f i a‖ ≤ 1) :
    Angles (fun i x => ‖f i x-1‖) := by
  refine ⟨fun i x => norm_nonneg _,?_,?_⟩
  · intro i x
    refine (norm_sub_le _ _).trans ?_
    have t : ‖(1:B i)‖ ≤ 1 := by simpa using p i 1
    linarith [p i x]
  · intro i u v x y
    apply (basic (p i) _ _).trans
    have l := conjugate (p i) u x
    have r := conjugate (p i) v y
    exact mul_le_mul (mul_le_mul_of_nonneg_left l (by positivity)) r
      (norm_nonneg _) (by positivity)

theorem choose {B : ι → Type*} [∀ i, NormedRing (B i)]
    (w : Words A) (p : Active A π L t)
    (lo : 2*t ≤ n) (hi : 64^r*n ≤ L) (sz : I.card ≤ 2^r) (ne : I.Nonempty)
    (f : ∀ i, Γ →* B i) (norm : ∀ i a, ‖f i a‖ ≤ 1)
    (joint : ∀ x ∈ A L, (∀ i ∈ I, ‖f i x-1‖ ≤ 1/100) → π x = 1) :
    ∃ i ∈ I, ∀ x ∈ A n, ‖f i x-1‖ ≤ 1/100 → π x = 1 :=
  one_block w p (angles f norm) lo hi sz ne joint
end Growth.RingDetector
end
@[expose] public noncomputable section
namespace Growth.RingDetector
open JointDetector
open ShortNormal Finset
set_option maxHeartbeats 320000
open scoped Classical

variable {Γ G : Type*} [Group Γ] [Group G]
    {A : ℕ → Set Γ} {π : Γ →* G} {m n t L : ℕ} {x y : Γ}
variable {ι : Type*} {d : ι → Γ → ℝ} {I J : Finset ι} {r : ℕ}
variable {R : Type*} [NormedRing R] {ρ : Γ →* R}
theorem commuting (p : ∀ a, ‖ρ a‖ ≤ 1) {C : R} {δ : ℝ}
    (near : ‖ρ x-C‖ ≤ δ) (central : C * ρ y = ρ y * C) :
    ‖ρ (bracket x y)-1‖ ≤ 2*δ := by
  apply (compare p x y).trans
  have e : ρ x * ρ y - ρ y * ρ x = (ρ x-C)*ρ y - ρ y*(ρ x-C) := by
    rw [sub_mul,mul_sub,central,sub_sub_sub_cancel_right]
  rw [e,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (p _)).trans near))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (p _)).trans near)))

theorem relation (w : Words A) (p : Active A π L t) (norm : ∀ a, ‖ρ a‖ ≤ 1)
    (test : ∀ a ∈ A n, ‖ρ a-1‖ ≤ 1/100 → π a = 1)
    (hx : x ∈ A m) (j : m ≤ L) (small : 2*(m+t) ≤ n)
    {C : R} (near : ‖ρ x-C‖ ≤ 1/200)
    (central : ∀ y ∈ A t, C * ρ y = ρ y * C) : π x = 1 := by
  by_contra b
  have act (u) (hu : u ∈ A t) : π (turn u x) = π x := by
    have k := w.mul (w.inv (w.mul hu hx)) (w.mul hx hu)
    have y := test (bracket x u) (ShortNormal.mono w (by omega) k)
      ((commuting norm near (central u hu)).trans (by norm_num))
    simp only [bracket,map_mul π,map_inv π,inv_mul_eq_one] at y
    rw [turn,map_mul,map_inv,map_mul,y,mul_assoc,mul_inv_cancel,mul_one]
  have a := ShortNormal.mono w j hx
  obtain ⟨u,hu,v,hv,z⟩ := pair p a b a b
  exact z (by rw [bracket,map_mul,map_inv,map_mul,map_mul,act u hu,act v hv,inv_mul_cancel])
end Growth.RingDetector
end

/- Growth project. Combining the tests by balanced commutators and improving all the errors together.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SingleWitness
open ShortNormal JointDetector Finset
open scoped Classical
set_option maxHeartbeats 580000
variable {Γ G I : Type} [Group Γ] [Group G] {π : Γ →* G}
    {A : ℕ → Set Γ} {s m n t L r q : ℕ} {d : I → Γ → ℝ}
    {F : Finset I} {x y : Γ}
theorem burn (w : Words A) (p : Active A π L t) (a : Angles d)
    (lo : 2*t ≤ s) (hi : 8^q*s ≤ L) (ex : Miss A π d s F) :
    ∃ x ∈ A (8^q*s), π x ≠ 1 ∧ ∀ i ∈ F, 2*d i x ≤ ((2:ℝ)^(2^q))⁻¹ := by
  induction q with
  | zero =>
    obtain ⟨x,hx,nx,ux⟩ := ex
    rw [pow_zero,one_mul,pow_zero,pow_one]
    exact ⟨x,hx,nx,fun i hi => by linarith only [ux i hi]⟩
  | succ q ih =>
    rw [pow_succ',mul_assoc] at hi ⊢
    have h : 8^q*s ≤ L := by omega
    obtain ⟨x,hx,nx,u⟩ := ih h
    obtain ⟨g,k,member,ne⟩ := work w p
      (lo.trans (Nat.le_mul_of_pos_left s (by positivity))) h hx nx hx nx
    refine ⟨_,member,ne,fun i hi => ?_⟩
    have c := pow_le_pow_left₀ (mul_nonneg (by norm_num) (a.nonneg i x)) (u _ hi) 2
    rw [inv_pow,← pow_mul,← pow_succ] at c
    linarith only [c,a.comm i g k x x]

theorem tight (mp : 0 < m) (hi : m^4 ≤ 2^(2^q)) (z : ℝ)
    (b : 2*z ≤ ((2:ℝ)^(2^q))⁻¹) : z ≤ ((m:ℝ)^4)⁻¹ := by
  have a : (m:ℝ)^4 ≤ 2^(2^q) := by exact_mod_cast hi
  linarith only [b,(inv_le_inv₀ (by positivity) (by positivity)).mpr a,
    (show 0 ≤ ((m:ℝ)^4)⁻¹ by positivity)]
end Growth.SingleWitness
end
@[expose] public noncomputable section
namespace Growth.SingleWitness
open ShortNormal JointDetector Finset
open scoped Classical
set_option maxHeartbeats 580000
variable {Γ G I : Type} [Group Γ] [Group G] {π : Γ →* G}
    {A : ℕ → Set Γ} {s m n t L r q : ℕ} {d : I → Γ → ℝ}
    {F : Finset I} {x y : Γ}
structure Cost (m t r : ℕ) : Prop where
  pos : 0 < m
  low : 2*t ≤ m
  time : (2^r)^9 ≤ m
  fine : m^4 ≤ 2^(2^r)

theorem length (h : Cost m t r) : 8^r*(64^r*m) ≤ m^2 := by
  rw [← mul_assoc,← mul_pow,show 8*64=2^9 by decide,← pow_mul,mul_comm 9,pow_mul,sq]
  exact Nat.mul_le_mul_right _ h.time

theorem common (w : Words A) (p : Active A π (m^2) t) (a : Angles d)
    (h : Cost m t r) (sz : F.card ≤ 2^r) (nonempty : F.Nonempty)
    (miss : ∀ i ∈ F, ∃ x ∈ A m, π x ≠ 1 ∧ d i x ≤ 1/100) :
    ∃ x ∈ A (m^2), π x ≠ 1 ∧ ∀ i ∈ F, d i x ≤ ((m:ℝ)^4)⁻¹ := by
  have inc : 64^r*m ≤ m^2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (length h)
  have ex : Miss A π d (64^r*m) F := by
    refine all_miss w p a h.low inc sz nonempty ?_
    intro i hi
    obtain ⟨x,u,v,b⟩ := miss i hi
    exact ⟨x,u,v,fun j hj => (mem_singleton.mp hj).symm ▸ b⟩
  obtain ⟨x,hx,nx,d⟩ := burn w p a
    (h.low.trans (Nat.le_mul_of_pos_left _ (by positivity))) (length h) ex
  exact ⟨x,ShortNormal.mono w (length h) hx,nx,fun i hi => tight h.pos h.fine _ (d i hi)⟩

theorem product [Fintype I] [Nonempty I]
    {B : I → Type} [∀ i, NormedRing (B i)] (ρ : ∀ i, Γ →* B i)
    (norm : ∀ i x, ‖ρ i x‖ ≤ 1)
    (w : Words A) (p : Active A π (m^2) t) (h : Cost m t r) (sz : Fintype.card I ≤ 2^r)
    (miss : ∀ i, ∃ x ∈ A m, π x ≠ 1 ∧ ‖ρ i x-1‖ ≤ 1/100) :
    ∃ x ∈ A (m^2), π x ≠ 1 ∧ ∀ i, ‖ρ i x-1‖ ≤ ((m:ℝ)^4)⁻¹ := by
  obtain ⟨x,hx,nx,u⟩ := common w p (RingDetector.angles ρ norm) h
    (F := univ) (by simpa using sz) univ_nonempty (fun i _ => miss i)
  exact ⟨x,hx,nx,fun i => u i (mem_univ _)⟩
end Growth.SingleWitness
end
