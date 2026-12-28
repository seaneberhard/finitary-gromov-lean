/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGateAttach
public import PowerGap.FrontPairEvade

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! Run the earlier splitting argument inside a smaller block, including a block of dimension zero. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0}

theorem lower_panel (miss : ¬ Hit a q h p t₀ A) (big : 80000 ≤ p)
    (cap : ∀ i, i*r < n → 2*a.δ i ≤ a.τ i ∧ a.τ i ≤ σ)
    (sm : r ≤ q) (d : finrank ℝ E ≤ n) (all : s ⊆ t₀) (ne : s.Nonempty)
    (tr : Tracks s A B L R (a.δ 0)) :
    ∃ v, Shrink s v (2^(3*finrank ℝ E*h)) ∧ Panel v B q r h p (2*σ) := by
  have pos : 0 ≤ σ := by
    obtain ⟨u,w⟩ := cap 0 (by rw [zero_mul]; exact a.np)
    linarith only [a.initial,u,w]
  by_cases lo : r ≤ finrank ℝ E
  · have obs : Obstruction a t₀ A 0 s B :=
      ⟨all,ne,lo,by simpa only [zero_mul,add_zero] using d,L,R,tr⟩
    have k := (charge_all miss big cap (le_refl _) obs).raise
      (by linarith only [a.initial] : 2*(σ-a.δ 0) ≤ 2*σ)
    obtain ⟨v,u,w⟩ := k
    exact ⟨v,raise_cost u (Nat.mul_le_mul_right h (Nat.sub_le _ _)),w.panel⟩
  exact ⟨s,stay ne _,Panel.single big (by omega) (by positivity)⟩

end

/-! The upper splitting tree pays once for each lower tree. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g Q e : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0} {c₁ : Schedule Q 1 z 0}

structure Tiers (a : Schedule n 1 r 0) (c₁ : Schedule Q 1 z 0) (q e p : ℕ) (σ : ℝ) : Prop where
  big : 80000 ≤ p
  tiny : σ ≤ ((p:ℝ)^24)⁻¹
  high : z ≤ r
  low : z ≤ q
  large : r ≤ Q
  part : 2*e ≤ z
  pos : 0 < e
  lower : ∀ i, i*z < Q → 2*c₁.δ i ≤ c₁.τ i ∧ c₁.τ i ≤ σ/4
  upper : ∀ i, i*r < n → 2*a.δ i ≤ a.τ i ∧ a.τ i ≤ σ/4 ∧ 2*a.τ i ≤ c₁.δ 0

def toll (d r h : ℕ) := (6*d-r)*h

theorem toll_cover (d : r ≤ n) (s : i ≤ n) :
    r*h + 3*i*h ≤ toll n r h := by
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem toll_fork {d u : ℕ} (b : r ≤ d) (c : r ≤ u) :
    r*h + toll d r h + toll u r h = toll (d+u) r h := by
  unfold toll
  rw [← add_mul,← add_mul,show r+(6*d-r)+(6*u-r)=6*(d+u)-r by omega]

def TwinCheap (s : Finset I) (B : I → Rot E) (q r e h p : ℕ) (η : ℝ) :=
  ∃ t, Shrink s t (2^toll (finrank ℝ E) r h) ∧ Gated t B q e h p η

omit [Finite I] [FiniteDimensional ℝ E] in
theorem TwinCheap.raise (v : TwinCheap s B q r e h p δ) (b : δ ≤ η) :
    TwinCheap s B q r e h p η := by
  obtain ⟨t,k,m,Z,f,num,close,small⟩ := v
  exact ⟨t,k,m,Z,f,num,fun i hi => (close i hi).trans b,small⟩

end

/-! If a block has reached the lower dimension range, run the entire lower test on it. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g Q e : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0} {c₁ : Schedule Q 1 z 0}

theorem Tiers.small (g : Tiers a c₁ q e p σ)
    (miss : ¬ Hit c₁ q h p t₀ A)
    (sub : s ⊆ t₀) (ne : s.Nonempty) (d : z ≤ finrank ℝ E) (dim : finrank ℝ E ≤ Q)
    (tr : Tracks s A B L R (c₁.δ 0)) :
    ∃ v, Shrink s v (2^(3*finrank ℝ E*h)) ∧ Gated v B q e h p (2*(σ/4)) := by
  obtain ⟨v,w,k⟩ := lower_panel miss g.big g.lower g.low dim sub ne tr
  have part := g.part
  exact ⟨v,w,(k.controlled d).gated (by omega)⟩

theorem Tiers.stop (g : Tiers a c₁ q e p σ)
    (miss : ¬ Hit c₁ q h p t₀ A)
    (sub : s ⊆ t₀) (ne : s.Nonempty) (d : r ≤ finrank ℝ E) (dim : finrank ℝ E ≤ Q)
    (idx : i*r < n) (tr : Tracks s A B L R (a.δ i)) :
    TwinCheap s B q r e h p σ := by
  obtain ⟨lo,hi,cap⟩ := g.upper i idx
  have pos := (a.range i idx).1
  have lift : Tracks s A B L R (c₁.δ 0) :=
    fun j hj v => (tr _ hj _).trans
      (mul_le_mul_of_nonneg_right (by linarith only [lo,pos,cap]) (norm_nonneg _))
  obtain ⟨v,w,k⟩ := g.small miss sub ne (g.high.trans d) dim lift
  exact TwinCheap.raise ⟨v,raise_cost w ((Nat.le_add_left _ _).trans
    (toll_cover d le_rfl)),k⟩ (by linarith only [lo,hi,pos])

end

end Front
end BGT.Gap.Power.Rotations
