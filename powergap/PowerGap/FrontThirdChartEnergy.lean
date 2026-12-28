/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirdNoFourth

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Third

/-! An explicit coordinate chart on the complement of one input. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

abbrev lone (w : Ω) : ↥({w} : Finset Ω) := ⟨w,by simp⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem lone_eq (j : ↥({tag} : Finset Ω)) : j = lone tag :=
  Subtype.ext (mem_singleton.mp j.property)

def singleCoord (w : Ω) (D₀ : Type) : (↥({w} : Finset Ω) → D₀) ≃ D₀ where
  toFun f := f (lone w)
  invFun d _ := d
  left_inv f := by funext j;exact congrArg f (lone_eq j).symm
  right_inv _ := rfl

def loneChart (w : Ω) (D₀ : Type) : (Ω → D₀) ≃ D₀ × (Vacant {w} → D₀) :=
  (splitSet {w} D₀).trans (Equiv.prodCongr (singleCoord w D₀) (Equiv.refl _))

omit [Fintype Ω] [Fintype D₀] in
theorem lone_chart (f : ↥({tag} : Finset Ω) → D₀) (g : Vacant {tag} → D₀) :
    loneChart tag D₀ ((splitSet {tag} D₀).symm (f,g)) = (f (lone tag),g) := by
  simp only [loneChart,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def Listed (tag : Ω) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (L : (Vacant {tag} → D₀) ≃ A₀) (z : A₀ → E ⊗[ℝ] E) : Prop :=
  ∀ f, u f = mat (z (L ((loneChart tag D₀ f).2))) (b₀ (loneChart tag D₀ f).1)

end

/-! Tracing out all but two slots of a listed tensor gives its four-slot contraction. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

omit [Fintype Ω] [Fintype A₀] in
theorem Listed.coord (h : Listed tag b₀ u L z)
    (f : ↥({tag} : Finset Ω) → D₀) (g : Vacant {tag} → D₀) :
    u ((splitSet {tag} D₀).symm (f,g)) = mat (z (L g)) (b₀ (f (lone tag))) := by
  rw [h _,lone_chart]

theorem Listed.energy (h : Listed tag b₀ u L z) :
    ∑ i, ‖u i‖^2 = ∑ i, ‖z i‖^2 := by
  rw [← (loneChart tag D₀).symm.sum_comp,Fintype.sum_prod_type,sum_comm,← L.sum_comp]
  simp only [h _,Equiv.apply_symm_apply,pair_norm b₀]

abbrev leftSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inl (.inl (lone tag))
abbrev rightSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inl (.inr (lone tag))
abbrev lastSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inr ()

omit [Fintype Ω] [DecidableEq Ω] in
theorem lone_three (tag : Ω) : ThreeIndex (leftSlot tag) (rightSlot tag) (lastSlot tag) := by
  refine ⟨by simp [leftSlot,rightSlot],by simp [leftSlot,lastSlot],
    by simp [rightSlot,lastSlot],?_⟩
  rintro ((i|j)|⟨⟩)
  · rw [lone_eq i];exact Or.inl rfl
  · rw [lone_eq j];exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem Listed.twin (h : Listed tag b₀ u L z) (x : Twin ({tag} : Finset Ω) → D₀) :
    twinRows b₀ {tag} u x =
      doubleRow b₀ z (x (leftSlot tag)) (x (rightSlot tag)) (x (lastSlot tag)) := by
  rw [twinRows,mixedRows_basis,doubleRow,← L.sum_comp]
  simp only [h.coord]
  rfl

end

/-! The partial trace of the squared covariance cannot meet the three marginal bounds. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem twin_support (supp : ∀ j, x j ∈ P) (b₀ : OrthonormalBasis D₀ ℝ E)
    (o : Finset Ω) (f : Twin o → D₀) : twinRows b₀ o x f ∈ P := by
  rw [twinRows,mixedRows_basis]
  exact P.sum_mem fun j _ => P.smul_mem _ (supp _)

theorem Selected.no_listed (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^61687700) (stop : k+37 ≤ t)
    (h : TripleFlat z₁ (3/(finrank ℝ E:ℝ))) (eq : Listed tag b₀ x L₀ z₁)
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t 7300000 < ∑ j, ‖x j‖^2)
    (mass : (∑ j, ‖z₁ j‖^2)^3 ≤ (finrank ℝ E:ℝ)*‖raw z₁‖^2)
    (move : Steady (relatives u B) b₀ x ((testScale t)^20 * tightTime t k η i)) : False := by
  rw [eq.energy] at high
  refine d.no_fourth z cap stop h (lone_three tag) eq.twin
    (twin_support support b₀ {tag}) (enough_mass z.big high mass) ?_
  refine (move.twin en {tag}).relax ?_
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have a := z.test_room.1
  have q : 2 ≤ testScale t := by linarith
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ tp
  refine (mul_le_mul_of_nonneg_right q (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

end

/-! Splitting two inputs into ordered coordinates, and removing one of them from a reduced covariance. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

structure TwoIndex (i j : Ω) : Prop where
  ne : i ≠ j
  all : ∀ k, k = i ∨ k = j

omit [Fintype Ω] in
theorem choose_pair (q : o.card = 2) : ∃ i j : ↥o, TwoIndex i j := by
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp q
  refine ⟨⟨i,by simp⟩,⟨j,by simp⟩,fun e => n (congrArg Subtype.val e),?_⟩
  intro k
  rcases mem_insert.mp k.property with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (mem_singleton.mp h))

variable {i j : Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem TwoIndex.swap (h : TwoIndex i j) : TwoIndex j i :=
  ⟨Ne.symm h.ne,fun k => (h.all k).symm⟩

def TwoIndex.coords (h : TwoIndex i j) (D₀ : Type) : (Ω → D₀) ≃ D₀ × D₀ where
  toFun f := (f i,f j)
  invFun x k := if k = i then x.1 else x.2
  left_inv f := by funext k;rcases h.all k with e|e <;> simp [e,Ne.symm h.ne]
  right_inv x := by simp [Ne.symm h.ne]

abbrev leading (i : Ω) : Twin Ω := .inl (.inl i)

def TwoIndex.rest (h : TwoIndex i j) (D₀ : Type) :
    (Vacant {leading i} → D₀) ≃ ((Ω → D₀) × D₀) × D₀ where
  toFun g :=
    ((fun k => g ⟨.inl (.inr k),by simp [leading]⟩,g ⟨.inr (),by simp [leading]⟩),
      g ⟨leading j,by simp [leading,Ne.symm h.ne]⟩)
  invFun x a := match a.val with
    | .inl (.inl _) => x.2
    | .inl (.inr k) => x.1.1 k
    | .inr _ => x.1.2
  left_inv g := by
    funext a
    rcases a with ⟨((k|k)|⟨⟩),p⟩
    · rcases h.all k with rfl|rfl
      · exact (p (mem_singleton_self _)).elim
      · rfl
    · rfl
    · rfl
  right_inv _ := rfl

end

/-! Flatten the original array along two of its inputs and expand the covariance using its remaining columns. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

def TwoIndex.chart (h : TwoIndex i j) (D₀ : Type) :
    (Ω → D₀) ≃ (D₀ × D₀) × (Vacant o → D₀) :=
  (splitSet o D₀).trans (Equiv.prodCongr (h.coords D₀) (Equiv.refl _))

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.read (h : TwoIndex i j) (x : Ω → D₀) :
    h.chart D₀ x = ((x i,x j),(splitSet o D₀ x).2) := rfl

def TwoIndex.source (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (l : (Vacant o → D₀) × D₀) :=
  pack b₀ fun a => u ((h.chart D₀).symm ((a,l.2),l.1))

def columns (o : Finset Ω) (b₀ : OrthonormalBasis D₀ ℝ E) (u : (Ω → D₀) → E)
    (l : (↥o → D₀) × D₀) (r : Vacant o → D₀) :=
  ⟪u ((splitSet o D₀).symm (l.1,r)),b₀ l.2⟫

def TwoIndex.combo (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (l : ((↥o → D₀) × D₀) × D₀) :=
  ∑ r, columns o b₀ u l.1 r • h.source b₀ u (r,l.2)

theorem TwoIndex.listed (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    Listed (leading i) b₀ (twinRows b₀ o u) (h.rest D₀) (h.combo b₀ u) := by
  intro f
  rw [twinRows,mixedRows_basis,combo,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul,smul_apply,source,pack_at]
  have eq : (h.coords D₀).symm (f (leading i),f (leading j)) =
      fun k => f (leading k) := (h.coords D₀).symm_apply_eq.mpr rfl
  change columns o b₀ u ((fun k => f (.inl (.inr k))),f (.inr ())) r •
      u ((splitSet o D₀).symm ((fun k => f (leading k)),r)) =
    columns o b₀ u ((fun k => f (.inl (.inr k))),f (.inr ())) r •
      u ((splitSet o D₀).symm ((h.coords D₀).symm (f (leading i),f (leading j)),r))
  rw [eq]

end

/-! The source and the weights have exactly the squared norm of the original tensor. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

theorem TwoIndex.source_energy (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ∑ l, ‖h.source b₀ u l‖^2 = ∑ l, ‖u l‖^2 := by
  rw [← (h.chart D₀).symm.sum_comp]
  simp only [Fintype.sum_prod_type,source,pack_norm]
  rw [sum_comm (s:=univ) (f:=fun a : D₀ => fun b : D₀ =>
    ∑ r, ‖u ((h.chart D₀).symm ((a,b),r))‖^2)]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

omit [FiniteDimensional ℝ E] in
theorem columns_energy (o : Finset Ω) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ∑ l, ∑ r, columns o b₀ u l r ^ 2 = ∑ l, ‖u l‖^2 := by
  rw [← (splitSet o D₀).symm.sum_comp]
  simp only [Fintype.sum_prod_type,columns]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => b₀.sum_sq_inner_left _

theorem TwoIndex.mixing (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (en : ∑ l, ‖u l‖^2 ≤ 1) :
    Mixing (h.source b₀ u) (columns o b₀ u) (h.combo b₀ u) :=
  ⟨(h.source_energy b₀ u).le.trans en,(columns_energy o b₀ u).le.trans en,fun _ _ => rfl⟩

end

end Third
end Front
end BGT.Gap.Power.Rotations
