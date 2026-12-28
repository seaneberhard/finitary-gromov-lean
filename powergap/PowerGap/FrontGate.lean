/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCapsJoin
public import PowerGap.FrontQuietScale

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! First record the motion on selected coordinates. Then test words nearly fixing these coordinates. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {P r h b b' d : ℕ} {m : Model E} {f : I → m.Letters} {t : Finset I}
open scoped Classical
variable {J : m.idx → Prop}

def Model.mask (m : Model E) (J : m.idx → Prop) (x : m.Letters) : m.Letters :=
  fun j => if J j then x j else 1

theorem Model.mask_all (x : m.Letters) : m.mask (fun _ => True) x = x := by
  funext j
  simp only [mask,ite_true]

theorem Model.in_mask {j : m.idx} (h : J j) {x y : m.Letters} (d : 0 ≤ δ)
    (w : ud (m.act (m.mask J x)) (m.act (m.mask J y)) ≤ δ) :
    ud (x j) (y j) ≤ δ := by
  have a := (m.metric _ _ _ d).mp w j
  simp only [Model.mask,ite_eq_left h] at a
  exact a

def Gate (s : Finset I) (m : Model E) (f : I → m.Letters) (J : m.idx → Prop)
    (q P b : ℕ) : Prop :=
  (∀ {K : Type} [Finite K] (u : Finset K) (Y : K → m.Letters),
    (∀ i ∈ u, Written s f (P^4) (Y i)) →
    (∀ j, Flag s m f q j → ∀ i ∈ u, ud (Y i j) 1 ≤ ((P:ℝ)^8)⁻¹) →
    price u (fun i => m.act (m.mask J (Y i))) (1/4000) ≤ 2^b) ∧
  (∀ {K : Type} [Finite K] (u : Finset K) (Y : K → m.Letters),
    (∀ i ∈ u, Written s f (P^4) (Y i)) →
    (∀ j, J j → ∀ i ∈ u, ud (Y i j) 1 ≤ ((P:ℝ)^8)⁻¹) →
    price u (fun i => m.act (Y i)) (1/4000) ≤ 2^b)

theorem Gate.sub (v : Gate s m f J q P b) (a : t ⊆ s) : Gate t m f J q P b := by
  constructor
  · intro K _ u Y y w
    exact v.1 u Y (fun i hi => (y i hi).sub a) (fun j h => w j (h.sub a))
  intro K _ u Y y w
  exact v.2 u Y (fun i hi => (y i hi).sub a) w

theorem Capped.gate (v : Capped s m f q P b) :
    Gate s m f (fun _ => True) q P b := by
  constructor
  · intro K _ u Y y w
    simp only [Model.mask_all]
    exact v u Y y w
  intro K _ u Y y w
  exact v u Y y (fun j _ => w j trivial)

end

/-! The two successive bounds are preserved by orthogonal direct sums. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {P r h b b' d : ℕ} {m : Model E} {f : I → m.Letters} {t : Finset I}
open scoped Classical
variable {J : m.idx → Prop}
open Submodule
variable [FiniteDimensional ℝ E] {V : Submodule ℝ E}

theorem Gate.both {a : Model V} {c : Model Vᗮ} {f : I → a.Letters} {g : I → c.Letters}
    {J : a.idx → Prop} {H : c.idx → Prop}
    (left : Gate s a f J q P b) (right : Gate s c g H q P b') :
    Gate s (a.combine c) (fun i => a.union c (f i) (g i)) (Sum.elim J H) q P (b+b') := by
  constructor
  · intro K _ u Y words motion
    have cost₁ := left.1 u (fun i => a.leftPart c (Y i))
      (fun i hi => (words i hi).push (a.leftPart c) rfl (fun _ _ _ => rfl))
      (fun j hj => motion (.inl j) hj)
    have cost₂ := right.1 u (fun i => a.rightPart c (Y i))
      (fun i hi => (words i hi).push (a.rightPart c) rfl (fun _ _ _ => rfl))
      (fun j hj => motion (.inr j) hj)
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul cost₁ cost₂)
    apply joint_cost
    intro i _ j _ e₁ e₂
    exact pair_bound e₁ e₂
  intro K _ u Y words motion
  have cost₁ := left.2 u (fun i => a.leftPart c (Y i))
    (fun i hi => (words i hi).push (a.leftPart c) rfl (fun _ _ _ => rfl))
    (fun j hj => motion (.inl j) hj)
  have cost₂ := right.2 u (fun i => a.rightPart c (Y i))
    (fun i hi => (words i hi).push (a.rightPart c) rfl (fun _ _ _ => rfl))
    (fun j hj => motion (.inr j) hj)
  rw [pow_add]
  refine le_trans ?_ (Nat.mul_le_mul cost₁ cost₂)
  apply joint_cost
  intro i _ j _ e₁ e₂
  exact pair_bound e₁ e₂

end

/-! A conditional count on the complement provides the first test in a refined pair. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
open scoped Classical
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}
    {D : I → Rot P} {T : I → Rot Pᗮ} {r y b : ℕ} {t : Finset I}

def onRight (m : Model Pᗮ) : ((Model.single P).combine m).idx → Prop :=
  Sum.elim (fun _ => False) (fun _ => True)

def joined (D : I → Rot P) (m : Model Pᗮ) (f : I → m.Letters) :
    I → ((Model.single P).combine m).Letters :=
  fun i => (Model.single P).union m (fun _ => D i) (f i)

variable {m : Model Pᗮ} {f : I → m.Letters}

theorem Capped.first_right {K : Type} [Finite K]
    (cap : Capped s m f q p b)
    (u : Finset K) (Y : K → ((Model.single P).combine m).Letters)
    (w : ∀ i ∈ u, Written s (joined D m f) (p^4) (Y i))
    (a : ∀ j, Flag s _ (joined D m f) q j → ∀ i ∈ u, ud (Y i j) 1 ≤ ((p:ℝ)^8)⁻¹) :
    price u (fun i => ((Model.single P).combine m).act
      (((Model.single P).combine m).mask (onRight m) (Y i))) (1/4000) ≤ 2^b := by
  let g := fun i => (Model.single P).rightPart m (Y i)
  have price₂ := cap u g
    (fun i hi => (w i hi).push ((Model.single P).rightPart m) rfl (fun _ _ _ => rfl))
    (fun j hj => a (.inr j) hj)
  obtain ⟨idx,hidx,ok⟩ := realization u (fun i => op (m.act (g i))) (1/4000)
  refine cells.bound ⟨idx,hidx.trans price₂,?_⟩
  intro i hi j hj ne e
  apply (((Model.single P).combine m).metric _ _ _ (by norm_num)).mpr
  rintro (k|k)
  · simp [Model.mask,onRight]
  simp only [Model.mask,ite_eq_left (show onRight m (.inr k) from trivial)]
  exact (m.metric _ _ _ (by norm_num : (0:ℝ) ≤ 1/4000)).mp (ok i hi j hj ne e) k

end

/-! Record the whole pair once its second component moves very little. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
open scoped Classical
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}
    {D : I → Rot P} {T : I → Rot Pᗮ} {r y b : ℕ} {t : Finset I}
variable [DecidableEq (Rot E)]

def RichCorner (s : Finset I) (B : I → Rot E) (P : Submodule ℝ E) (p b : ℕ) : Prop :=
  ∃ V ⊆ (relatives s B)^(p^4), UDSeparated V (1/10000) ∧
    2^b < V.card ∧ ∀ X ∈ V, Quiet P X (((p:ℝ)^7)⁻¹)

variable {m : Model Pᗮ} {f : I → m.Letters}

theorem Capped.pair_gate (cap : Capped s m f q p b)
    (big : 80000 ≤ (p:ℝ)) (tiny : ρ ≤ ((p:ℝ)^24)⁻¹)
    (follow : Approx s B (fun i => ((Model.single P).combine m).act (joined D m f i)) Z ρ)
    (poor : ¬ RichCorner s B P p b) :
    Gate s ((Model.single P).combine m) (joined D m f) (onRight m) q p b := by
  refine ⟨?_,?_⟩
  · intro K _ u Y w a
    exact cap.first_right u Y w a
  intro K _ u Y w a
  let S := ((relatives s B)^(p^4)).filter (fun X => Quiet P X (((p:ℝ)^7)⁻¹))
  obtain ⟨_,gap,slack⟩ := quiet_scale big tiny
  refine net_price (D:=S) ?_ ?_
  · intro i hi
    obtain ⟨X,hx,c⟩ := follow.word (((Model.single P).combine m).act_written (w i hi))
    rw [Nat.cast_pow] at c
    let G := ((Model.single P).combine m).act (Y i)
    have dist : ud G (pair P (Y i (.inl ())) 1) ≤ ((p:ℝ)^8)⁻¹ := by
      let x := Y i (.inl ())
      have first : ‖op x - op x‖ ≤ ((p:ℝ)^8)⁻¹ := by rw [sub_self,norm_zero]; positivity
      let y := (Model.single P).rightPart m (Y i)
      have last : ‖op (m.act y)-op (1 : Rot Pᗮ)‖ ≤ ((p:ℝ)^8)⁻¹ := by
        rw [← map_one m.act]
        exact (m.metric _ _ _ (by positivity)).mpr fun j => a (.inr j) trivial i hi
      exact pair_bound first last
    refine ⟨X,mem_filter.mpr ⟨hx,Y i (.inl ()),?_⟩,c.trans gap⟩
    refine (ud.tri X G _).trans ?_
    rw [ud.symm X]
    exact (add_le_add c dist).trans slack
  intro U h sep
  by_contra! v
  exact poor ⟨U,h.trans (filter_subset _ _),sep,v,fun _ x => (mem_filter.mp (h x)).2⟩

end

end Front
end BGT.Gap.Power.Rotations
