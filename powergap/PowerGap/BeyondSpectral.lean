/- Growth project. Joining copies of a tensor along one coordinate.
   Real arrays with finite index sets. Apache-2.0. -/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Max
public import PowerGap.GramMean

@[expose] public noncomputable section
namespace Growth.Join
open Finset
set_option maxHeartbeats 235000

variable {A B C D E H L : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype E] [Fintype H] [Fintype L] {a b c : ℝ}

/-- Bound for the square of the norm of a flattening. -/
def Cut (f : A → B → ℝ) (w : ℝ) : Prop :=
  ∀ u : B → ℝ, (∑ i, (∑ j, f i j * u j)^2) ≤ w * ∑ j, (u j)^2

def mass (f : A → B → ℝ) := ∑ i, ∑ j, f i j ^ 2

theorem mass_pos (f : A → B → ℝ) : 0 ≤ mass f := by
  unfold mass
  positivity

theorem cut_mono {f : A → B → ℝ} (h : Cut f a) (s : a ≤ b) : Cut f b :=
  fun u => (h u).trans (mul_le_mul_of_nonneg_right s (by positivity))

theorem cut_all (f : A → B → ℝ) : Cut f (mass f) := by
  intro u
  rw [mass, sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq _ (f i) u

theorem reverse {f : A → B → ℝ} (h : Cut f a) (hn : 0 ≤ a) :
    Cut (fun j i => f i j) a := by
  intro u
  let v := fun j => ∑ i, f i j * u i
  let z := fun i => ∑ j, f i j * v j
  have eq : ∑ i, u i * z i = ∑ j, v j ^ 2 := by
    simp only [z, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    calc
      _ = (∑ i, f i j * u i) * v j := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring
      _ = v j ^ 2 := (sq (v j)).symm
  have p := sum_mul_sq_le_sq_mul_sq univ u z
  rw [eq] at p
  let r := ∑ j, v j ^ 2
  change r ≤ a * ∑ i, u i ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  have ha : 0 ≤ a * ∑ i, u i ^ 2 := by positivity
  have p' : r^2 ≤ (a * ∑ i, u i ^ 2) * r :=
    p.trans ((mul_le_mul_of_nonneg_left (h v) (by positivity : 0 ≤ ∑ i, u i^2)).trans_eq
      (by unfold r; ring))
  exact le_of_not_gt fun t => by nlinarith only [t,p',ha]

theorem scale {f : A → B → ℝ} (h : Cut f a) (w : ℝ) :
    Cut (fun i j => w * f i j) (w^2 * a) := by
  intro u
  simp only [mul_assoc, ← mul_sum, mul_pow]
  exact mul_le_mul_of_nonneg_left (h u) (sq_nonneg _)

theorem reindex {f : A → B → ℝ} (h : Cut f a) (e : C ≃ A) (p : D ≃ B) :
    Cut (fun i j => f (e i) (p j)) a := by
  intro u
  have m : ∀ i, (∑ j, f (e i) (p j) * u j) =
      ∑ j, f (e i) j * u (p.symm j) := by
    intro i
    rw [← Equiv.sum_comp p]
    simp only [Equiv.symm_apply_apply]
  simp_rw [m]
  rw [Equiv.sum_comp e (fun i => (∑ j, f i j * u (p.symm j))^2)]
  exact (h (u ∘ p.symm)).trans_eq (by rw [← Equiv.sum_comp p.symm (fun j => u j^2)];rfl)

def link (f : A → B → E → ℝ) (g : C → D → E → ℝ) (x : A × C) (y : B × D) :=
  ∑ j, f x.1 y.1 j * g x.2 y.2 j

/-- A bound for one orientation, without the normalization. -/
theorem link_bound {f : A → B → E → ℝ} {g : C → D → E → ℝ}
    (hf : Cut (fun i (j : B × E) => f i j.1 j.2) a)
    (hg : Cut (fun (k : C × E) l => g k.1 l k.2) b)
    (hp : 0 ≤ a) :
    Cut (link f g) (a*b) := by
  intro u
  let v := fun k (p : B × E) => ∑ l, g k l p.2 * u (p.1,l)
  have sub : (∑ k, ∑ p, (v k p)^2) ≤ b * ∑ p, (u p)^2 := by
    simp only [v,Fintype.sum_prod_type]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun j _ => ?_
    have z := hg (fun l => u (j,l))
    rw [Fintype.sum_prod_type] at z
    exact z
  have atPair : ∀ i k, (∑ p, link f g (i,k) p * u p) =
      ∑ q : B × E, f i q.1 q.2 * v k q := by
    intro i k
    simp only [v,link,Fintype.sum_prod_type,sum_mul,mul_sum,mul_assoc]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [Fintype.sum_prod_type,sum_comm,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sub hp)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  simp_rw [atPair]
  exact hf (v k)

theorem bound_other {f : A → B → E → ℝ} {g : C → D → E → ℝ}
    (hg : Cut (fun i (j : D × E) => g i j.1 j.2) b)
    (hf : Cut (fun (k : A × E) l => f k.1 l k.2) a)
    (hp : 0 ≤ b) :
    Cut (link f g) (b*a) := by
  have h := reindex (link_bound hg hf hp) (Equiv.prodComm A C) (Equiv.prodComm B D)
  have eq : link f g = fun i j =>
      link g f (Equiv.prodComm A C i) (Equiv.prodComm B D j) := by
    funext i j
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq]
  exact h


def gram (X : A → E → ℝ) (i j : A) := ∑ e, X i e * X j e

def other (X : A → E → ℝ) (i j : E) := ∑ x, X x i * X x j

theorem swap (X : A → E → ℝ) : mass (gram X) = mass (other X) := by
  have eq (i : A) :
      ∑ j, gram X i j ^ 2 = ∑ e, ∑ f, X i e * X i f * other X e f := by
    simp only [gram,sq,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [other,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  unfold mass
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_mul, sq]
  rfl

theorem lower (X : A → E → ℝ) :
    mass X ^ 2 ≤ (Fintype.card E : ℝ) * mass (gram X) := by
  rw [swap]
  have eq : mass X = ∑ e, other X e e := by
    rw [mass,sum_comm]
    simp only [other,sq]
  rw [eq]
  have diag : ∑ e, (other X e e)^2 ≤ mass (other X) :=
    sum_le_sum fun e _ => single_le_sum (f:=fun f => (other X e f)^2)
      (fun _ _ => sq_nonneg _) (mem_univ e)
  have p := sum_mul_sq_le_sq_mul_sq univ (fun _ : E => (1:ℝ)) (fun e => other X e e)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at p
  exact p.trans (mul_le_mul_of_nonneg_left diag (by positivity))

def unit (X : A → B → ℝ) (i : A) (j : B) := (Real.sqrt (mass X))⁻¹ * X i j

theorem unit_mass {X : A → B → ℝ} (h : 0 < mass X) : mass (unit X) = 1 := by
  simp only [unit,mass,mul_pow,← mul_sum]
  change (Real.sqrt (mass X))⁻¹^2 * mass X = 1
  rw [inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem unit_cut {X : A → B → ℝ} (u : Cut X a) (ha : 0 ≤ a) (lb : 1 ≤ b*mass X) :
    Cut (unit X) (b*a) := by
  refine cut_mono (scale u (Real.sqrt (mass X))⁻¹) (mul_le_mul_of_nonneg_right ?_ ha)
  rw [inv_pow,Real.sq_sqrt (mass_pos X)]
  have p : 0 < mass X := (mass_pos X).lt_of_ne (by
    intro z
    rw [← z,mul_zero] at lb
    exact zero_lt_one.not_ge lb)
  exact (inv_le_iff_one_le_mul₀ p).mpr lb


theorem link_mass (X : H → E → ℝ) (u : A × B ≃ H) (v : C × D ≃ H) :
    mass (link (fun i j => X (u (i,j))) (fun k l => X (v (k,l)))) = mass (gram X) := by
  change (∑ p : A × C, ∑ q : B × D, (gram X (u (p.1,q.1)) (v (p.2,q.2)))^2) =
    ∑ i, ∑ j, (gram X i j)^2
  have left (i : H) : (∑ j, (gram X i j)^2) =
      ∑ k, ∑ l, (gram X i (v (k,l)))^2 := by
    rw [← Equiv.sum_comp v (fun j => gram X i j ^ 2),Fintype.sum_prod_type]
  rw [← Equiv.sum_comp u (fun i => ∑ j, (gram X i j)^2)]
  simp only [Fintype.sum_prod_type,left]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The normalized flattening in an arbitrary cut of the doubled tensor.
The copies need not be viewed through the same coordinate reordering. -/
theorem joined (X : H → E → ℝ) (u : A × B ≃ H) (v : C × D ≃ H)
    (hx : mass X = 1) (hp : 0 ≤ a) (hq : 0 ≤ b)
    (hf : Cut (fun i (j : B × E) => X (u (i,j.1)) j.2) a)
    (hg : Cut (fun (k : C × E) l => X (v (k.1,l)) k.2) b) :
    Cut (unit (link (fun i j => X (u (i,j))) (fun k l => X (v (k,l)))))
      ((Fintype.card E:ℝ) * (a*b)) := by
  apply unit_cut (link_bound (f:=fun i j => X (u (i,j))) (g:=fun k l => X (v (k,l))) hf hg hp) (mul_nonneg hp hq)
  rw [link_mass]
  simpa only [hx,one_pow] using lower X

theorem joined_other (X : H → E → ℝ) (u : A × B ≃ H) (v : C × D ≃ H)
    (hx : mass X = 1) (hp : 0 ≤ a) (hq : 0 ≤ b)
    (hf : Cut (fun (i : A × E) j => X (u (i.1,j)) i.2) a)
    (hg : Cut (fun k (l : D × E) => X (v (k,l.1)) l.2) b) :
    Cut (unit (link (fun i j => X (u (i,j))) (fun k l => X (v (k,l)))))
      ((Fintype.card E:ℝ) * (b*a)) := by
  apply unit_cut (bound_other (f:=fun i j => X (u (i,j))) (g:=fun k l => X (v (k,l))) hg hf hq) (mul_nonneg hq hp)
  rw [link_mass]
  simpa only [hx,one_pow] using lower X


theorem delta (X Y : H → E → ℝ) (hx : mass X = 1) (hy : mass Y = 1) :
    mass (fun i j => gram X i j - gram Y i j) ≤
      4 * mass (fun i j => X i j - Y i j) := by
  let V := fun i j => X i j - Y i j
  let n := fun (Z : H → E → ℝ) i => ∑ j, (Z i j)^2
  have est (i j : H) :
      (gram X i j - gram Y i j)^2 ≤ 2*(n V i*n X j + n Y i*n V j) := by
    have eq : gram X i j - gram Y i j =
      (∑ e, V i e * X j e) + ∑ e, Y i e * V j e := by
      rw [gram,gram,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun e _ => by unfold V; ring
    have b := sum_mul_sq_le_sq_mul_sq univ (V i) (X j)
    have c := sum_mul_sq_le_sq_mul_sq univ (Y i) (V j)
    rw [eq]
    unfold n
    nlinarith only [b,c,sq_nonneg ((∑ e, V i e * X j e)-(∑ e, Y i e * V j e))]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => est i j) ?_
  simp only [← mul_sum, sum_add_distrib, ← sum_mul]
  change 2 * (mass V * mass X + mass Y * mass V) ≤ 4 * mass V
  rw [hx,hy]
  exact le_of_eq (by ring)

theorem displaced (X Y : H → E → ℝ) (hx : mass X = 1) (hy : mass Y = 1)
    (hs : mass (fun i j => X i j - Y i j) ≤ a^2) :
    let b := (Real.sqrt (mass (gram X)))⁻¹
    mass (fun i j => b * gram X i j - b * gram Y i j) ≤
      4 * Fintype.card E * a^2 := by
  intro b
  have lb := lower X
  rw [hx,one_pow] at lb
  have p : 0 < mass (gram X) :=
    (mass_pos _).lt_of_ne (by
      intro z
      rw [← z,mul_zero] at lb
      exact zero_lt_one.not_ge lb)
  have u : b^2 ≤ (Fintype.card E : ℝ) := by
    unfold b
    rw [inv_pow,Real.sq_sqrt p.le]
    exact (inv_le_iff_one_le_mul₀ p).mpr lb
  calc
    _ = b^2 * mass (fun i j => gram X i j - gram Y i j) := by
      simp only [mass, ← mul_sub, mul_pow, ← mul_sum]
    _ ≤ Fintype.card E * (4 * a^2) := by
      exact mul_le_mul u ((delta X Y hx hy).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))) (mass_pos _) (by positivity)
    _ = _ := by ring

end Growth.Join
end


/- Growth project. Displacement of a joined tensor under rotations.
   The visible slots and the contracted coordinate can be acted on
   by separate isometries. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LinkRotation
open Join Finset
set_option maxHeartbeats 370000

variable {A B C D E H L : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype E] [Fintype H] [Fintype L] {δ : ℝ}

def act (U : C → A → ℝ) (x : A → ℝ) (i : C) := ∑ j, U i j * x j

def Iso (U : C → A → ℝ) : Prop :=
  ∀ x y, ∑ i, act U x i * act U y i = ∑ j, x j * y j

theorem from_dot [DecidableEq A] (U : C → A → ℝ)
    (h : ∀ i j, ∑ k, U k i * U k j = if i = j then 1 else 0) : Iso U := by
  intro x y
  simp only [act,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have eq : ∀ j, (∑ k, U k i * x i * (U k j * y j)) =
      (if i = j then 1 else 0) * (x i * y j) := by
    intro j
    rw [← h, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp [eq]

def row (U : C → A → ℝ) (X : A → E → ℝ) (i : C) (e : E) :=
  act U (fun j => X j e) i

def rotate (U : C → A → ℝ) (V : D → B → ℝ) (X : A → B → ℝ) (i : C) :=
  act V (row U X i)

theorem row_energy {U : C → A → ℝ} (h : Iso U) (X : A → B → ℝ) :
    mass (row U X) = mass X := by
  rw [mass,mass,sum_comm,sum_comm (f:=fun i j => X i j ^ 2)]
  refine sum_congr rfl fun j _ => ?_
  simpa only [row,sq] using h (fun i => X i j) (fun i => X i j)

theorem rotate_energy {U : C → A → ℝ} {V : D → B → ℝ} (h : Iso U) (l : Iso V)
    (X : A → B → ℝ) : mass (rotate U V X) = mass X := by
  refine Eq.trans ?_ (row_energy h X)
  refine sum_congr rfl fun i _ => ?_
  simpa only [rotate,sq] using l (row U X i) (row U X i)

omit [Fintype C] [Fintype D] in
theorem form (U : C → A → ℝ) (V : D → B → ℝ) (X : A → B → ℝ) (i : C) (j : D) :
    rotate U V X i j = ∑ k, ∑ l, U i k * V j l * X k l := by
  simp only [rotate,act,row,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype C] [Fintype D] in
theorem transport (U : C → A → ℝ) (V : D → B → ℝ) (X : A → B → ℝ) (b : ℝ) :
    rotate U V (fun i j => b * X i j) = fun i j => b * rotate U V X i j := by
  funext i j
  simp only [form,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype C] in
theorem contraction (U : C → A → ℝ) {V : D → B → ℝ} (l : Iso V) (X : A → B → ℝ) :
    gram (rotate U V X) = rotate U U (gram X) := by
  funext i j
  rw [form]
  refine Eq.trans (l (row U X i) (row U X j)) ?_
  simp only [row,act,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [gram,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem normalized {U : C → A → ℝ} {V : D → B → ℝ} (h : Iso U) (l : Iso V)
    (X : A → B → ℝ) : unit (gram (rotate U V X)) = rotate U U (unit (gram X)) := by
  rw [contraction _ l]
  unfold unit
  rw [rotate_energy h h,transport]

theorem unit_energy {X : A → E → ℝ} (n : mass X = 1) :
    mass (unit (gram X)) = 1 := by
  apply unit_mass
  have hp := lower X
  rw [n,one_pow] at hp
  exact (mass_pos _).lt_of_ne (by
    intro z
    rw [← z,mul_zero] at hp
    exact zero_lt_one.not_ge hp)

/-- Joining two copies on one slot multiplies the displacement
in Hilbert norm by at most twice the square root of its dimension. -/
theorem stable {U : A → A → ℝ} {V : E → E → ℝ} (h : Iso U) (l : Iso V)
    (X : A → E → ℝ) (n : mass X = 1)
    (d : mass (fun i j => X i j - rotate U V X i j) ≤ δ^2) :
    let Y := unit (gram X)
    mass Y = 1 ∧ mass (fun i j => Y i j - rotate U U Y i j) ≤
      (2 * Real.sqrt (Fintype.card E) * δ)^2 := by
  refine ⟨unit_energy n,?_⟩
  have hv := displaced X (rotate U V X) n ((rotate_energy h l X).trans n) d
  rw [contraction U l] at hv
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  unfold unit
  rw [transport]
  norm_num
  exact hv

def together (U : C → A → ℝ) (V : D → B → ℝ) (i : C × D) (j : A × B) :=
  U i.1 j.1 * V i.2 j.2

theorem pair {U : C → A → ℝ} {V : D → B → ℝ} (h : Iso U) (l : Iso V) :
    Iso (together U V) := by
  intro x y
  let f := fun i j => x (i,j)
  let g := fun i j => y (i,j)
  have e (z : A × B → ℝ) (i : C) (j : D) :
      act (together U V) z (i,j) = rotate U V (fun k m => z (k,m)) i j := by
    rw [form,act,Fintype.sum_prod_type]
    rfl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [e]
  change (∑ i, ∑ j, act V (row U f i) j * act V (row U g i) j) = _
  simp_rw [l (row U f _) (row U g _)]
  rw [sum_comm,sum_comm (f:=fun i j => x (i,j)*y (i,j))]
  exact sum_congr rfl fun j _ => h (fun i => f i j) (fun i => g i j)

end Growth.LinkRotation
end

/- Growth project. Intrinsic cuts of finite-slot arrays.
   A split may store its left and right assignments in arbitrary
   finite index sets. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CutSlots
open Join LinkRotation Finset
open scoped Classical
set_option maxHeartbeats 415000

variable {Ω Ω' A B C G D : Type} {s : Ω → Prop} {a : ℝ}

/-- Coordinates in s depend only on the first label. All other
coordinates depend only on the second label. -/
structure Split (s : Ω → Prop) (e : A × B ≃ (Ω → D)) : Prop where
  fst : ∀ i, s i → ∀ x y y', e (x,y) i = e (x,y') i
  snd : ∀ i, ¬ s i → ∀ x x' y, e (x,y) i = e (x',y) i

def Front (s : Ω → Prop) (D : Type) := Subtype s → D
def Rear (s : Ω → Prop) (D : Type) := {i // ¬s i} → D

noncomputable instance [Fintype Ω] [Fintype D] : Fintype (Front s D) := by
  unfold Front; infer_instance
noncomputable instance [Fintype Ω] [Fintype D] : Fintype (Rear s D) := by
  unfold Rear; infer_instance

def splice (s : Ω → Prop) (D : Type) : Front s D × Rear s D ≃ (Ω → D) where
  toFun := fun p i => if h : s i then p.1 ⟨i,h⟩ else p.2 ⟨i,h⟩
  invFun := fun x => (fun i => x i.val, fun i => x i.val)
  left_inv := by
    intro x
    refine Prod.ext ?_ ?_
    · funext i
      exact dite_eq_left i.property
    · funext i
      exact dite_eq_right i.property
  right_inv := by
    intro x
    funext i
    by_cases h : s i
    · exact dite_eq_left h
    · exact dite_eq_right h

theorem splice_split (s : Ω → Prop) (D : Type) : Split s (splice s D) where
  fst := fun _ h _ _ _ => by simp [splice,h]
  snd := fun _ h _ _ _ => by simp [splice,h]

theorem depend {e : A × B ≃ (Ω → D)} (h : Split s e) (v w : Ω → D) :
    (∀ i, s i → v i = w i) → (e.symm v).1 = (e.symm w).1 := by
  intro eq
  have z : e ((e.symm v).1,(e.symm w).2) = w := by
    funext i
    by_cases t : s i
    · rw [h.fst i t _ _ (e.symm v).2,Prod.mk.eta,e.apply_symm_apply,eq i t]
    · rw [h.snd i t _ (e.symm w).1,Prod.mk.eta,e.apply_symm_apply]
  have z' := congrArg Prod.fst (e.symm_apply_eq.mpr z.symm).symm
  exact z'

theorem flip {e : A × B ≃ (Ω → D)} (h : Split s e) :
    Split (fun i => ¬s i) ((Equiv.prodComm B A).trans e) where
  fst := fun i t x y y' => h.snd i t y y' x
  snd := fun i t x x' y => h.fst i (not_not.mp t) y x x'

theorem front_eq {e : A × B ≃ (Ω → D)} {f : C × G ≃ (Ω → D)}
    (he : Split s e) (hf : Split s f) (x : A) (y z : B) :
    (f.symm (e (x,y))).1 = (f.symm (e (x,z))).1 :=
  depend hf _ _ fun i t => he.fst i t x y z

theorem rear_eq {e : A × B ≃ (Ω → D)} {f : C × G ≃ (Ω → D)}
    (he : Split s e) (hf : Split s f) (x z : A) (y : B) :
    (f.symm (e (x,y))).2 = (f.symm (e (z,y))).2 :=
  front_eq (flip he) (flip hf) y x z

def toFront {e : A × B ≃ (Ω → D)} {f : C × G ≃ (Ω → D)}
    (he : Split s e) (hf : Split s f) (y : B) (z : G) : A ≃ C where
  toFun := fun i => (f.symm (e (i,y))).1
  invFun := fun j => (e.symm (f (j,z))).1
  left_inv := by
    intro i
    change (e.symm (f ((f.symm (e (i,y))).1,z))).1 = i
    rw [front_eq hf he _ _ (f.symm (e (i,y))).2,Prod.mk.eta,f.apply_symm_apply,e.symm_apply_apply]
  right_inv := by
    intro j
    change (f.symm (e ((e.symm (f (j,z))).1,y))).1 = j
    rw [front_eq he hf _ _ (e.symm (f (j,z))).2,Prod.mk.eta,e.apply_symm_apply,f.symm_apply_apply]

theorem rearrange [Fintype A] [Fintype B] [Fintype C] [Fintype G] [Nonempty D]
    (X : (Ω → D) → ℝ) {e : A × B ≃ (Ω → D)} {f : C × G ≃ (Ω → D)}
    (he : Split s e) (hf : Split s f) (h : Cut (fun i j => X (f (i,j))) a) :
    Cut (fun i j => X (e (i,j))) a := by
  obtain ⟨d⟩ := ‹Nonempty D›
  let x := e.symm (fun _ => d)
  let y := f.symm (fun _ => d)
  let r := toFront he hf x.2 y.2
  let q := toFront (flip he) (flip hf) x.1 y.1
  have eq (i : A) (j : B) : e (i,j) = f (r i,q j) := by
    apply f.symm_apply_eq.mp
    exact Prod.ext (front_eq he hf i j x.2) (rear_eq he hf i x.1 j)
  simp_rw [eq]
  exact reindex h r q

variable [Fintype Ω] [Fintype D]

def count (s : Ω → Prop) := ∑ i, if s i then 1 else (0:ℕ)
def normSq (X : (Ω → D) → ℝ) := ∑ i, (X i)^2

def Holds (X : (Ω → D) → ℝ) (s : Ω → Prop) (w : ℝ) : Prop :=
  Cut (fun i j => X (splice s D (i,j))) w

theorem store [Nonempty D] [Fintype A] [Fintype B] (X : (Ω → D) → ℝ)
    {e : A × B ≃ (Ω → D)} (he : Split s e) (h : Cut (fun i j => X (e (i,j))) a) :
    Holds X s a :=
  rearrange X (splice_split s D) he h

theorem read [Nonempty D] [Fintype A] [Fintype B] {X : (Ω → D) → ℝ}
    {e : A × B ≃ (Ω → D)} (he : Split s e) (h : Holds X s a) :
    Cut (fun i j => X (e (i,j))) a :=
  rearrange X he (splice_split s D) h

theorem opposite [Nonempty D] {X : (Ω → D) → ℝ} (h : Holds X s a) (p : 0 ≤ a) :
    Holds X (fun i => ¬s i) a :=
  store X (flip (splice_split s D)) (reverse h p)

theorem measure [Fintype A] [Fintype B] (X : (Ω → D) → ℝ) (e : A × B ≃ (Ω → D)) :
    mass (fun i j => X (e (i,j))) = normSq X := by
  rw [normSq,← Equiv.sum_comp e,Fintype.sum_prod_type]
  rfl

theorem size (s : Ω → Prop) : count s ≤ Fintype.card Ω := by
  unfold count
  rw [← card_filter]
  exact card_le_univ _

theorem pair_count (s : Ω → Prop) : count s + count (fun i => ¬s i) = Fintype.card Ω := by
  unfold count
  rw [← sum_add_distrib]
  refine Eq.trans (b := ∑ _ : Ω, (1:ℕ)) (sum_congr rfl fun i _ => ?_) (by simp)
  by_cases h : s i <;> simp [h]

theorem simple_bound (X : (Ω → D) → ℝ) (s : Ω → Prop) : Holds X s (normSq X) := by
  unfold Holds
  rw [← measure X (splice s D)]
  exact cut_all _

theorem weaker {X : (Ω → D) → ℝ} (h : Holds X s a) {b} (p : a ≤ b) :
    Holds X s b :=
  cut_mono h p

theorem gram_bound {X : (Ω → D) → ℝ} (h : Holds X s a) :
    mass (gram (fun i j => X (splice s D (i,j)))) ≤ a * normSq X := by
  rw [← measure X (splice s D)]
  unfold mass gram
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => h (fun j => X (splice s D (i,j)))

def changeSlots (e : Ω ≃ Ω') (X : (Ω → D) → ℝ) (x : Ω' → D) := X (x ∘ e)

theorem change_norm [Fintype Ω'] (e : Ω ≃ Ω') (X : (Ω → D) → ℝ) :
    normSq (changeSlots e X) = normSq X :=
  Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl D)) (fun x => X x ^ 2)

theorem change_count [Fintype Ω'] (e : Ω ≃ Ω') (p : Ω' → Prop) :
    count (p ∘ e) = count p :=
  Equiv.sum_comp e (fun i => if p i then (1:ℕ) else 0)

theorem change_holds [Fintype Ω'] [Nonempty D] (e : Ω ≃ Ω') (p : Ω' → Prop)
    {X : (Ω → D) → ℝ} (h : Holds X (p ∘ e) a) : Holds (changeSlots e X) p a := by
  let w := (splice p D).trans (e.symm.arrowCongr (Equiv.refl D))
  have hs : Split (p ∘ e) w := by
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · exact (splice_split p D).fst (e i) hi
    · exact (splice_split p D).snd (e i) hi
  have q := read hs h
  exact q

end Growth.CutSlots
end

/- Growth project. Joining two copies along the distinguished slot
   and tracking every cut at once. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.Doubling
open Join CutSlots Finset
open scoped Classical
set_option maxHeartbeats 360000

variable {Ω A B C G D : Type} {a b : ℝ}
def extra (Ω D : Type) : (Ω → D) × D ≃ (Option Ω → D) :=
  (Equiv.prodComm _ _).trans (Equiv.piOptionEquivProd (β:=fun _ : Option Ω => D)).symm

def left (e : A × B ≃ (Ω → D)) : A × (B × D) ≃ (Option Ω → D) :=
  (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr e (Equiv.refl D)).trans (extra Ω D))

def right (e : A × B ≃ (Ω → D)) : (A × D) × B ≃ (Option Ω → D) :=
  ((Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm _ _))).trans (left e)

def inc (x : Prop) (p : Ω → Prop) : Option Ω → Prop
  | none => x
  | some i => p i

theorem left_split {e : A × B ≃ (Ω → D)} {p : Ω → Prop} (h : Split p e) :
    Split (inc False p) (left e) := by
  constructor
  · rintro (_|i) t x y z
    · exact False.elim t
    · exact h.fst i t x y.1 z.1
  · rintro (_|i) t x z y
    · rfl
    · exact h.snd i t x z y.1

theorem right_split {e : A × B ≃ (Ω → D)} {p : Ω → Prop} (h : Split p e) :
    Split (inc True p) (right e) := by
  constructor
  · rintro (_|i) t x y z
    · rfl
    · exact h.fst i t x.1 y z
  · rintro (_|i) t x z y
    · exact False.elim (t trivial)
    · exact h.snd i t x.1 z.1 y

def stack (Ω D : Type) : (Ω → D) × (Ω → D) ≃ (Ω ⊕ Ω → D) :=
  (Equiv.sumArrowEquivProdArrow Ω Ω D).symm

def paired (e : A × B ≃ (Ω → D)) (f : C × G ≃ (Ω → D)) :
    (A × C) × (B × G) ≃ (Ω ⊕ Ω → D) :=
  (Equiv.prodProdProdComm A C B G).trans ((Equiv.prodCongr e f).trans (stack Ω D))

theorem paired_split {e : A × B ≃ (Ω → D)} {f : C × G ≃ (Ω → D)}
    {p : Ω ⊕ Ω → Prop} (he : Split (p ∘ Sum.inl) e) (hf : Split (p ∘ Sum.inr) f) :
    Split p (paired e f) := by
  constructor
  · rintro (i|i) t x y z
    · exact he.fst i t x.1 y.1 z.1
    · exact hf.fst i t x.2 y.2 z.2
  · rintro (i|i) t x z y
    · exact he.snd i t x.1 z.1 y.1
    · exact hf.snd i t x.2 z.2 y.2

variable [Fintype Ω] [Fintype D]

theorem extra_count (p : Ω → Prop) :
    count (inc False p) = count p ∧ count (inc True p) = 1 + count p := by
  unfold count
  constructor <;> rw [Fintype.sum_option] <;> simp [inc] <;> exact (card_filter _ _).symm

theorem stack_count (p : Ω ⊕ Ω → Prop) :
    count p = count (p ∘ Sum.inl) + count (p ∘ Sum.inr) :=
  Fintype.sum_sum_type _

def flatten (T : (Option Ω → D) → ℝ) (x : Ω → D) (i : D) := T (extra Ω D (x,i))

def double (T : (Option Ω → D) → ℝ) (x : Ω ⊕ Ω → D) :=
  unit (gram (flatten T)) (x ∘ Sum.inl) (x ∘ Sum.inr)

theorem flat_mass (T : (Option Ω → D) → ℝ) : mass (flatten T) = normSq T :=
  measure T (extra Ω D)

theorem double_mass {T : (Option Ω → D) → ℝ} (h : normSq T = 1) :
    normSq (double T) = 1 := by
  rw [← measure (double T) (stack Ω D)]
  exact LinkRotation.unit_energy ((flat_mass T).trans h)

theorem paired_value [Fintype A] [Fintype B] [Fintype C] [Fintype G]
    (T : (Option Ω → D) → ℝ) (e : A × B ≃ (Ω → D)) (f : C × G ≃ (Ω → D)) :
    let X := flatten T
    let Y := link (fun i j => X (e (i,j))) (fun k m => X (f (k,m)))
    (fun i j => double T (paired e f (i,j))) = unit Y := by
  intro X Y
  have eq : mass Y = mass (gram X) := link_mass X e f
  unfold unit
  rw [eq]
  rfl

variable [Nonempty D] {T : (Option Ω → D) → ℝ} {p : Ω ⊕ Ω → Prop}

theorem here (n : normSq T = 1) (hp : 0 ≤ a) (hq : 0 ≤ b)
    (h : Holds T (inc False (p ∘ Sum.inl)) a) (k : Holds T (inc True (p ∘ Sum.inr)) b) :
    Holds (double T) p ((Fintype.card D:ℝ)*(a*b)) := by
  let e := splice (p ∘ Sum.inl) D
  let f := splice (p ∘ Sum.inr) D
  have he := splice_split (p ∘ Sum.inl) D
  have hf := splice_split (p ∘ Sum.inr) D
  have both := paired_split (p:=p) he hf
  refine store (double T) both ?_
  rw [paired_value]
  have u := read (left_split he) h
  have v := read (right_split hf) k
  have w := joined (flatten T) e f ((flat_mass T).trans n) hp hq u v
  exact w

theorem there (n : normSq T = 1) (hp : 0 ≤ a) (hq : 0 ≤ b)
    (h : Holds T (inc True (p ∘ Sum.inl)) a) (k : Holds T (inc False (p ∘ Sum.inr)) b) :
    Holds (double T) p ((Fintype.card D:ℝ)*(b*a)) := by
  let e := splice (p ∘ Sum.inl) D
  let f := splice (p ∘ Sum.inr) D
  have he := splice_split (p ∘ Sum.inl) D
  have hf := splice_split (p ∘ Sum.inr) D
  have both := paired_split (p:=p) he hf
  refine store (double T) both ?_
  rw [paired_value]
  have u := read (right_split he) h
  have v := read (left_split hf) k
  have w := joined_other (flatten T) e f ((flat_mass T).trans n) hp hq u v
  exact w

def All {L : Type} [Fintype L] (X : (L → D) → ℝ) (a : ℝ) : Prop :=
  ∀ p : L → Prop, 0 < count p → count p < Fintype.card L → Holds X p a

def Sizes {L : Type} [Fintype L] (X : (L → D) → ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ∀ p : L → Prop, count p = n → Holds X p a

variable {L : Type} [Fintype L] {X : (L → D) → ℝ}

theorem dual {m n : ℕ} (h : Sizes X n a) (p : 0 ≤ a)
    (e : n+m=Fintype.card L) : Sizes X m a := by
  intro r k
  have z := pair_count r
  have u := opposite (h (fun i => ¬r i) (by omega)) p
  simpa only [not_not] using u

theorem doubled (h : All T a) (n : normSq T = 1) (hp : 0 ≤ a) :
    All (double T) ((Fintype.card D:ℝ)*(a*a)) := by
  intro p i j
  have hl := size (p ∘ Sum.inl)
  have hr := size (p ∘ Sum.inr)
  have eq := stack_count p
  have rl := extra_count (p ∘ Sum.inl)
  have rr := extra_count (p ∘ Sum.inr)
  rw [Fintype.card_sum] at j
  by_cases z : 0 < count (p ∘ Sum.inl) ∧ count (p ∘ Sum.inr) < Fintype.card Ω
  · exact here n hp hp (h _ (by omega) (by rw [Fintype.card_option]; omega))
      (h _ (by omega) (by rw [Fintype.card_option]; omega))
  · exact there n hp hp (h _ (by omega) (by rw [Fintype.card_option]; omega))
      (h _ (by omega) (by rw [Fintype.card_option]; omega))

theorem from_singletons {X : (L → D) → ℝ} (w : Fintype.card L = 3) (hp : 0 ≤ a)
    (h : Sizes X 1 a) : All X a := by
  intro p hi hj
  by_cases q : count p = 1
  · exact h _ q
  · exact dual h hp (m:=2) (by omega) p (by omega)

omit [Nonempty D] in
theorem specific {X : (L → D) → ℝ} {m : ℕ} (h : All X a)
    (lo : 0 < m) (hi : m < Fintype.card L) : Sizes X m a :=
  fun p e => h p (by omega) (by omega)

theorem first_two (hx : normSq T = 1) (hp : 0 ≤ a)
    (hq : 0 ≤ b) (u : Sizes T 1 a) (v : Sizes T 2 b) :
    Sizes (double T) 1 ((Fintype.card D:ℝ)*(a*a)) ∧
    Sizes (double T) 2 ((Fintype.card D:ℝ)*(b*a)) := by
  constructor
  · intro p z
    have k := stack_count p
    have l := extra_count (p ∘ Sum.inl)
    have r := extra_count (p ∘ Sum.inr)
    by_cases t : count (p ∘ Sum.inl) = 1
    · exact here hx hp hp (u _ (by omega)) (u _ (by omega))
    · exact there hx hp hp (u _ (by omega)) (u _ (by omega))
  · intro p z
    have k := stack_count p
    have l := extra_count (p ∘ Sum.inl)
    have r := extra_count (p ∘ Sum.inr)
    rcases lt_trichotomy (count (p ∘ Sum.inl)) 1 with t|t|t
    · exact there hx hp hq (u _ (by omega)) (v _ (by omega))
    · rw [mul_comm b a]
      exact here hx hp hq (u _ (by omega)) (v _ (by omega))
    · exact here hx hq hp (v _ (by omega)) (u _ (by omega))

theorem renamed {X : (L → D) → ℝ} (h : All X a) (e : L ≃ Ω) :
    All (changeSlots e X) a := by
  intro p u v
  apply change_holds e
  apply h
  · rw [change_count]; exact u
  · rw [change_count, Fintype.card_congr e]; exact v

theorem three_to_six {Λ : Type} [Fintype Λ] (hΩ : Fintype.card Ω = 2)
    (hx : normSq T = 1) (hp : 0 ≤ a) (h : Sizes T 1 a)
    (e : Ω ⊕ Ω ≃ Option Λ) :
    let W := double (changeSlots e (double T))
    let b := (Fintype.card D:ℝ)*(a*a)
    Fintype.card (Λ ⊕ Λ) = 6 ∧ normSq W = 1 ∧ All W ((Fintype.card D:ℝ)*(b*b)) := by
  intro W b
  have hs := from_singletons (by rw [Fintype.card_option,hΩ]) hp h
  have h₁ := doubled hs hx hp
  have h₂ := renamed h₁ e
  have hx₂ := (change_norm e (double T)).trans (double_mass hx)
  have ht := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_option, hΩ] at ht
  exact ⟨by rw [Fintype.card_sum]; omega, double_mass hx₂,
    doubled h₂ hx₂ (by positivity)⟩

theorem four_to_six (hΩ : Fintype.card Ω = 3)
    (hx : normSq T = 1) (hp : 0 ≤ a) (hq : 0 ≤ b) (h : Sizes T 1 a) (k : Sizes T 2 b) :
    Fintype.card (Ω ⊕ Ω) = 6 ∧ normSq (double T) = 1 ∧
    Sizes (double T) 1 ((Fintype.card D:ℝ)*(a*a)) ∧
    Sizes (double T) 2 ((Fintype.card D:ℝ)*(b*a)) :=
  ⟨by rw [Fintype.card_sum,hΩ], double_mass hx, first_two hx hp hq h k⟩

end Growth.Doubling
end

/- Growth project. Diagonal action on all slots in the joined tensor.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SlotAction
open Join LinkRotation CutSlots Doubling Finset
open scoped Classical
set_option maxHeartbeats 380000

variable {Ω L D A B : Type} [Fintype Ω] [Fintype L] [Fintype D] [Fintype A] [Fintype B]
  {R : D → D → ℝ} {δ a : ℝ}

def box (Ω : Type) [Fintype Ω] (R : D → D → ℝ) (x y : Ω → D) :=
  ∏ i, R (x i) (y i)

def Shift (R : D → D → ℝ) (T : (Ω → D) → ℝ) (δ : ℝ) : Prop :=
  normSq (fun x => T x - act (box Ω R) T x) ≤ δ^2

theorem factor {C : Type} [Fintype C]
    (U : A → A → ℝ) (V : B → B → ℝ) (W : C → C → ℝ)
    (e : A × B ≃ C)
    (h : ∀ i j k l, W (e (i,j)) (e (k,l)) = U i k * V j l)
    (T : C → ℝ) (i : A) (j : B) :
    act W T (e (i,j)) = rotate U V (fun k l => T (e (k,l))) i j := by
  rw [act,← Equiv.sum_comp e,Fintype.sum_prod_type,form]
  simp_rw [h]

omit [Fintype D] in
theorem box_more (R : D → D → ℝ) (x y : Ω → D) (i j : D) :
    box (Option Ω) R (extra Ω D (x,i)) (extra Ω D (y,j)) = box Ω R x y * R i j := by
  rw [box,Fintype.prod_option,mul_comm]
  rfl

omit [Fintype D] in
theorem box_pair (R : D → D → ℝ) (x y z u : Ω → D) :
    box (Ω ⊕ Ω) R (stack Ω D (x,y)) (stack Ω D (z,u)) = box Ω R x z * box Ω R y u := by
  rw [box,Fintype.prod_sum_type]
  rfl

omit [Fintype D] in
theorem box_sub (R : D → D → ℝ) (e : Ω ≃ L) (x y : L → D) :
    box Ω R (x ∘ e) (y ∘ e) = box L R x y :=
  Equiv.prod_comp e (fun i => R (x i) (y i))

def Dot (R : D → D → ℝ) : Prop :=
  ∀ i j, ∑ k, R k i * R k j = if i = j then 1 else 0

theorem orth (Ω : Type) [Fintype Ω] (h : Dot R) : Iso (box Ω R) := by
  apply from_dot
  intro i j
  simp only [box,← prod_mul_distrib]
  have t := Fintype.prod_sum (κ:=fun _ : Ω => D) (fun u k => R k (i u)*R k (j u))
  rw [← t]
  simp_rw [show ∀ u, ∑ k, R k (i u)*R k (j u) = if i u = j u then 1 else 0 from
    fun u => h (i u) (j u)]
  rw [prod_boole]
  simp [funext_iff]

theorem reassign (e : Ω ≃ L) (T : (Ω → D) → ℝ) (x : L → D) :
    act (box L R) (changeSlots e T) x =
    changeSlots e (act (box Ω R) T) x := by
  rw [act,← Equiv.sum_comp (e.arrowCongr (Equiv.refl D))]
  unfold changeSlots act
  refine sum_congr rfl fun i _ => ?_
  have eq : e.arrowCongr (Equiv.refl D) i ∘ e = i := by
    funext z; change i (e.symm (e z)) = i z;rw [e.symm_apply_apply]
  rw [← box_sub R e,eq]

theorem renamed_shift (e : Ω ≃ L) {T : (Ω → D) → ℝ} (h : Shift R T δ) :
    Shift R (changeSlots e T) δ := by
  unfold Shift
  simp_rw [reassign e T]
  exact (change_norm e (fun x => T x - act (box Ω R) T x)).le.trans h

theorem doubled_shift {T : (Option Ω → D) → ℝ} (ortho : Dot R) (n : normSq T = 1)
    (h : Shift R T δ) :
    Shift R (double T) (2 * Real.sqrt (Fintype.card D) * δ) := by
  let : DecidableEq (Option Ω) := fun i j => Classical.propDecidable (i = j)
  let : DecidableEq (Ω ⊕ Ω) := fun i j => Classical.propDecidable (i = j)
  have a := factor (box Ω R) R (box (Option Ω) R) (extra Ω D)
    (fun i j k l => box_more R i k j l) T
  have b := factor (box Ω R) (box Ω R) (box (Ω ⊕ Ω) R) (stack Ω D)
    (fun i j k l => box_pair R i j k l) (double T)
  rw [Shift,← measure _ (extra Ω D)] at h
  have h' : mass (fun i j => flatten T i j - rotate (box Ω R) R (flatten T) i j) ≤ δ^2 := by
    refine le_trans (Eq.le ?_) h
    exact congrArg mass (funext fun i => funext fun j =>
      congrArg (fun t => flatten T i j - t) (a i j).symm)
  have k := stable (orth Ω ortho) (from_dot R ortho) (flatten T)
    ((flat_mass T).trans n) h'
  rw [Shift,← measure _ (stack Ω D)]
  refine le_trans (Eq.le ?_) k.2
  exact congrArg mass (funext fun i => funext fun j =>
    congrArg (fun t => double T (stack Ω D (i,j)) - t) (b i j))

variable [Nonempty D] {b : ℝ}
theorem renamed_sizes (e : Ω ≃ L) {X : (Ω → D) → ℝ} {n : ℕ} (h : Sizes X n a) :
    Sizes (changeSlots e X) n a := by
  intro p hi
  exact change_holds e p (h _ ((change_count e p).trans hi))

theorem four {T : (Ω → D) → ℝ} (hΩ : Fintype.card Ω = 4) (n : normSq T = 1)
    (hp : 0 ≤ a) (hq : 0 ≤ b) (s : Sizes T 1 a) (c : Sizes T 2 b) :
    ∃ W : (Fin 6 → D) → ℝ, normSq W = 1 ∧
      Sizes W 1 ((Fintype.card D:ℝ)*(a*a)) ∧ Sizes W 2 ((Fintype.card D:ℝ)*(b*a)) ∧
      ∀ R δ, Dot R → Shift R T δ → Shift R W (2*Real.sqrt (Fintype.card D)*δ) := by
  let e : Ω ≃ Option (Fin 3) := Fintype.equivOfCardEq (by simp [hΩ])
  have q := (change_norm e T).trans n
  obtain ⟨w,m,x,y⟩ := four_to_six (Fintype.card_fin 3)
    q hp hq (renamed_sizes e s) (renamed_sizes e c)
  let u : Fin 3 ⊕ Fin 3 ≃ Fin 6 := Fintype.equivOfCardEq (w.trans (Fintype.card_fin 6).symm)
  refine ⟨_,(change_norm u _).trans m,renamed_sizes u x,renamed_sizes u y,?_⟩
  exact fun _ _ hR z => renamed_shift u (doubled_shift hR q (renamed_shift e z))

theorem three {T : (Ω → D) → ℝ} (hΩ : Fintype.card Ω = 3) (n : normSq T = 1)
    (hp : 0 ≤ a) (s : Sizes T 1 a) :
    let d : ℝ := Fintype.card D
    ∃ W : (Fin 6 → D) → ℝ, normSq W = 1 ∧
      All W (d^3*a^4) ∧ ∀ R δ, Dot R → Shift R T δ → Shift R W (4*d*δ) := by
  intro d
  let e : Ω ≃ Option (Fin 2) := Fintype.equivOfCardEq (by simp [hΩ])
  let f : Fin 2 ⊕ Fin 2 ≃ Option (Fin 3) := Fintype.equivOfCardEq (by simp)
  have q := (change_norm e T).trans n
  obtain ⟨w,m,x⟩ := three_to_six (Fintype.card_fin 2) q hp (renamed_sizes e s) f
  let u : Fin 3 ⊕ Fin 3 ≃ Fin 6 := Fintype.equivOfCardEq (w.trans (Fintype.card_fin 6).symm)
  rw [show d^3*a^4 = d*(d*(a*a)*(d*(a*a))) by ring]
  refine ⟨_,(change_norm u _).trans m,renamed x u,?_⟩
  intro R δ hR z
  have z₁ := renamed_shift f (doubled_shift hR q (renamed_shift e z))
  have z₂ := doubled_shift hR ((change_norm f _).trans (double_mass q)) z₁
  have eq : 4*d*δ = 2*Real.sqrt d*(2*Real.sqrt d*δ) := by
    rw [show 2*Real.sqrt d*(2*Real.sqrt d*δ) = 4*(Real.sqrt d)^2*δ by ring,
      Real.sq_sqrt (show 0 ≤ d by unfold d; positivity)]
  rw [eq]
  exact renamed_shift u z₂

end Growth.SlotAction
end

/- Spectral coordinates of an arbitrary real rectangular array.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SpectralList
open Finset Join LinkRotation SlotAction
open scoped Classical
set_option maxHeartbeats 420000

variable {A B : Type} [Fintype A] [Fintype B] {X : A → B → ℝ}
  {L : A → ℝ} {V R : A → A → ℝ} {b c : ℝ}

def swap (V : A → A → ℝ) (i j : A) := V j i

structure Spec (X : A → B → ℝ) (L : A → ℝ) (V : A → A → ℝ) : Prop where
  rows : Dot (swap V)
  cols : Dot V
  nn : ∀ i, 0 ≤ L i
  eig : ∀ i j, act (gram X) (V i) j = L i * V i j

open Matrix in
theorem spectrum (X : A → B → ℝ) : ∃ L V, Spec X L V := by
  let Y : Matrix A B ℝ := Matrix.of X
  let M := Y * Yᴴ
  have m : ∀ i j, M i j = gram X i j := by
    intro i j
    simp [M,Y,Matrix.mul_apply,Join.gram]
  have u : M.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  let w := u.isHermitian.eigenvectorUnitary
  let W : Matrix A A ℝ := w
  refine ⟨u.isHermitian.eigenvalues,fun i j => W j i,?_,?_,u.eigenvalues_nonneg,?_⟩
  · intro i j
    have z : star W * W = 1 := w.property.1
    simpa [swap,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply] using
      congrArg (fun M : Matrix A A ℝ => M i j) z
  · intro i j
    have z : W * star W = 1 := w.property.2
    simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply] using
      congrArg (fun M : Matrix A A ℝ => M i j) z
  · intro i j
    simp only [act,← m]
    exact congrFun (u.isHermitian.mulVec_eigenvectorBasis i) j

theorem left (h : Dot R) (x : A → ℝ) (i : A) :
    act (swap R) (act R x) i = x i := by
  simp only [act,swap,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul,h i]

theorem isometry (h : Dot R) : Iso R := from_dot _ h

theorem rows_unit (h : Spec X L V) (i : A) : ∑ j, V i j ^ 2 = 1 := by
  simpa [swap,sq] using h.rows i i

theorem recover (h : Spec X L V) (i j : A) :
    gram X i j = ∑ a, L a * V a i * V a j := by
  have eq := left h.cols (gram X i) j
  have p (a : A) : act V (gram X i) a = L a * V a i := by
    rw [← h.eig,act,act]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [← eq]
  simp only [act,swap] at p ⊢
  simp_rw [p,mul_comm (V _ j)]

theorem total (h : Spec X L V) : ∑ i, L i = mass X := by
  have m : mass X = ∑ i, gram X i i := by simp only [gram,mass,sq]
  rw [m]
  simp_rw [recover h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← sq,← mul_sum,rows_unit h,mul_one]

end Growth.SpectralList
end

/- Pigeonhole version of a spectral gap cut, including empty spectra.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SpectralWindow
open Finset
open scoped Classical
set_option maxHeartbeats 360000

variable {A : Type} [Fintype A] {L : A → ℝ} {b g : ℝ} {s : Finset A}

structure Window (L : A → ℝ) (s : Finset A) (b g : ℝ) : Prop where
  large : ∀ i ∈ s, b ≤ L i
  small : ∀ j ∉ s, L j ≤ b + (Fintype.card A:ℝ) * g
  gap : ∀ i ∈ s, ∀ j ∉ s, g ≤ L i - L j

theorem empty_interval (L : A → ℝ) (b : ℝ) (hg : 0 < g) :
    ∃ t : Fin (Fintype.card A+1), ∀ j, L j ≤ b + (t.val:ℝ)*g ∨
      b + ((t.val:ℝ)+1)*g ≤ L j := by
  by_contra! h
  choose f h₁ h₂ using h
  have eq (i j : Fin (Fintype.card A+1)) (w : f i = f j) : i.val ≤ j.val := by
    by_contra! k
    have e : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt k
    have p := h₁ i
    rw [w] at p
    exact (not_lt_of_ge (add_le_add_right (mul_le_mul_of_nonneg_right e hg.le) b))
      (p.trans (h₂ j))
  have a := Fintype.card_le_of_injective f (fun i j w =>
    Fin.ext (le_antisymm (eq i j w) (eq j i w.symm)))
  rw [Fintype.card_fin] at a
  exact Nat.not_succ_le_self _ a

theorem exists_window (L : A → ℝ) (b : ℝ) (hg : 0 < g) :
    ∃ s, Window L s b g := by
  obtain ⟨t,h⟩ := empty_interval L b hg
  refine ⟨univ.filter fun i => b+((t.val:ℝ)+1)*g ≤ L i,?_,?_,?_⟩
  · intro i u
    exact (le_add_of_nonneg_right (by positivity)).trans (mem_filter.mp u).2
  · intro j v
    have p := (h j).resolve_right (fun k => v (mem_filter.mpr ⟨mem_univ _,k⟩))
    have e : (t.val:ℝ) ≤ Fintype.card A := by exact_mod_cast Nat.le_of_lt_succ t.isLt
    exact p.trans (add_le_add_right (mul_le_mul_of_nonneg_right e hg.le) _)
  · intro i u j v
    have p := (h j).resolve_right (fun k => v (mem_filter.mpr ⟨mem_univ _,k⟩))
    linarith only [(mem_filter.mp u).2,p]

theorem rank (w : Window L s b g) (nn : ∀ i, 0 ≤ L i) :
    (s.card:ℝ)*b ≤ ∑ i, L i := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum w.large).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => nn i)

end Growth.SpectralWindow
end

/- Splitting the Gram matrix. The factors share a single coordinate
   system even when an upper or lower space is zero. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SpectralFactors
open Finset Join LinkRotation SlotAction SpectralList SpectralWindow
open scoped Classical
set_option maxHeartbeats 420000

variable {A B : Type} [Fintype A] [Fintype B] {X : A → B → ℝ}
  {L : A → ℝ} {V : A → A → ℝ} {b c g : ℝ} {s : Finset A}

def high (L : A → ℝ) (s : Finset A) (i : A) := if i ∈ s then L i else 0
def low (L : A → ℝ) (s : Finset A) (i : A) := if i ∈ s then 0 else L i
def factor (V : A → A → ℝ) (L : A → ℝ) (x i : A) :=
  Real.sqrt (L i) * V i x

omit [Fintype A] in
theorem nonneg (p : ∀ i, 0 ≤ L i) (s : Finset A) :
    (∀ i, 0 ≤ high L s i) ∧ ∀ i, 0 ≤ low L s i := by
  constructor <;> intro i <;> simp only [high,low] <;> split <;> simp [p]

omit [Fintype A] in
theorem add (L : A → ℝ) (s : Finset A) (i : A) :
    high L s i + low L s i = L i := by by_cases a : i ∈ s <;> simp [high,low,a]

theorem sum_high (h : Spec X L V) (s : Finset A) :
    ∑ i, high L s i ≤ mass X := by
  rw [← total h]
  refine sum_le_sum fun i _ => ?_
  exact (le_add_of_nonneg_right ((nonneg h.nn s).2 i)).trans_eq (add L s i)

theorem levels (w : Window L s b g) (hb : 0 < b) (hg : 0 < g) :
    (∀ i, 0 < high L s i → b ≤ high L s i) ∧
    (∀ j, low L s j ≤ b + (Fintype.card A:ℝ) * g) := by
  constructor
  · intro i
    by_cases p : i ∈ s
    · simpa [high,p] using fun _ : 0 < L i => w.large i p
    · simp [high,p]
  · intro i
    unfold low
    split
    · positivity
    · exact w.small i ‹_›

theorem size (h : Spec X L V) (w : Window L s b g) (hb : 0 < b)
    (n : mass X ≤ 1) : (s.card:ℝ) ≤ 1/b :=
  (le_div_iff₀ hb).mpr ((rank w h.nn).trans ((total h).le.trans n))

theorem formula (p : ∀ i, 0 ≤ L i) (V : A → A → ℝ) (x y : A) :
    gram (factor V L) x y = ∑ i, L i * V i x * V i y := by
  refine sum_congr rfl fun i _ => ?_
  unfold factor
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (p _),mul_assoc]

theorem split (h : Spec X L V) (s : Finset A) (x y : A) :
    gram X x y = gram (factor V (high L s)) x y + gram (factor V (low L s)) x y := by
  rw [formula (nonneg h.nn s).1,formula (nonneg h.nn s).2,← sum_add_distrib,recover h]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul,← add_mul,add]

theorem cut (q : Dot (SpectralList.swap V)) (p : ∀ i, 0 ≤ L i) (t : ∀ i, L i ≤ c) :
    Cut (factor V L) c := by
  intro u
  let z := fun i => Real.sqrt (L i) * u i
  have e (i : A) : ∑ j, factor V L i j * u j = act (SpectralList.swap V) z i := by
    refine sum_congr rfl fun j _ => ?_
    unfold factor SpectralList.swap z
    ring
  simp_rw [e,sq]
  rw [isometry q z z,mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold z
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (p i)]
  exact mul_le_mul_of_nonneg_right (t _) (mul_self_nonneg _)

theorem low_cut (h : Spec X L V) (w : Window L s b g) (hb : 0 < b) (hg : 0 < g) :
    Cut (factor V (low L s)) (b + (Fintype.card A:ℝ) * g) :=
  cut h.rows (nonneg h.nn s).2 (levels w hb hg).2

theorem zero (h : Spec X L V) {i x : A} (p : L i ≠ 0) (u : ∀ j, X x j = 0) :
    V i x = 0 := by
  have a := (h.eig i x).symm
  simp [act,gram,u] at a
  exact a.resolve_left p

theorem high_zero (h : Spec X L V) (s : Finset A) {x : A} (u : ∀ j, X x j = 0) (i : A) :
    factor V (high L s) x i = 0 := by
  by_cases p : L i = 0
  · simp [factor,high,p]
  simp [factor,zero h p u]

end Growth.SpectralFactors
end

/- Covariance cuts respect the action up to an explicit error across
   the spectral gap. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SpectralMotion
open Finset Join LinkRotation SlotAction SpectralList SpectralWindow
open scoped Classical
set_option maxHeartbeats 460000

variable {A B : Type} [Fintype A] [Fintype B] {X : A → B → ℝ}
  {L : A → ℝ} {V R : A → A → ℝ} {S : B → B → ℝ} {b g δ : ℝ} {s : Finset A}

theorem delta_at_most (X Y : A → B → ℝ) (hx : mass X ≤ 1) (hy : mass Y ≤ 1) :
    mass (fun i j => gram X i j - gram Y i j) ≤
      4 * mass (fun i j => X i j - Y i j) := by
  let V := fun i j => X i j - Y i j
  let n := fun (Z : A → B → ℝ) i => ∑ j, (Z i j)^2
  have est (i j : A) :
      (gram X i j - gram Y i j)^2 ≤ 2*(n V i*n X j + n Y i*n V j) := by
    have eq : gram X i j - gram Y i j =
      (∑ e, V i e * X j e) + ∑ e, Y i e * V j e := by
      rw [gram,gram,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun e _ => by unfold V; ring
    have b := sum_mul_sq_le_sq_mul_sq univ (V i) (X j)
    have c := sum_mul_sq_le_sq_mul_sq univ (Y i) (V j)
    rw [eq]
    unfold n
    nlinarith only [b,c,sq_nonneg ((∑ e, V i e * X j e)-(∑ e, Y i e * V j e))]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => est i j) ?_
  simp only [← mul_sum, sum_add_distrib, ← sum_mul]
  change 2 * (mass V * mass X + mass Y * mass V) ≤ 4 * mass V
  nlinarith only [mul_le_of_le_one_right (mass_pos V) hx,
    mul_le_of_le_one_left (mass_pos V) hy]


theorem transfer (R : A → A → ℝ) (M : A → A → ℝ) (h : Iso R) (x : A → ℝ) :
    act (rotate R R M) (act R x) = act R (act M x) := by
  funext i
  change ∑ j, act R (row R M i) j * act R x j = _
  rw [h]
  simp only [row,act,sum_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

theorem test (M : A → A → ℝ) (u v : A → ℝ)
    (p : ∑ i, u i ^ 2 = 1) (q : ∑ i, v i ^ 2 = 1) :
    (∑ i, u i * act M v i)^2 ≤ mass M := by
  refine (sum_mul_sq_le_sq_mul_sq univ u (act M v)).trans ?_
  rw [p,one_mul]
  exact sum_le_sum fun i _ => (sum_mul_sq_le_sq_mul_sq univ (M i) v).trans_eq
    (by rw [q,mul_one])

theorem exchange (X : A → B → ℝ) (u v : A → ℝ) :
    ∑ i, u i * act (gram X) v i = ∑ j, act (gram X) u j * v j := by
  simp only [act,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : gram X j i = gram X i j :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  ring

def entry (V R : A → A → ℝ) (i j : A) := act V (act R (V j)) i

theorem identity (h : Spec X L V) (r : Iso R) (i j : A) :
    (L i - L j) * entry V R i j =
    ∑ k, V i k * act (fun a d => gram X a d - rotate R R (gram X) a d)
      (act R (V j)) k := by
  have sub (k : A) : act (fun a d => gram X a d - rotate R R (gram X) a d)
      (act R (V j)) k = act (gram X) (act R (V j)) k -
        act (rotate R R (gram X)) (act R (V j)) k := by
    simp only [act,sub_mul,sum_sub_distrib]
  simp_rw [sub,mul_sub]
  rw [sum_sub_distrib,exchange,transfer _ _ r]
  have q (k : A) : act R (act (gram X) (V j)) k = L j * act R (V j) k := by
    change (∑ d, R k d * act (gram X) (V j) d) = L j * ∑ d, R k d * V j d
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by rw [h.eig];ring
  rw [entry,act,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [h.eig,q]
  ring

theorem estimate (h : Spec X L V) (r : Iso R) (i j : A) :
    ((L i-L j) * entry V R i j)^2 ≤
      mass (fun a d => gram X a d - rotate R R (gram X) a d) := by
  rw [identity h r]
  apply test _ _ _ (rows_unit h _)
  simp only [sq]
  rw [r (V j) (V j)]
  simpa only [sq] using rows_unit h j

theorem error (h : Spec X L V) (r : Iso R) (l : Iso S) (n : mass X ≤ 1)
    (d : mass (fun i j => X i j - rotate R S X i j) ≤ δ^2) (i j : A) :
    ((L i-L j)*entry V R i j)^2 ≤ 4*δ^2 := by
  refine (estimate h r i j).trans ?_
  rw [← contraction R l X]
  exact (delta_at_most X _ n ((rotate_energy r l X).le.trans n)).trans
    (mul_le_mul_of_nonneg_left d (by norm_num))

def Stable (V : A → A → ℝ) (s : Finset A) (R : A → A → ℝ) (η : ℝ) :=
  ∀ i j, (i ∈ s → j ∉ s) → (i ∉ s → j ∈ s) → |entry V R i j| ≤ η

theorem stable (h : Spec X L V) (r : Iso R) (l : Iso S) (n : mass X ≤ 1)
    (d : mass (fun i j => X i j - rotate R S X i j) ≤ δ^2)
    (w : Window L s b g) (hg : 0 < g) :
    Stable V s R (2*|δ|/g) := by
  intro i j p q
  have a : g ≤ |L i - L j| := by
    by_cases t : i ∈ s
    · exact (w.gap i t j (p t)).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (w.gap j (q t) i t).trans (le_abs_self _)
  rw [le_div_iff₀ hg,mul_comm]
  refine (mul_le_mul_of_nonneg_right a (abs_nonneg _)).trans ?_
  rw [← abs_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow (2:ℝ),sq_abs]
  norm_num
  exact error h r l n d i j

end Growth.SpectralMotion
end

/- Recording vectors jointly on selected coordinates, with an exact
   cardinality bound and no nonemptiness assumption on the index set.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.RecordList
open Finset
open scoped Classical
set_option maxHeartbeats 390000

variable {A I D : Type} [Fintype A] [Fintype I] {n : ℕ} {a b : ℝ}

theorem largest {C : Type} [Fintype C] [Nonempty C] (l : Finset D) (f : D → C) :
    ∃ s : Finset D, s ⊆ l ∧ l.card ≤ Fintype.card C * s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
  let part := fun c => l.filter fun i => f i = c
  obtain ⟨c,h,m⟩ := exists_max_image univ (fun c => (part c).card) univ_nonempty
  refine ⟨part c,filter_subset _ _,?_,fun i a j b =>
    (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm⟩
  have p : l.card = ∑ x, (part x).card :=
    card_eq_sum_card_fiberwise (f:=f) (fun i _ => mem_univ _)
  rw [p]
  refine (sum_le_sum m).trans_eq ?_
  simp

def cell (n : ℕ) (a : ℝ) : Fin (2*n+1) :=
  ⟨min ⌊(a+1)*n⌋₊ (2*n),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem exact_cell (n : ℕ) (h : |a| ≤ 1) : (cell n a).val = ⌊(a+1)*n⌋₊ := by
  have t : 0 ≤ (a+1)*n :=
    mul_nonneg (by linarith [(abs_le.mp h).1]) (by positivity)
  have p := (Nat.floor_le t).trans
    (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp h).2] : a+1 ≤ 2) (Nat.cast_nonneg n))
  exact min_eq_left (by exact_mod_cast p)

theorem close (hn : 0 < n) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (c : cell n a = cell n b) :
    |a-b| ≤ 1/(n:ℝ) := by
  have z := congrArg Fin.val c
  rw [exact_cell n ha,exact_cell n hb] at z
  have u := Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp ha).1] : 0 ≤ a+1) (Nat.cast_nonneg n))
  have v := Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp hb).1] : 0 ≤ b+1) (Nat.cast_nonneg n))
  have p := Nat.lt_floor_add_one ((a+1)*n)
  have q := Nat.lt_floor_add_one ((b+1)*n)
  rw [z] at u p
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n),
    ← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul]
  rw [abs_le]
  constructor <;> linarith only [u,v,p,q]

theorem record (l : Finset D) (x : D → I → A → ℝ) (hn : 0 < n)
    (h : ∀ i ∈ l, ∀ j k, |x i j k| ≤ 1) :
    ∃ s : Finset D, s ⊆ l ∧ l.card ≤ (2*n+1)^(Fintype.card I*Fintype.card A)*s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, ∀ a b, |x i a b - x j a b| ≤ 1/(n:ℝ) := by
  let code : D → I × A → Fin (2*n+1) := fun i u => cell n (x i u.1 u.2)
  obtain ⟨s,v,z,u⟩ := largest l code
  refine ⟨s,v,?_,?_⟩
  · simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] using z
  · intro i p j q a b
    exact close hn (h i (v p) _ _) (h j (v q) _ _) (congrFun (u _ p _ q) (a,b))

end Growth.RecordList
end

/- Selecting one cell fixes a whole list of prescribed vectors in
   a spectral subspace, with a separate estimate for leakage.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FreezeList
open Finset Join LinkRotation SlotAction SpectralList SpectralMotion
open scoped Classical
set_option maxHeartbeats 440000

variable {A J D : Type} [Fintype A] [Fintype J] {V R : A → A → ℝ}
  {x y : A → ℝ} {s : Finset A} {η δ : ℝ}

def InSpace (V : A → A → ℝ) (s : Finset A) (x : A → ℝ) :=
  (∑ i, x i ^ 2) ≤ 1 ∧ ∀ i ∉ s, act V x i = 0

def distance (x y : A → ℝ) := ∑ i, (x i - y i)^2

def price (A : Type) [Fintype A] (δ η : ℝ) :=
  (Fintype.card A:ℝ) * (δ^2 + 4*((Fintype.card A:ℝ)*η)^2)

theorem energy (r : Iso R) (x : A → ℝ) :
    ∑ i, act R x i ^ 2 = ∑ i, x i ^ 2 := by
  simpa only [sq] using r x x

theorem bounded (v : Dot V) (r : Iso R) (u : InSpace V s x) (i : A) :
    |act V (act R x) i| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  refine (single_le_sum (f:=fun i => act V (act R x) i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans ?_
  rw [energy (isometry v),energy r]
  exact u.1

theorem coords (v : Dot V) (R : A → A → ℝ) (x : A → ℝ) (i : A) :
    act V (act R x) i = ∑ j, entry V R i j * act V x j := by
  have e (y : A → ℝ) :
      act V (act R (act (SpectralList.swap V) y)) i = ∑ j, entry V R i j * y j := by
    simp only [entry,act,SpectralList.swap,mul_sum,sum_mul]
    rw [sum_comm (f:=fun j k => ∑ m, V i k * (R k m * V j m) * y j)]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have z : act (SpectralList.swap V) (act V x) = x := funext (left v x)
  exact (congrArg (fun y => act V (act R y) i) z).symm.trans (e (act V x))

theorem leak (v : Dot V) (u : InSpace V s x) (h : Stable V s R η) (p : 0 ≤ η)
    {i : A} (a : i ∉ s) :
    |act V (act R x) i| ≤ (Fintype.card A:ℝ)*η := by
  rw [coords v,← nsmul_eq_mul,← card_univ,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases z : j ∈ s
  · have t : |act V x j| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs,one_pow]
      refine (single_le_sum (f:=fun j => act V x j ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ j)).trans ?_
      rw [energy (isometry v)]
      exact u.1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) t).trans (h i j (fun k => (a k).elim) (fun _ => z))
  · simpa only [u.2 _ z,mul_zero,abs_zero] using p

theorem conserve (h : Iso R) (x y : A → ℝ) : distance (act R x) (act R y) = distance x y := by
  simpa only [distance,act,mul_sub,sum_sub_distrib] using energy h (fun i => x i-y i)

theorem nearby (v : Dot V) (u : InSpace V s x) (p : 0 ≤ η)
    {S : A → A → ℝ} (h : Stable V s R η) (l : Stable V s S η)
    (close : ∀ i ∈ s, |act V (act R x) i - act V (act S x) i| ≤ δ) :
    distance (act R x) (act S x) ≤ price A δ η := by
  rw [← conserve (isometry v),distance,price,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  by_cases a : i ∈ s
  · have q := pow_le_pow_left₀ (abs_nonneg _) (close i a) 2
    rw [sq_abs] at q
    exact q.trans (le_add_of_nonneg_right (by positivity))
  · have q := (abs_sub _ _).trans (add_le_add (leak v u h p a) (leak v u l p a))
    rw [← two_mul] at q
    have m := pow_le_pow_left₀ (abs_nonneg _) q 2
    rw [sq_abs,mul_pow (2:ℝ),show (2:ℝ)^2 = 4 by norm_num] at m
    exact m.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem joint (v : Dot V) (U : J → A → ℝ) (u : ∀ j, InSpace V s (U j))
    {n : ℕ} (hn : 0 < n) (p : 0 ≤ η) (l : Finset D) (W : D → A → A → ℝ)
    (r : ∀ i ∈ l, Iso (W i)) (m : ∀ i ∈ l, Stable V s (W i) η) :
    ∃ t : Finset D, t ⊆ l ∧ l.card ≤ (2*n+1)^(Fintype.card J*s.card)*t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, ∀ k, distance (act (W i) (U k)) (act (W j) (U k)) ≤
        price A (1/(n:ℝ)) η := by
  let recs := fun i k (a : s) => act V (act (W i) (U k)) a
  obtain ⟨t,f,g,h⟩ := RecordList.record l recs hn
    (fun i z k a => bounded v (r i z) (u k) a)
  rw [Fintype.card_coe] at g
  refine ⟨t,f,g,?_⟩
  intro i a j b k
  exact nearby v (u k) p (m i (f a)) (m j (f b)) fun p z => h i a j b k ⟨p,z⟩

end Growth.FreezeList
end

/- Freezing the high space of a covariance. One arbitrary signed
   combination costs one row of records, the full basis costs the
   square of the rank. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FreezeHigh
open Finset Join LinkRotation SpectralList SpectralWindow SpectralFactors
open SpectralMotion FreezeList
open scoped Classical
set_option maxHeartbeats 440000

variable {A B D : Type} [Fintype A] [Fintype B] {X : A → B → ℝ}
  {L : A → ℝ} {V : A → A → ℝ} {b g δ : ℝ} {s : Finset A} {n : ℕ}
  {l : Finset D} {W : D → A → A → ℝ} {Z : D → B → B → ℝ}

def combination (V : A → A → ℝ) (L σ : A → ℝ) (i : A) :=
  ∑ j, σ j * factor V L i j

theorem as_action (V : A → A → ℝ) (L σ : A → ℝ) :
    combination V L σ = act (SpectralList.swap V) (fun i => σ i * Real.sqrt (L i)) := by
  funext i
  refine sum_congr rfl fun j _ => ?_
  unfold factor SpectralList.swap
  ring

theorem combined_mass (h : Spec X L V) (p : A → ℝ) (u : ∀ i, 0 ≤ p i)
    {σ : A → ℝ} (w : ∀ i, σ i ^ 2 = 1) :
    ∑ i, combination V p σ i ^ 2 = ∑ i, p i := by
  rw [as_action,energy (isometry h.rows)]
  exact sum_congr rfl fun i _ => by rw [mul_pow,w,one_mul,Real.sq_sqrt (u i)]

theorem combined (h : Spec X L V) (t : mass X ≤ 1) (s : Finset A)
    {σ : A → ℝ} (w : ∀ i, σ i ^ 2 = 1) :
    InSpace V s (combination V (high L s) σ) := by
  refine ⟨?_,?_⟩
  · rw [combined_mass h _ (nonneg h.nn s).1 w]
    exact (sum_high h _).trans t
  · intro i a
    rw [as_action]
    have q := left h.rows (fun j => σ j * Real.sqrt (high L s j)) i
    simpa only [high,a,ite_false,Real.sqrt_zero,mul_zero] using! q

theorem axis (h : Spec X L V) {i : A} (w : i ∈ s) : InSpace V s (V i) := by
  refine ⟨(rows_unit h i).le,?_⟩
  intro j n
  have f : j ≠ i := fun k => n (k.symm ▸ w)
  simpa [SpectralList.swap,act,f] using h.rows j i

structure Family (X : A → B → ℝ) (l : Finset D)
    (W : D → A → A → ℝ) (Z : D → B → B → ℝ) (δ : ℝ) : Prop where
  unit : mass X ≤ 1
  first : ∀ i ∈ l, Iso (W i)
  second : ∀ i ∈ l, Iso (Z i)
  moved : ∀ i ∈ l, mass (fun a d => X a d - rotate (W i) (Z i) X a d) ≤ δ^2

def Small (W : D → A → A → ℝ) (t : Finset D) (x : A → ℝ) (a : ℝ) :=
  ∀ i ∈ t, ∀ j ∈ t, distance (act (W i) x) (act (W j) x) ≤ a

def fee (A : Type) [Fintype A] (n : ℕ) (δ g : ℝ) :=
  price A (1/(n:ℝ)) (2*|δ|/g)

theorem all_stable (f : Family X l W Z δ) (h : Spec X L V)
    (u : Window L s b g) (hg : 0 < g) :
    ∀ i ∈ l, Stable V s (W i) (2*|δ|/g) := fun i p =>
  stable h (f.first i p) (f.second i p) f.unit (f.moved i p) u hg

theorem one (f : Family X l W Z δ) (h : Spec X L V)
    (u : Window L s b g) (hg : 0 < g) (hn : 0 < n)
    {x : A → ℝ} (v : InSpace V s x) :
    ∃ t : Finset D, t ⊆ l ∧ l.card ≤ (2*n+1)^s.card*t.card ∧
      Small W t x (fee A n δ g) := by
  obtain ⟨t,a,z,r⟩ := joint h.cols (fun _ : Unit => x) (fun _ => v)
    hn (by positivity) l W f.first (all_stable f h u hg)
  exact ⟨t,a,by simpa using z,fun i p j q => r i p j q ()⟩

theorem signed (f : Family X l W Z δ) (h : Spec X L V)
    (u : Window L s b g) (hg : 0 < g) (hn : 0 < n)
    {σ : A → ℝ} (w : ∀ i, σ i ^ 2 = 1) :
    ∃ t : Finset D, t ⊆ l ∧ l.card ≤ (2*n+1)^s.card*t.card ∧
      Small W t (combination V (high L s) σ) (fee A n δ g) :=
  one f h u hg hn (combined h f.unit s w)

theorem basis (f : Family X l W Z δ) (h : Spec X L V)
    (u : Window L s b g) (hg : 0 < g) (hn : 0 < n) :
    ∃ t : Finset D, t ⊆ l ∧ l.card ≤ (2*n+1)^(s.card^2)*t.card ∧
      ∀ i, 0 < high L s i → Small W t (V i) (fee A n δ g) := by
  obtain ⟨t,a,z,r⟩ := joint h.cols (fun i : s => V i) (fun i => axis h i.property)
    hn (by positivity) l W f.first (all_stable f h u hg)
  refine ⟨t,a,by simpa [sq] using z,?_⟩
  intro i w
  have k : i ∈ s := by
    by_contra n
    simp [high,n] at w
  exact fun j p m q => r j p m q ⟨i,k⟩

theorem relative {t : Finset D} {x : A → ℝ} {a : ℝ} (h : Small W t x a)
    {i j : D} (p : i ∈ t) (q : j ∈ t) (r : Iso (W i)) {R : A → A → ℝ}
    (e : ∀ y, act (W i) (act R y) = act (W j) y) :
    distance x (act R x) ≤ a := by
  rw [← conserve r,e]
  exact h i p j q

end Growth.FreezeHigh
end

/- Growth project. Orthogonality of different subsets in the
   signed sampling expansion. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SubsetNoise
open Finset BGT.Gap.Power.Rotations.Sketch
set_option maxHeartbeats 440000

variable {I M D A : Type} [Fintype I] [DecidableEq I] [Fintype M] [Nonempty M]
  [DecidableEq M] [Fintype D] [DecidableEq D] [Fintype A] [Nonempty A]

def error (u : Table M D) (a b : D) := gram u a b - diag a b

theorem center (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (a b : D) :
    (univ.expect fun u : Table M D => error u a b) = 0 := by
  simp [error,expect_sub_distrib,mean_gram]

theorem double_mean (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (a b c d : D) :
    (univ.expect fun u : Table M D => error u a b * error u c d) = cov M a b c d := by
  simp only [error,sub_mul,mul_sub,expect_sub_distrib,cov]
  rw [← expect_mul,← mul_expect,mean_gram,mean_gram,expect_const univ_nonempty]
  ring

def pad (s : Finset I) (f : s → A → ℝ) (i : I) (x : A) :=
  if h : i ∈ s then f ⟨i,h⟩ x else 1

omit [Fintype A] [Nonempty A] in
theorem fill (s : Finset I) (f : s → A → ℝ) (x : I → A) :
    (∏ i : s, f i (x i)) = ∏ i, pad s f i (x i) := by
  rw [← prod_subset (subset_univ s) (f:=fun i => pad s f i (x i))
    (fun _ _ h => by simp [pad,h])]
  rw [prod_subtype s (fun i => Iff.rfl) (fun i => pad s f i (x i))]
  exact prod_congr rfl fun i _ => by simp [pad,i.property]

theorem partial_mean (s : Finset I) (f : s → A → ℝ) :
    (univ.expect fun u : I → A => ∏ i : s, f i (u i)) = ∏ i : s, univ.expect (f i) := by
  simp_rw [fill s f]
  rw [mean_prod]
  rw [← prod_subset (subset_univ s) (f:=fun i => univ.expect (pad s f i))
    (fun _ _ h => by unfold pad; simp [h])]
  rw [prod_subtype s (fun i => Iff.rfl) (fun i => univ.expect (pad s f i))]
  exact prod_congr rfl fun i _ => by unfold pad; simp [i.property]

omit [Nonempty A] in
theorem disjoint_aux (s t : Finset I) (f : s → A → ℝ) (g : t → A → ℝ)
    (u : ∀ x, univ.expect (f x) = 0) (i : I) (p : i ∈ s) (q : i ∉ t) :
    (univ.expect fun w : I → A => (∏ x : s, f x (w x)) * ∏ y : t, g y (w y)) = 0 := by
  simp_rw [fill s f,fill t g,← prod_mul_distrib]
  rw [mean_prod (fun k a => pad s f k a * pad t g k a)]
  refine prod_eq_zero (mem_univ i) ?_
  simp [pad,p,q,u]

omit [Nonempty A] in
theorem disjoint {s t : Finset I} (f : s → A → ℝ) (g : t → A → ℝ)
    (u : ∀ x, univ.expect (f x) = 0) (v : ∀ x, univ.expect (g x) = 0)
    (h : s ≠ t) :
    (univ.expect fun w : I → A => (∏ x : s, f x (w x)) * ∏ y : t, g y (w y)) = 0 := by
  by_cases hs : s ⊆ t
  · obtain ⟨i,p,q⟩ := not_subset.mp (fun hh => h (Subset.antisymm hs hh))
    simp_rw [mul_comm (∏ x : s, f x _)]
    exact disjoint_aux t s g f v i p q
  · obtain ⟨i,p,q⟩ := not_subset.mp hs
    exact disjoint_aux s t f g u i p q

abbrev Cell (s : Finset I) (D : Type) := (s → D) × (s → D)

def dNoise (s : Finset I) (x : Cell s D) (w : I → Table M D) :=
  ∏ i : s, error (w i) (x.1 i) (x.2 i)

def kNoise (M : Type) [Fintype M] [DecidableEq M] (s : Finset I) (x y : Cell s D) :=
  ∏ i : s, cov M (x.1 i) (x.2 i) (y.1 i) (y.2 i)

theorem across (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {s t : Finset I} (x : Cell s D) (y : Cell t D) (h : s ≠ t) :
    (univ.expect fun w : I → Table M D => dNoise s x w * dNoise t y w) = 0 :=
  disjoint (fun i u => error u (x.1 i) (x.2 i)) (fun i u => error u (y.1 i) (y.2 i))
    (fun _ => center M _ _) (fun _ => center M _ _) h

theorem block (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {s : Finset I} (x y : Cell s D) :
    (univ.expect fun w : I → Table M D => dNoise s x w * dNoise s y w) = kNoise M s x y := by
  simp only [dNoise,← prod_mul_distrib,kNoise]
  rw [partial_mean s (fun i u => error u (x.1 i) (x.2 i) * error u (y.1 i) (y.2 i))]
  exact prod_congr rfl fun _ _ => double_mean M _ _ _ _

omit [Fintype I] [DecidableEq I] in
theorem kernel_comm (M : Type) [Fintype M] [DecidableEq M]
    {s : Finset I} (x y : Cell s D) :
    kNoise M s x y = kNoise M s y x :=
  prod_congr rfl fun _ _ => cov_symm M _ _ _ _

omit [Fintype I] [DecidableEq I] in
theorem kernel_nonneg (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {s : Finset I} (x y : Cell s D) : 0 ≤ kNoise M s x y :=
  prod_nonneg fun _ _ => cov_nonneg M _ _ _ _

omit [Fintype I] in
theorem kernel_sum (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {s : Finset I} (x : Cell s D) :
    (∑ y, kNoise M s x y) ≤ (2/(Fintype.card M:ℝ))^s.card := by
  have eq : ∑ y, kNoise M s x y =
      ∏ i : s, ∑ c, ∑ d, cov M (x.1 i) (x.2 i) c d := by
    rw [Fintype.sum_prod_type]
    let g := fun i : s => fun c => ∑ d, cov M (x.1 i) (x.2 i) c d
    rw [Fintype.prod_sum (κ:=fun _ : s => D) g]
    refine sum_congr rfl fun c _ => ?_
    exact (Fintype.prod_sum (κ:=fun _ : s => D)
      (fun i d => cov M (x.1 i) (x.2 i) (c i) d)).symm
  rw [eq]
  refine (prod_le_prod₀ (g:=fun _ : s => 2 / (Fintype.card M:ℝ))
    ?_ ?_).trans_eq (by simp [div_pow])
  · exact fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => cov_nonneg M _ _ _ _
  · exact fun _ _ => cov_sum M _ _

omit [Nonempty A] in
theorem schur (K : A → A → ℝ) (v : A → ℝ) {c : ℝ}
    (hp : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) (h : ∀ i, ∑ j, K i j ≤ c) :
    (∑ i, ∑ j, K i j * (v i * v j)) ≤ c * ∑ i, v i^2 := by
  let R := ∑ i, ∑ j, K i j * (v i)^2
  have line : R ≤ c * ∑ i, v i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)
  have hR : (∑ i, ∑ j, K i j * (v j)^2) = R := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]
  have aux : (∑ i, ∑ j, K i j * (v i * v j)) ≤
      (∑ i, ∑ j, K i j * (v i)^2) / 2 + (∑ i, ∑ j, K i j * (v j)^2)/2 := by
    simp only [sum_div]
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    nlinarith only [mul_nonneg (hp i j) (sq_nonneg (v i - v j))]
  simp only [hR] at aux
  change _ ≤ R/2+R/2 at aux
  linarith only [aux,line]

def output (s : Finset I) (v : Cell s D → ℝ) (u : I → Table M D) :=
  ∑ x, dNoise s x u * v x

theorem mul_output (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {s t : Finset I}
    (v : Cell s D → ℝ) (w : Cell t D → ℝ) :
    (univ.expect fun u : I → Table M D => output s v u * output t w u) =
    ∑ x, ∑ y, (univ.expect fun u : I → Table M D => dNoise s x u * dNoise t y u) *
      (v x * w y) := by
  simp only [output,sum_mul_sum,expect_sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [expect_mul]
  exact expect_congr rfl fun _ _ => by ring

theorem orthogonal (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {s t : Finset I}
    (v : Cell s D → ℝ) (w : Cell t D → ℝ) (h : s ≠ t) :
    (univ.expect fun u : I → Table M D => output s v u * output t w u) = 0 := by
  rw [mul_output]
  simp [across M _ _ h]

theorem variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {s : Finset I}
    (v : Cell s D → ℝ) :
    (univ.expect fun u : I → Table M D => output s v u ^ 2) ≤
    (2/(Fintype.card M:ℝ))^s.card * ∑ x, (v x)^2 := by
  simp only [sq,mul_output,block M]
  simpa only [sq] using schur (kNoise M s) v (kernel_nonneg M) (kernel_comm M) (kernel_sum M)

theorem all_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (L : Finset (Finset I)) (v : ∀ s : Finset I, Cell s D → ℝ) :
    (univ.expect fun u : I → Table M D => (∑ s ∈ L, output s (v s) u)^2) ≤
      ∑ s ∈ L, (2/(Fintype.card M:ℝ))^s.card * ∑ x, (v s x)^2 := by
  simp only [sq (∑ s ∈ L, _),sum_mul_sum,expect_sum_comm]
  refine sum_le_sum fun s hs => ?_
  rw [sum_eq_single_of_mem s hs (fun t _ ht => orthogonal M _ _ ht.symm)]
  exact (by simpa only [sq] using variance M (v s))

omit [Nonempty A] in
theorem vector_variance (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (L : Finset (Finset I)) (v : ∀ s : Finset I, A → Cell s D → ℝ) :
    (univ.expect fun u : I → Table M D =>
      ∑ a, (∑ s ∈ L, output s (v s a) u)^2) ≤
      ∑ s ∈ L, (2/(Fintype.card M:ℝ))^s.card * ∑ a, ∑ x, (v s a x)^2 := by
  rw [expect_sum_comm]
  refine (sum_le_sum fun a _ => all_variance M L (fun s => v s a)).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun _ _ => by rw [mul_sum]

end Growth.SubsetNoise
end

/- Growth project. A signed sampling error represented as a difference
   of two positive matrices. The sum has bounded mean. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.NoiseFrame
open Finset BGT.Gap.Power.Rotations.Sketch SubsetNoise
set_option maxHeartbeats 500000

variable {I M D : Type} [Fintype I] [DecidableEq I] [Fintype M] [Nonempty M]
  [DecidableEq M] [Fintype D] [DecidableEq D]

def sign (j : M ⊕ D) : ℝ := Sum.elim (fun _ => 1) (fun _ => -1) j

def row (u : Table M D) (j : M ⊕ D) (a : D) : ℝ :=
  Sum.elim (fun m => signAt u (m,a) / Real.sqrt (Fintype.card M))
    (fun i => diag i a) j

omit [DecidableEq M] [Nonempty M] [Fintype M] [Fintype D] [DecidableEq D] in
theorem abs_sign (j : M ⊕ D) : |sign j| = 1 := by
  cases j <;> simp [sign]

omit [DecidableEq M] [Nonempty M] [Fintype D] in
theorem sign_row (u : Table M D) (a b : D) :
    ∑ m, row u (Sum.inl m) a * row u (Sum.inl m) b = gram u a b := by
  simp only [row,Sum.elim_inl,div_mul_div_comm,← sq,Real.sq_sqrt (Nat.cast_nonneg _),
    ← sum_div, gram]

theorem diag_row (a b : D) : ∑ i, diag i a * diag i b = diag a b := by
  simp [BGT.Gap.Power.Rotations.Sketch.diag,eq_comm]

omit [DecidableEq M] [Nonempty M] in
theorem positive (u : Table M D) (a b : D) :
    ∑ j, row u j a * row u j b = gram u a b + diag a b := by
  rw [Fintype.sum_sum_type,sign_row]
  exact congrArg (_ + ·) (diag_row a b)

omit [DecidableEq M] [Nonempty M] in
theorem signed (u : Table M D) (a b : D) :
    ∑ j, sign j * (row u j a * row u j b) = error u a b := by
  rw [Fintype.sum_sum_type]
  simp only [sign,Sum.elim_inl,Sum.elim_inr,one_mul,neg_mul,sum_neg_distrib]
  rw [sign_row]
  exact congrArg (gram u a b + - ·) (diag_row a b)

theorem mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b : D) :
    (univ.expect fun u : Table M D => ∑ j, row u j a * row u j b) = 2 * diag a b := by
  simp only [positive,expect_add_distrib,mean_gram,two_mul,expect_const univ_nonempty]

abbrev Columns (s : Finset I) (M D : Type) := s → M ⊕ D

def frame {s : Finset I} (u : I → Table M D) (j : Columns s M D) (x : s → D) :=
  ∏ i : s, row (u i) (j i) (x i)

def parity {s : Finset I} (j : Columns s M D) :=
  ∏ i, sign (j i)

omit [Fintype I] [DecidableEq I] [DecidableEq M] [Nonempty M] [Fintype M] [Fintype D] [DecidableEq D] in
theorem abs_parity {s : Finset I} (j : Columns s M D) : |parity j| = 1 := by
  simp [parity,abs_prod,abs_sign]

omit [Fintype I] [Nonempty M] [DecidableEq M] in
theorem product {s : Finset I} (u : I → Table M D) (x y : s → D) :
    ∑ j : Columns s M D, frame u j x * frame u j y =
    ∏ i : s, ∑ l, row (u i) l (x i) * row (u i) l (y i) := by
  simp only [frame,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : s => M ⊕ D)
    (fun i j => row (u i) j (x i) * row (u i) j (y i))).symm

omit [Fintype I] [Nonempty M] [DecidableEq M] in
theorem product_error {s : Finset I} (u : I → Table M D) (x y : s → D) :
    ∑ j : Columns s M D, parity j * (frame u j x * frame u j y) = dNoise s (x,y) u := by
  simp only [frame,parity,← prod_mul_distrib,dNoise,← signed]
  exact (Fintype.prod_sum (κ:=fun _ : s => M ⊕ D)
    (fun i j => sign j * (row (u i) j (x i) * row (u i) j (y i)))).symm

omit [Fintype I] [Fintype D] [DecidableEq I] in
theorem diag_prod {s : Finset I} (x y : s → D) :
    ∏ i, diag (x i) (y i) = diag x y := by
  unfold BGT.Gap.Power.Rotations.Sketch.diag
  rw [prod_boole]
  simp [funext_iff]

theorem isometric (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {s : Finset I}
    (x y : s → D) :
    (univ.expect fun u : I → Table M D => ∑ j : Columns s M D, frame u j x * frame u j y) =
      2^s.card * diag x y := by
  simp_rw [product]
  let f := fun i : s => fun w : Table M D => ∑ j, row w j (x i) * row w j (y i)
  rw [partial_mean s f]
  have q (i : s) : univ.expect (f i) = 2 * diag (x i) (y i) := mean M _ _
  simp only [q,prod_mul_distrib,diag_prod,prod_const,card_univ,Fintype.card_coe]

def component {s : Finset I} (u : I → Table M D) (j : Columns s M D) (v : (s → D) → ℝ) :=
  ∑ x, frame u j x * v x

omit [Fintype I] [Nonempty M] [DecidableEq M] in
theorem organize {s : Finset I} (u : I → Table M D) (v w : (s → D) → ℝ)
    (g : Columns s M D → ℝ) :
    (∑ j, g j * (component u j v * component u j w)) =
    ∑ p : Cell s D, (∑ j, g j * (frame u j p.1 * frame u j p.2)) * (v p.1 * w p.2) := by
  rw [Fintype.sum_prod_type]
  simp only [component,sum_mul_sum]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype I] [Nonempty M] [DecidableEq M] in
theorem split {s : Finset I} (u : I → Table M D) (v w : (s → D) → ℝ) :
    (∑ j, parity j * (component u j v * component u j w)) =
      output s (fun p => v p.1 * w p.2) u := by
  rw [organize]
  unfold output
  exact sum_congr rfl fun p _ => by rw [product_error]

theorem squared (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {s : Finset I} (v : (s → D) → ℝ) :
    (univ.expect fun u : I → Table M D => ∑ j, component u j v ^ 2) =
      2^s.card * (∑ x, (v x)^2) := by
  have q (u : I → Table M D) :
      (∑ j, component u j v ^ 2) =
        ∑ p : Cell s D, (∑ j, frame u j p.1 * frame u j p.2) * (v p.1 * v p.2) := by
    simpa only [one_mul,sq] using organize u v v (fun _ => 1)
  simp only [q,expect_sum_comm,← expect_mul]
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [← expect_sum_comm,isometric]
  simp [BGT.Gap.Power.Rotations.Sketch.diag,sq]
end Growth.NoiseFrame
end
