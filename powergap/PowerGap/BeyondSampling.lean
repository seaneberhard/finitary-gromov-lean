/- Growth project. Trace estimates by duality on the output indices
   of the signed sampling test. Apache-2.0. -/
module
public import PowerGap.BeyondSpectral

@[expose] public noncomputable section
namespace Growth.Nuclear
open Finset BGT.Gap.Power.Rotations.Sketch SubsetNoise NoiseFrame Join
set_option maxHeartbeats 545000

variable {I D M A Z : Type} [Fintype I] [DecidableEq I] [Fintype M] [Nonempty M]
  [DecidableEq M] [Fintype D] [DecidableEq D] [Fintype A] [Fintype Z]
  {K : A × A → ℝ} {s : Finset I}

def Test (K : A × A → ℝ) : Prop := Cut (fun i j => K (i,j)) 1
def pairing (K X : A × A → ℝ) := ∑ p, K p * X p
def sq (x : A → ℝ) := ∑ i, x i ^ 2

theorem rank_one (h : Test K) (x y : A → ℝ) :
    |pairing K (fun p => x p.1 * y p.2)| ≤ (sq x + sq y)/2 := by
  let w := fun i => ∑ j, K (i,j) * y j
  have c : sq w ≤ sq y := (h y).trans_eq (one_mul _)
  have b := sum_mul_sq_le_sq_mul_sq univ x w
  have eq : pairing K (fun p => x p.1 * y p.2) = ∑ i, x i * w i := by
    rw [pairing,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    unfold w
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have nx : 0 ≤ sq x := sum_nonneg fun _ _ => sq_nonneg _
  have ny : 0 ≤ sq y := sum_nonneg fun _ _ => sq_nonneg _
  rw [eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine b.trans ((mul_le_mul_of_nonneg_left c nx).trans ?_)
  nlinarith only [sq_nonneg (sq x - sq y)]

theorem matrix_cost (h : Test K) : sq K ≤ (Fintype.card A:ℝ) := by
  classical
  have column (j : A) : ∑ i, K (i,j) ^ 2 ≤ 1 := by
    simpa using h (fun k => if k = j then 1 else 0)
  rw [sq,Fintype.sum_prod_type,sum_comm]
  exact (sum_le_sum fun j _ => column j).trans_eq (by simp)

theorem pairing_sq (h : Test K) (x : A × A → ℝ) :
    (pairing K x)^2 ≤ (Fintype.card A:ℝ)*sq x :=
  (sum_mul_sq_le_sq_mul_sq _ K x).trans (mul_le_mul_of_nonneg_right
    (matrix_cost h) (sum_nonneg fun _ _ => sq_nonneg _))

def fee (v w : A → (s → D) → ℝ) :=
  (∑ i, (sq (v i) + sq (w i))) / 2

def entry (v w : A → (s → D) → ℝ) (p : A × A) (x : Cell s D) :=
  v p.1 x.1 * w p.2 x.2

def bound (u : I → Table M D) (v w : A → (s → D) → ℝ) :=
  ∑ j : Columns s M D, (sq (fun i => component u j (v i)) +
     sq (fun i => component u j (w i))) / 2

omit [Fintype I] [Nonempty M] [DecidableEq M] in
theorem charge (h : Test K) (u : I → Table M D) (v w : A → (s → D) → ℝ) :
    |pairing K (fun p => output s (entry v w p) u)| ≤ bound u v w := by
  let F := fun j : Columns s M D => fun p : A × A =>
    component u j (v p.1) * component u j (w p.2)
  have eq (p : A × A) :
      output s (entry v w p) u = ∑ j : Columns s M D, parity j * F j p :=
    (NoiseFrame.split u (v p.1) (w p.2)).symm
  rw [pairing]
  simp only [eq,mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have r : ∑ p, K p * (parity j * F j p) = parity j * pairing K (F j) := by
    rw [pairing,mul_sum]
    exact sum_congr rfl fun p _ => by ring
  rw [r,abs_mul,abs_parity,one_mul]
  exact rank_one h (fun i => component u j (v i)) (fun i => component u j (w i))

theorem frame_cost (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (v : A → (s → D) → ℝ) :
    (univ.expect fun u : I → Table M D => ∑ j : Columns s M D,
        sq (fun i => component u j (v i))) = 2^s.card * ∑ i, sq (v i) := by
  simp only [sq]
  have eq (u : I → Table M D) :
      (∑ j, ∑ i, component u j (v i)^2) = ∑ i, ∑ j, component u j (v i)^2 := sum_comm
  simp_rw [eq]
  rw [expect_sum_comm,mul_sum]
  exact sum_congr rfl fun i _ => squared M (v i)

theorem expectation (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (v w : A → (s → D) → ℝ) :
    (univ.expect fun u : I → Table M D => bound u v w) = 2^s.card * fee v w := by
  simp only [bound,fee,← sum_div,← expect_div,sum_add_distrib,expect_add_distrib,
    frame_cost M]
  ring

def terms (v w : Z → A → (s → D) → ℝ) (p : A × A) (x : Cell s D) :=
  ∑ z, entry (v z) (w z) p x

def bill (v w : Z → A → (s → D) → ℝ) := ∑ z, fee (v z) (w z)
def payment (u : I → Table M D) (v w : Z → A → (s → D) → ℝ) :=
  ∑ z, bound u (v z) (w z)

omit [Fintype I] [Nonempty M] [DecidableEq M] in
theorem all_charge (h : Test K) (u : I → Table M D) (v w : Z → A → (s → D) → ℝ) :
    |pairing K (fun p => output s (terms v w p) u)| ≤ payment u v w := by
  have play (p : A × A) : output s (terms v w p) u =
      ∑ z, output s (entry (v z) (w z) p) u := by
    simp only [output,terms,mul_sum]
    exact sum_comm
  rw [pairing]
  simp only [play,mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun z _ => charge h u (v z) (w z)

theorem all_expect (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (v w : Z → A → (s → D) → ℝ) :
    (univ.expect fun u : I → Table M D => payment u v w) = 2^s.card * bill v w := by
  simp only [payment,expect_sum_comm,expectation M,bill,mul_sum]

omit [Fintype I] [DecidableEq D] in
theorem positive_bill (v w : Z → A → (s → D) → ℝ) : 0 ≤ bill v w := by
  unfold bill fee sq
  positivity

omit [Fintype I] [Nonempty M] [DecidableEq M] in
theorem positive_payment (u : I → Table M D) (v w : Z → A → (s → D) → ℝ) :
    0 ≤ payment u v w := by
  unfold payment bound sq
  positivity

omit [Fintype I] [DecidableEq D] in
theorem diagonal (v : Z → A → (s → D) → ℝ) :
    bill v v = ∑ a, ∑ x, terms v v (a,a) (x,x) := by
  unfold bill fee terms entry sq
  have t (i : A) :
      (∑ x, ∑ z, v z i x * v z i x) = ∑ z, ∑ x, v z i x * v z i x := sum_comm
  simp_rw [t]
  rw [sum_comm (f:=fun i z => ∑ x, v z i x * v z i x)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_add_distrib]
  simp only [pow_two]
  ring

end Growth.Nuclear
end


/- Growth project. Mixed trace and squared norm estimate for independent
   sign samples. Each set of repeated inputs has its own splitting.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MixedCost
open Finset BGT.Gap.Power.Rotations.Sketch SubsetNoise Nuclear
set_option maxHeartbeats 450000

variable {I D M A J : Type} [Fintype I] [DecidableEq I] [Fintype M] [Nonempty M]
  [DecidableEq M] [Fintype D] [DecidableEq D] [Fintype A] [Fintype J] [Nonempty J]
  {K : A × A → ℝ} {Z : Finset I → Type} [∀ s, Fintype (Z s)]

abbrev Pieces (I A D : Type) := ∀ s : Finset I, A × A → Cell s D → ℝ
abbrev Factors (A D : Type) (Z : Finset I → Type) :=
  ∀ s : Finset I, Z s → A → (s → D) → ℝ

def sumOut (L : Finset (Finset I)) (B : Pieces I A D) (u : I → Table M D) (p : A × A) :=
  ∑ s ∈ L, output s (B s p) u

def averageFee (L : Finset (Finset I)) (v w : Factors A D Z) :=
  ∑ s ∈ L, 2^s.card * bill (v s) (w s)

def varianceFee (M : Type) [Fintype M] (L : Finset (Finset I)) (B : Pieces I A D) :=
  ∑ s ∈ L, (2/(Fintype.card M:ℝ))^s.card * ∑ p, Nuclear.sq (B s p)

def budget (M : Type) [Fintype M] (L : Finset (Finset I))
    (v w : Factors A D Z) (B : Pieces I A D) :=
  averageFee L v w + Real.sqrt ((Fintype.card A:ℝ) * varianceFee M L B)

def majorant (L : Finset (Finset I)) (v w : Factors A D Z) (B : Pieces I A D)
    (u : I → Table M D) :=
  (∑ s ∈ L, payment u (v s) (w s)) + Real.sqrt ((Fintype.card A:ℝ) * Nuclear.sq (sumOut L B u))

omit [Fintype I] [Nonempty M] [DecidableEq M] in
theorem controls (L : Finset (Finset I)) (v w : Factors A D Z) {B C : Pieces I A D}
    (e : ∀ s ∈ L, ∀ p x, C s p x = terms (v s) (w s) p x + B s p x)
    (u : I → Table M D) (h : Test K) :
    |pairing K (sumOut L C u)| ≤ majorant L v w B u := by
  have eq (p : A × A) : sumOut L C u p =
      (∑ s ∈ L, output s (terms (v s) (w s) p) u) + sumOut L B u p := by
    rw [sumOut,sumOut,← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    simp only [output,e s hs,mul_add,sum_add_distrib]
  rw [pairing]
  simp only [eq,mul_add,sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simp only [mul_sum]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun s _ => all_charge h u (v s) (w s)
  · exact Real.abs_le_sqrt (pairing_sq h _)

omit [Fintype I] [Nonempty M] [DecidableEq M] in
theorem nonnegative (L : Finset (Finset I)) (v w : Factors A D Z) (B : Pieces I A D)
    (u : I → Table M D) : 0 ≤ majorant L v w B u :=
  add_nonneg (sum_nonneg fun _ _ => positive_payment _ _ _) (Real.sqrt_nonneg _)

theorem mean_sqrt (f : J → ℝ) (h : ∀ i, 0 ≤ f i) :
    (univ.expect fun i => Real.sqrt (f i))^2 ≤ univ.expect f := by
  have d := expect_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℝ)) (fun i => Real.sqrt (f i))
  simpa only [one_mul,one_pow,expect_const univ_nonempty,Real.sq_sqrt (h _)] using d

theorem expect_majorant (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (L : Finset (Finset I)) (v w : Factors A D Z) (B : Pieces I A D) :
    (univ.expect fun u : I → Table M D => majorant L v w B u) ≤ budget M L v w B := by
  unfold majorant budget averageFee
  rw [expect_add_distrib,expect_sum_comm]
  refine add_le_add (le_of_eq (sum_congr rfl fun _ _ => all_expect M _ _)) ?_
  apply Real.le_sqrt_of_sq_le
  let F := fun u : I → Table M D => (Fintype.card A:ℝ)*Nuclear.sq (sumOut L B u)
  refine (mean_sqrt F (fun _ => by unfold F Nuclear.sq; positivity)).trans ?_
  unfold F
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (vector_variance M L B) (by positivity)

theorem mixed (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (L : Finset (Finset I)) (v w : Factors A D Z) {B C : Pieces I A D}
    (e : ∀ s ∈ L, ∀ p x, C s p x = terms (v s) (w s) p x + B s p x)
    (K : (I → Table M D) → A × A → ℝ) (h : ∀ u, Test (K u)) :
    (univ.expect fun u => |pairing (K u) (sumOut L C u)|) ≤ budget M L v w B :=
  (expect_le_expect (fun u _ => controls L v w e u (h u))).trans (expect_majorant M L v w B)

theorem jointly (f g : J → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (af : univ.expect f ≤ p) (ag : univ.expect g ≤ q) :
    ∃ i, f i ≤ 2*p ∧ g i ≤ 2*q := by
  obtain ⟨i,r⟩ := mean_witness (fun i => q*f i + p*g i)
  rw [expect_add_distrib,← mul_expect,← mul_expect] at r
  have a := mul_le_mul_of_nonneg_left af hq.le
  have b := mul_le_mul_of_nonneg_left ag hp.le
  refine ⟨i,le_of_mul_le_mul_left ?_ hq,le_of_mul_le_mul_left ?_ hp⟩
  · linarith only [r,a,b,mul_nonneg hp.le (hg i)]
  · linarith only [r,a,b,mul_nonneg hq.le (hf i)]

theorem choose (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (L : Finset (Finset I)) (v w : Factors A D Z) {B C : Pieces I A D}
    (e : ∀ s ∈ L, ∀ p x, C s p x = terms (v s) (w s) p x + B s p x)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (small : budget M L v w B ≤ p)
    (f : (I → Table M D) → ℝ) (nn : ∀ u, 0 ≤ f u) (m : univ.expect f ≤ q) :
    ∃ u, f u ≤ 2*q ∧ ∀ K, Test K → |pairing K (sumOut L C u)| ≤ 2*p := by
  obtain ⟨u,a,b⟩ := jointly (majorant L v w B) f hp hq (nonnegative L v w B) nn
    ((expect_majorant M L v w B).trans small) m
  exact ⟨u,b,fun _ h => (controls L v w e u h).trans a⟩

end Growth.MixedCost
end

/- Growth project. Expansion of a tensor product of masked
   signed Gram matrices. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SamplingExpansion
open Finset hiding diag
open BGT.Gap.Power.Rotations.Sketch SubsetNoise MixedCost Nuclear
set_option maxHeartbeats 450000

variable {I D M A : Type} [Fintype I] [DecidableEq I] [Fintype M]
  [Fintype D] [DecidableEq D] [Fintype A]
  {Z : Finset I → Type} [∀ s, Fintype (Z s)]

abbrev Back (s : Finset I) (D : Type) := {i // i ∉ s} → D

def merge (s : Finset I) (D : Type) : ((s → D) × Back s D) ≃ (I → D) where
  toFun := fun p i => if h : i ∈ s then p.1 ⟨i,h⟩ else p.2 ⟨i,h⟩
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
    by_cases h : i ∈ s
    · exact dite_eq_left h
    · exact dite_eq_right h

def masked (q : D → ℝ) (u : Table M D) (a b : D) :=
  q a * q b * error u a b + diag a b

def applyForm (T : A → (I → D) → ℝ) (E : I → D → D → ℝ) (p : A × A) :=
  ∑ x, ∑ y, (∏ i, E i (x i) (y i)) * (T p.1 x * T p.2 y)

def base (T : A → (I → D) → ℝ) (p : A × A) :=
  ∑ x, T p.1 x * T p.2 x

def factor (T : A → (I → D) → ℝ) (q : D → ℝ) (s : Finset I)
    (z : Back s D) (a : A) (x : s → D) :=
  (∏ i : s, q (x i)) * T a (merge s D (x,z))

def cuts (T : A → (I → D) → ℝ) (q : D → ℝ) : Pieces I A D :=
  fun s => terms (factor T q s) (factor T q s)


def field (s : Finset I) (q : D → ℝ) (u : I → Table M D) (x y : I → D) :=
  (∏ i ∈ s, q (x i) * q (y i) * error (u i) (x i) (y i)) *
  (∏ i ∈ univ \ s, diag (x i) (y i))


omit [Fintype D] in
theorem combinations (q : D → ℝ) (u : I → Table M D) (x y : I → D) :
    (∏ i, masked q (u i) (x i) (y i)) = ∑ s : Finset I, field s q u x y := by
  unfold masked field
  rw [prod_add, powerset_univ]

omit [Fintype D] [DecidableEq I] in
theorem identical (x y : I → D) :
    (∏ i, diag (x i) (y i)) = diag x y := by
  by_cases h : x = y
  · subst y; simp
  obtain ⟨i,t⟩ := Function.ne_iff.mp h
  rw [prod_eq_zero (mem_univ i) (by simp [diag,t])]
  simp [diag,h]

omit [Fintype D] in
theorem restrict (s : Finset I) (q : D → ℝ) (u : I → Table M D)
    (x y : s → D) (z t : Back s D) :
    field s q u (merge s D (x,z)) (merge s D (y,t)) =
      ((∏ i, q (x i)) * (∏ i, q (y i)) * dNoise s (x,y) u) * diag z t := by
  unfold field dNoise
  rw [prod_subtype s (fun i => Iff.rfl)]
  rw [prod_subtype (p:=fun i => i ∉ s) (univ \ s) (fun i => by simp)]
  rw [← identical z t,← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  · exact prod_congr rfl fun i _ => by simp [merge,i.property]
  · exact prod_congr rfl fun i _ => by simp [merge,i.property]

def contribution (T : A → (I → D) → ℝ) (q : D → ℝ) (u : I → Table M D)
    (p : A × A) (s : Finset I) :=
  ∑ x, ∑ y, field s q u x y * (T p.1 x * T p.2 y)

omit [Fintype A] in
theorem at_empty (T : A → (I → D) → ℝ) (q : D → ℝ) (u : I → Table M D)
    (p : A × A) : contribution T q u p ∅ = base T p := by
  simp only [contribution,field,prod_empty,sdiff_empty,one_mul,identical,base]
  simp [diag]

omit [Fintype A] in
theorem split_sum (T : A → (I → D) → ℝ) (q : D → ℝ) (u : I → Table M D)
    (p : A × A) (s : Finset I) :
    contribution T q u p s = output s (cuts T q s p) u := by
  unfold contribution output cuts terms entry
  rw [← (merge s D).sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [← (merge s D).sum_comp,Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [restrict]
  rw [sum_eq_single z]
  · rw [diag_self]
    unfold factor
    ring
  · intro t _ h
    simp [diag,Ne.symm h]
  · simp



def nonvoid (I : Type) [Fintype I] [DecidableEq I] := (univ : Finset (Finset I)).erase ∅

omit [Fintype A] in
theorem expand (T : A → (I → D) → ℝ) (q : D → ℝ) (u : I → Table M D) (p : A × A) :
    applyForm T (fun i => masked q (u i)) p - base T p =
      sumOut (nonvoid I) (cuts T q) u p := by
  have a : applyForm T (fun i => masked q (u i)) p = ∑ s : Finset I, contribution T q u p s := by
    simp only [applyForm,contribution,combinations,sum_mul]
    rw [sum_comm (s:=univ (α:=Finset I))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [a,← at_empty T q u p,← sum_erase_eq_sub (mem_univ ∅)]
  exact sum_congr rfl fun s _ => split_sum T q u p s

theorem sample (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (T : A → (I → D) → ℝ) (q : D → ℝ)
    (v w : Factors A D Z) (B : Pieces I A D)
    (e : ∀ s ∈ nonvoid I, ∀ p x, cuts T q s p x = terms (v s) (w s) p x + B s p x)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (small : budget M (nonvoid I) v w B ≤ r)
    (f : (I → Table M D) → ℝ) (nn : ∀ u, 0 ≤ f u) (m : univ.expect f ≤ t) :
    ∃ u, f u ≤ 2*t ∧ ∀ K, Test K →
      |pairing K (fun p => applyForm T (fun i => masked q (u i)) p - base T p)| ≤ 2*r := by
  simp_rw [expand]
  exact MixedCost.choose M _ v w e hr ht small f nn m

end Growth.SamplingExpansion
end

/- Growth project. A direct sum sign list with a deterministic block
   on the complementary coordinates. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.DirectSumList
open Finset hiding diag
open BGT.Gap.Power.Rotations.Sketch SubsetNoise MixedCost Nuclear SamplingExpansion
set_option maxHeartbeats 520000

variable {I D M A J E : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype J]
  [Fintype D] [DecidableEq D] [Fintype A] [Fintype E]
  {Z : Finset I → Type} [∀ s, Fintype (Z s)]

def Block (q : D → ℝ) := ∀ a, q a = 0 ∨ q a = 1

def list (q : D → ℝ) (u : Table M D) (j : M ⊕ D) (a : D) :=
  Sum.elim (fun m => q a * NoiseFrame.row u (Sum.inl m) a)
    (fun i => (1 - q a) * diag i a) j

def extend (q : D → ℝ) (η : ℝ) (u : Table M D) (j : (M ⊕ D) ⊕ D) (a : D) :=
  Sum.elim (fun m => list q u m a) (fun i => η * diag i a) j

def inner (L : J → D → ℝ) (a b : D) := ∑ j, L j a * L j b

theorem list_inner {q : D → ℝ} (h : Block q) (u : Table M D) (a b : D) :
    inner (list q u) a b = masked q u a b := by
  rw [inner,Fintype.sum_sum_type]
  simp only [list,Sum.elim_inl,Sum.elim_inr,
    mul_mul_mul_comm (q a) _ (q b),mul_mul_mul_comm (1-q a) _ (1-q b),
    ← mul_sum,NoiseFrame.sign_row,NoiseFrame.diag_row]
  unfold masked error
  by_cases e : a = b
  · subst b
    rcases h a with t|t <;> rw [t] <;> ring
  · simp [diag,e]

theorem extend_inner {q : D → ℝ} (h : Block q) (η : ℝ) (u : Table M D) (a b : D) :
    inner (extend q η u) a b = masked q u a b + η^2 * diag a b := by
  rw [inner,Fintype.sum_sum_type]
  simp only [extend,Sum.elim_inl,Sum.elim_inr,mul_mul_mul_comm η _ η,← mul_sum,
    NoiseFrame.diag_row,← _root_.sq η]
  rw [← list_inner h u a b]
  rfl

def action (T : A → (I → D) → ℝ) (L : I → J → D → ℝ) (a : A) (j : I → J) :=
  ∑ x, (∏ i, L i (j i) (x i)) * T a x

def front (T : A → (I → D) → ℝ) (L : I → J → D → ℝ) :=
  base (action T L)

omit [Fintype A] [DecidableEq D] in
theorem front_eq (T : A → (I → D) → ℝ) (L : I → J → D → ℝ) (p : A × A) :
    front T L p = applyForm T (fun i => inner (L i)) p := by
  simp only [front,base,action,sum_mul_sum,applyForm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_mul_mul_comm _ (T p.1 x) _ (T p.2 y),← sum_mul]
  simp only [inner,← prod_mul_distrib]
  rw [Fintype.prod_sum (κ:=fun _ : I => J)
    (fun i j => L i j (x i) * L i j (y i))]



def energy (T : A → (I → D) → ℝ) := ∑ a, base T (a,a)

omit [DecidableEq D] in
theorem energy_nn (T : A → (I → D) → ℝ) : 0 ≤ energy T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

omit [Fintype A] in
theorem list_form {q : D → ℝ} (h : Block q) (T : A → (I → D) → ℝ)
    (u : I → Table M D) (p : A × A) :
    front T (fun i => list q (u i)) p = applyForm T (fun i => masked q (u i)) p := by
  rw [front_eq]
  simp only [applyForm,list_inner h]

variable [Nonempty M] [DecidableEq M]

theorem expectation (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {q : D → ℝ} (h : Block q) (η : ℝ) (a b : D) :
    (univ.expect fun u : Table M D => inner (extend q η u) a b) = (1 + η^2) * diag a b := by
  simp only [extend_inner h,masked,expect_add_distrib,← mul_expect,center,expect_const univ_nonempty]
  ring

theorem product_mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {q : D → ℝ} (h : Block q) (η : ℝ) (x y : I → D) :
    (univ.expect fun u : I → Table M D => ∏ i, inner (extend q η (u i)) (x i) (y i)) =
      (1 + η^2)^Fintype.card I * diag x y := by
  rw [mean_prod (fun i w => inner (extend q η w) (x i) (y i))]
  simp only [expectation M h,prod_mul_distrib,identical,prod_const,card_univ]

omit [Fintype A] in
theorem padded_form (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {q : D → ℝ} (h : Block q) (η : ℝ) (T : A → (I → D) → ℝ) (p : A × A) :
    (univ.expect fun u : I → Table M D => front T (fun i => extend q η (u i)) p) =
      (1 + η^2)^Fintype.card I * base T p := by
  simp only [front_eq,applyForm,expect_sum_comm,← expect_mul,product_mean M h,base,mul_sum]
  simp [diag]

theorem padded_mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {q : D → ℝ} (h : Block q) (η : ℝ) (T : A → (I → D) → ℝ) :
    (univ.expect fun u : I → Table M D => energy (action T (fun i => extend q η (u i)))) =
      (1 + η^2)^Fintype.card I * energy T := by
  simp only [energy,expect_sum_comm,mul_sum]
  exact sum_congr rfl fun a _ => padded_form M h η T (a,a)


/-- The output tensor U for the energy can include output coordinates
removed from T in the test. -/
theorem sample_with_padding (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (T : A → (I → D) → ℝ) (U : E → (I → D) → ℝ) {q : D → ℝ} (h : Block q) (η : ℝ)
    (v w : Factors A D Z) (B : Pieces I A D)
    (e : ∀ s ∈ nonvoid I, ∀ p x, cuts T q s p x = terms (v s) (w s) p x + B s p x)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (small : budget M (nonvoid I) v w B ≤ r)
    (pad : (1 + η^2)^Fintype.card I * energy U ≤ t) :
    ∃ u : I → Table M D, energy (action U (fun i => extend q η (u i))) ≤ 2*t ∧
      ∀ K, Test K → |pairing K (fun p => front T (fun i => list q (u i)) p - base T p)| ≤ 2*r := by
  simp_rw [list_form h]
  exact sample M T q v w B e hr ht small _ (fun _ => energy_nn _) ((padded_mean M h η U).le.trans pad)

end Growth.DirectSumList
end

/- Growth project. Single-coordinate and full compressions of a
   tensor with arbitrary distinguished sets of slots. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SlotFilter
open Join CutSlots Finset SlotAction Doubling DirectSumList
open scoped Classical
set_option maxHeartbeats 425000

variable {Ω D : Type} [Fintype Ω] [Fintype D] {q p : D → ℝ}
  {a b : ℝ} {n : ℕ} {X : (Ω → D) → ℝ} {s : Ω → Prop}

def keep (q : D → ℝ) (x : Ω → D) := ∏ i, q (x i)
def compress (q : D → ℝ) (X : (Ω → D) → ℝ) (x : Ω → D) := keep q x * X x
def one (q : D → ℝ) (i : Ω) (X : (Ω → D) → ℝ) (x : Ω → D) := q (x i) * X x
def scaled (c : ℝ) (X : (Ω → D) → ℝ) (x : Ω → D) := c * X x

omit [Fintype D] in
theorem kept (h : Block q) (x : Ω → D) : keep q x = 0 ∨ keep q x = 1 := by
  by_cases t : ∃ i, q (x i) = 0
  · obtain ⟨i,b⟩ := t
    exact .inl (prod_eq_zero (mem_univ i) b)
  · exact .inr (prod_eq_one fun i _ => (h (x i)).resolve_left (fun z => t ⟨i,z⟩))

omit [Fintype D] in
theorem contains (h : Block q) {x : Ω → D} (t : keep q x = 1) (i : Ω) :
    q (x i) = 1 := by
  rcases h (x i) with f|f
  · exact (zero_ne_one ((prod_eq_zero (mem_univ i) (f:=fun j => q (x j)) f).symm.trans t)).elim
  · exact f

omit [Fintype D] in
theorem smaller (h : Block q) (k : ∀ x, q x = 1 → p x = 1) :
    compress q (compress p X) = compress q X := by
  funext x
  rcases kept h x with w|w
  · simp [compress,w]
  · have b : keep p x = 1 := prod_eq_one fun i _ => k _ (contains h w i)
    simp [compress,b]

omit [Fintype D] in
theorem absorbs (h : Block q) (i : Ω) : compress q (one q i X) = compress q X := by
  funext x
  rcases kept h x with w|w
  · simp [compress,w]
  · simp [compress,one,contains h w i]

omit [Fintype D] in
theorem piece (s : Ω → Prop) (x : Front s D) (y : Rear s D) :
    keep q (splice s D (x,y)) = keep q x * keep q y := by
  let f := fun i => q (splice s D (x,y) i)
  have t := Fintype.prod_subtype_mul_prod_subtype s f
  have u : ∀ i : Subtype s, f i.val = q (x i) := by
    intro i
    simp [f,splice,i.property]
  have v : ∀ i : {i // ¬s i}, f i.val = q (y i) := by
    intro i
    simp [f,splice,i.property]
  unfold keep
  rw [← t]
  simp only [u,v]

theorem preserved (h : Block q) (u : Holds X s a) (ha : 0 ≤ a) :
    Holds (compress q X) s a := by
  intro v
  let w := fun j => keep q j * v j
  have hw : ∑ j, (w j)^2 ≤ ∑ j, (v j)^2 := by
    refine sum_le_sum fun j _ => ?_
    rcases kept h j with x|x <;> simp [w,x,sq_nonneg]
  refine le_trans ?_ ((u w).trans (mul_le_mul_of_nonneg_left hw ha))
  refine sum_le_sum fun i _ => ?_
  rcases kept h i with x|x
  · simp [compress,piece,x,sq_nonneg]
  · simp only [compress,piece,x,one_mul,w]
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    ring

theorem sizes (h : Block q) (u : Sizes X n a) (ha : 0 ≤ a) :
    Sizes (compress q X) n a :=
  fun _ t => preserved h (u _ t) ha

theorem preserve_one (h : Block q) (ha : 0 ≤ a)
    (u : ∀ i : Ω, Holds (one q i X) (fun j => j = i) a) :
    Sizes (compress q X) 1 a := by
  intro s z
  have w : (univ.filter s).card = 1 := by rw [card_filter]; exact z
  obtain ⟨i,b⟩ := card_eq_one.mp w
  have e : s = fun j => j = i := by
    funext j
    exact propext (by simpa only [mem_filter,mem_univ,true_and,mem_singleton]
      using (show j ∈ univ.filter s ↔ j ∈ ({i}:Finset Ω) by rw [b]))
  rw [e,← absorbs h i]
  exact preserved h (u i) ha

theorem compress_norm (h : Block q) (X : (Ω → D) → ℝ) :
    normSq (compress q X) ≤ normSq X := by
  refine sum_le_sum fun x _ => ?_
  rcases kept h x with z|z <;> simp [compress,z,sq_nonneg]

theorem scaled_norm (c : ℝ) (X : (Ω → D) → ℝ) :
    normSq (scaled c X) = c^2 * normSq X := by
  simp only [scaled,normSq,mul_pow,mul_sum]

theorem scaled_hold (c : ℝ) (u : Holds X s a) : Holds (scaled c X) s (c^2*a) := by
  intro v
  refine le_trans ?_ (mul_assoc (c^2) a _).symm.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u v) (sq_nonneg _))
  simp only [scaled,mul_assoc,← mul_sum,mul_pow]
  exact le_rfl

theorem normalized (h : Sizes X n a) (ha : 0 ≤ a)
    (p : 0 < b) (t : b ≤ normSq X) :
    Sizes (scaled (Real.sqrt (normSq X))⁻¹ X) n (a/b) := by
  intro s w
  refine weaker (scaled_hold _ (h _ w)) ?_
  rw [inv_pow, Real.sq_sqrt (p.le.trans t), mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left ha p t

theorem unit (t : 0 < normSq X) : normSq (scaled (Real.sqrt (normSq X))⁻¹ X) = 1 := by
  rw [scaled_norm,inv_pow,Real.sq_sqrt t.le,inv_mul_cancel₀ t.ne']

end Growth.SlotFilter
end

/- Growth project. Narrowing every mask preserves all but an explicit
   part of a weighted trace. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TraceLoss
open Finset CutSlots SlotFilter DirectSumList Doubling SlotAction
open scoped Classical
set_option maxHeartbeats 430000

variable {D Ω J : Type} [Fintype D] [Fintype Ω] [Fintype J]
  {q p : D → ℝ} {L : J → ℝ} {U : J → (Ω → D) → ℝ}
  {a b r t z : ℝ}

def trace (L : J → ℝ) (U : J → (Ω → D) → ℝ) (q : D → ℝ) :=
  ∑ j, L j * normSq (compress q (U j))

def entry (L : J → ℝ) (U : J → (Ω → D) → ℝ) (i : Ω) (c : D) :=
  ∑ j, L j * ∑ x : Ω → D, (if x i = c then (U j x)^2 else 0)

def Marginal (q : D → ℝ) (L : J → ℝ) (U : J → (Ω → D) → ℝ) (a : ℝ) :=
  ∀ (i : Ω) (c : D), q c = 1 → entry L U i c ≤ a

def Nested (p q : D → ℝ) := ∀ c, p c = 1 → q c = 1

omit [Fintype D] in
theorem step (hp : Block p) (hq : Block q) (f : Nested p q) (c : D) :
    0 ≤ q c - p c := by
  rcases hp c with u|u
  · rcases hq c with v|v <;> norm_num [u,v]
  · rw [f c u,u,sub_self]

omit [Fintype D] in
theorem union (hp : Block p) (hq : Block q) (f : Nested p q) (x : Ω → D) :
    (keep q x)^2 - (keep p x)^2 ≤ ∑ i, (q (x i)-p (x i)) := by
  have w : 0 ≤ ∑ i, (q (x i)-p (x i)) := sum_nonneg fun i _ => step hp hq f _
  rcases kept hq x with k|k
  · simp only [k,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_sub]
    exact (neg_nonpos.mpr (sq_nonneg _)).trans w
  rcases kept hp x with u|u
  · have e : ∃ i, p (x i) = 0 := by
      by_contra z
      have z' : keep p x = 1 := prod_eq_one fun i _ =>
        (hp (x i)).resolve_left fun h => z ⟨i,h⟩
      exact zero_ne_one (u.symm.trans z')
    obtain ⟨i,h⟩ := e
    have m := single_le_sum (f:=fun i => q (x i)-p (x i))
      (fun _ _ => step hp hq f _) (mem_univ i)
    simpa only [k,u,h,contains hq k i,one_pow,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow] using m
  · simpa [k,u] using w

theorem single_tensor (hp : Block p) (hq : Block q) (f : Nested p q)
    (X : (Ω → D) → ℝ) :
    normSq (compress q X) - normSq (compress p X) ≤
      ∑ i, ∑ x, (q (x i) - p (x i)) * (X x)^2 := by
  rw [normSq,normSq,← sum_sub_distrib,sum_comm (f:=fun i x => (q (x i)-p (x i))*(X x)^2)]
  refine sum_le_sum fun x _ => ?_
  simp only [compress,mul_pow,← sub_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (union hp hq f x) (sq_nonneg _)

theorem tally (p q : D → ℝ) (i : Ω) (L : J → ℝ) (U : J → (Ω → D) → ℝ) :
    (∑ j, L j * ∑ x, (q (x i) - p (x i)) * (U j x)^2) =
      ∑ c, (q c - p c) * entry L U i c := by
  simp only [entry,mul_sum]
  rw [sum_comm (f:=fun c j => ∑ x, (q c-p c) * (L j * (if x i = c then (U j x)^2 else 0)))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (f:=fun c x => (q c-p c) * (L j * (if x i = c then (U j x)^2 else 0)))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x i)]
  · simp only [ite_true]
    ring
  · intro c _ e
    simp [Ne.symm e]
  · simp

theorem loss (hp : Block p) (hq : Block q) (f : Nested p q)
    (w : ∀ j, 0 ≤ L j) (c : Marginal q L U a) (ha : 0 ≤ a)
    (rank : ∑ v, (q v - p v) ≤ r) :
    trace L U q - trace L U p ≤ (Fintype.card Ω:ℝ) * (r*a) := by
  rw [trace,trace,← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine le_trans (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (single_tensor hp hq f (U j)) (w j)) ?_
  simp only [mul_sum (s:=(univ : Finset Ω))]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ => ?_) (show ∑ _ : Ω, r*a ≤ (Fintype.card Ω:ℝ)*(r*a) by simp)
  rw [tally]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right rank ha)
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  rcases hq v with y|y
  · have z : p v = 0 := (hp v).resolve_right fun b => zero_ne_one (y.symm.trans (f _ b))
    simp [y,z]
  · exact mul_le_mul_of_nonneg_left (c i v y) (step hp hq f v)

theorem survives (w : ∀ j, 0 ≤ L j) (m : ∑ j, L j ≤ 1)
    (v : 0 ≤ b) (h : b < trace L U p) :
    ∃ j, 0 < L j ∧ b < normSq (compress p (U j)) := by
  by_contra! z
  apply h.not_ge
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right m v).trans_eq (one_mul b))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rcases (w i).eq_or_lt with u|u
  · simp [← u]
  · exact mul_le_mul_of_nonneg_left (z i u) u.le

theorem selection (hp : Block p) (hq : Block q) (f : Nested p q)
    (w : ∀ j, 0 ≤ L j) (m : ∑ j, L j ≤ 1) (c : Marginal q L U a) (ha : 0 ≤ a)
    (rank : ∑ v, (q v - p v) ≤ r) (hb : 0 ≤ b)
    (big : b + (Fintype.card Ω:ℝ) * (r*a) < trace L U q) :
    ∃ j, 0 < L j ∧ b < normSq (compress p (U j)) :=
  survives w m hb (by linarith only [big,loss hp hq f w c ha rank])

end Growth.TraceLoss
end

/- Growth project. Displacement after compressing a tensor on
   every slot. A polynomial loss suffices for bounded orders. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MovingMask
open Join Finset LinkRotation CutSlots SlotAction SlotFilter TraceLoss DirectSumList
open scoped Classical
set_option maxHeartbeats 460000

variable {Ω D : Type} [Fintype Ω] [Fintype D] {p : D → ℝ}
  {R : D → D → ℝ} {δ η b : ℝ} {X : (Ω → D) → ℝ}

def Almost (p : D → ℝ) (R : D → D → ℝ) (η : ℝ) : Prop :=
  ∀ x y, p x ≠ p y → |R x y| ≤ η

def error (p : D → ℝ) (R : D → D → ℝ) (x y : Ω → D) :=
  (keep p x - keep p y) * box Ω R x y

def cost (Ω D : Type) [Fintype Ω] [Fintype D] (δ η : ℝ) :=
  2 * (δ^2 + ((Fintype.card (Ω → D):ℝ)*η)^2)

theorem row (h : Dot R) (i j : D) : |R i j| ≤ 1 := by
  have u := single_le_sum (f:=fun i => R i j * R i j)
    (fun _ _ => mul_self_nonneg _) (mem_univ i)
  rw [h j j,ite_eq_left rfl] at u
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow,sq]
  exact u

theorem smaller (h : Dot R) (x y : Ω → D) (i : Ω) :
    |box Ω R x y| ≤ |R (x i) (y i)| := by
  rw [box, Finset.abs_prod, ← prod_erase_mul _ _ (mem_univ i)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => row h _ _))

theorem pointwise (h : Dot R) (w : Block p) (l : Almost p R η) (v : 0 ≤ η)
    (x y : Ω → D) : |error p R x y| ≤ η := by
  by_cases e : keep p x = keep p y
  · simpa [error,e] using v
  have t : ∃ i, p (x i) ≠ p (y i) := by
    by_contra! z
    exact e (prod_congr rfl fun i _ => z i)
  obtain ⟨i,h'⟩ := t
  have c := (smaller h x y i).trans (l _ _ h')
  rw [error,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans c
  rcases kept w x with u|u <;> rcases kept w y with j|j <;> norm_num [u,j]

theorem size_error (h : Dot R) (w : Block p) (l : Almost p R η) (v : 0 ≤ η) :
    mass (error (Ω:=Ω) p R) ≤ ((Fintype.card (Ω → D):ℝ)*η)^2 := by
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (pointwise h w l v i j) 2)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem two (a c : ℝ) : (a+c)^2 ≤ 2*(a^2+c^2) := by
  nlinarith only [sq_nonneg (a-c)]

theorem formula (X : (Ω → D) → ℝ) (R : D → D → ℝ) (p : D → ℝ) (x : Ω → D) :
    compress p X x - act (box Ω R) (compress p X) x =
      compress p (fun u => X u - act (box Ω R) X u) x + act (error p R) X x := by
  simp only [act,compress,error,sub_mul,mul_sub,mul_sum,sum_sub_distrib,mul_assoc]
  have t : ∑ y, box Ω R x y * (keep p y * X y) =
      ∑ y, keep p y * (box Ω R x y * X y) := sum_congr rfl fun _ _ => by ring
  rw [t]
  ring

theorem moved (h : Dot R) (w : Block p) (l : Almost p R η) (v : 0 ≤ η)
    (n : normSq X ≤ 1) (u : Shift R X δ) :
    normSq (fun x => compress p X x - act (box Ω R) (compress p X) x) ≤
      cost Ω D δ η := by
  let Y := fun x => X x - act (box Ω R) X x
  have a : normSq (compress p Y) ≤ δ^2 := (compress_norm w Y).trans u
  have c : normSq (act (error p R) X) ≤ ((Fintype.card (Ω → D):ℝ)*η)^2 := by
    exact (cut_all (error p R) X).trans ((mul_le_of_le_one_right (mass_pos _) n).trans
      (size_error h w l v))
  unfold cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add a c) (by norm_num : (0:ℝ) ≤ 2))
  simp only [normSq,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [formula]
  exact two _ _

theorem scaled_shift (X : (Ω → D) → ℝ) (R : D → D → ℝ) (c : ℝ) :
    normSq (fun x => scaled c X x - act (box Ω R) (scaled c X) x) =
    c^2 * normSq (fun x => X x - act (box Ω R) X x) := by
  rw [← scaled_norm]
  congr 1
  funext x
  simp only [scaled,act,mul_sub,mul_sum]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem normalized_shift (h : Dot R) (w : Block p) (l : Almost p R η) (v : 0 ≤ η)
    (n : normSq X ≤ 1) (u : Shift R X δ) (hb : 0 < b) (z : b ≤ normSq (compress p X)) :
    Shift R (scaled (Real.sqrt (normSq (compress p X)))⁻¹ (compress p X))
      (Real.sqrt (cost Ω D δ η/b)) := by
  have c : 0 ≤ cost Ω D δ η := by unfold cost; positivity
  unfold Shift
  rw [scaled_shift,inv_pow,Real.sq_sqrt (hb.le.trans z),Real.sq_sqrt (by positivity),
    mul_comm,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right (moved h w l v n u) (hb.le.trans z)).trans
    (div_le_div_of_nonneg_left c hb z)

end Growth.MovingMask
end

/- Growth project. Fourth moment of a signed matrix sum, from
   the single-slot covariance inequality. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SignMatrix
open Finset hiding diag
open BGT.Gap.Power.Rotations.Sketch SubsetNoise Join
set_option maxHeartbeats 400000

variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

abbrev Flip (I : Type) := Table Unit I

def quad (u : Flip I) (C : I × I → ℝ) :=
  ∑ p, BGT.Gap.Power.Rotations.Sketch.gram u p.1 p.2 * C p

def diagonal (C : I × I → ℝ) := ∑ i, C (i,i)

theorem first (C : I × I → ℝ) :
    (univ.expect fun u => quad u C) = diagonal C := by
  simp only [quad,expect_sum_comm,← expect_mul,mean_gram,Fintype.sum_prod_type]
  simp [diag,diagonal]

theorem first_delta (C : I × I → ℝ) :
    ∑ p, diag p.1 p.2 * C p = diagonal C := by
  rw [Fintype.sum_prod_type]
  simp [diag,diagonal]

theorem fourth_moment (C : I × I → ℝ) :
    (univ.expect fun u => (quad u C)^2) ≤ diagonal C ^2 + 2*∑ p, (C p)^2 := by
  let K := fun p z : I × I => cov Unit p.1 p.2 z.1 z.2
  have row (p : I × I) : ∑ z, K p z ≤ 2 := by
    rw [Fintype.sum_prod_type]
    simpa only [Fintype.card_unit,Nat.cast_one,div_one] using cov_sum Unit p.1 p.2
  have t := schur K C (fun _ _ => cov_nonneg Unit _ _ _ _) (fun _ _ => cov_symm Unit _ _ _ _) row
  have r : (univ.expect fun u => (quad u C)^2) - diagonal C ^2 =
      ∑ p, ∑ z, K p z * (C p * C z) := by
    simp only [quad,sq,← first_delta,sum_mul_sum,expect_sum_comm,
      mul_mul_mul_comm _ (C _) _ (C _),← expect_mul]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by rw [← sub_mul]; rfl
  linarith only [r,t]

def mix (Z : I → A → B → ℝ) (u : Flip I) (a : A) (b : B) :=
  ∑ i, signAt u ((),i)*Z i a b

def block (Z : I → A → B → ℝ) (a c : A) (p : I × I) :=
  ∑ b, Z p.1 a b * Z p.2 c b

def rows (Z : I → A → B → ℝ) (a c : A) := ∑ i, ∑ b, Z i a b * Z i c b
def cols (Z : I → A → B → ℝ) (b d : B) := ∑ i, ∑ a, Z i a b * Z i a d

omit [DecidableEq I] [Fintype A] in
theorem entry (Z : I → A → B → ℝ) (u : Flip I) (a c : A) :
    Join.gram (mix Z u) a c = quad u (block Z a c) := by
  rw [quad,Fintype.sum_prod_type]
  simp only [Join.gram,mix,sum_mul_sum]
  simp only [block,mul_sum,BGT.Gap.Power.Rotations.Sketch.gram,
    Fintype.sum_unique,Fintype.card_unit,Nat.cast_one,div_one]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => mul_mul_mul_comm _ _ _ _



omit [DecidableEq I] in
theorem reorder (Z : I → A → B → ℝ) :
    (∑ a, ∑ c, ∑ p, block Z a c p ^ 2) = mass (cols Z) := by
  let L := fun p : I × A => Z p.1 p.2
  have e : cols Z = other L := by
    funext b d
    rw [other,Fintype.sum_prod_type]
    rfl
  rw [e,← Join.swap]
  simp only [mass,Fintype.sum_prod_type,Join.gram,block,L]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq I] [Fintype A] in
theorem block_rows (Z : I → A → B → ℝ) (a c : A) : diagonal (block Z a c) = rows Z a c := rfl

theorem mean_mass (Z : I → A → B → ℝ) :
    (univ.expect fun u => mass (mix Z u)) = ∑ i, mass (Z i) := by
  have z (u : Flip I) : mass (mix Z u) = ∑ a, quad u (block Z a a) := by
    simp only [← entry,mass,Join.gram,sq]
  simp only [z,expect_sum_comm,first,block_rows,rows]
  simp only [mass,sq]
  rw [sum_comm]

theorem gram_mean (Z : I → A → B → ℝ) :
    (univ.expect fun u => mass (Join.gram (mix Z u))) ≤ mass (rows Z) + 2*mass (cols Z) := by
  rw [← reorder]
  simp only [mass,entry,expect_sum_comm]
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun c _ => fourth_moment _



def pack (Z : I → A → B → ℝ) (a : A) (p : I × B) := Z p.1 a p.2
def flip (Z : I → A → B → ℝ) (i : I) (b : B) (a : A) := Z i a b

omit [DecidableEq I] in
theorem total (Z : I → A → B → ℝ) : mass (pack Z) = ∑ i, mass (Z i) := by
  simp only [mass,pack,Fintype.sum_prod_type]
  rw [sum_comm]

omit [DecidableEq I] [Fintype A] in
theorem row_gram (Z : I → A → B → ℝ) : Join.gram (pack Z) = rows Z := by
  funext a c
  rw [Join.gram,Fintype.sum_prod_type]
  rfl

omit [DecidableEq I] in
theorem marginal {Z : I → A → B → ℝ} {a : ℝ} (h : Cut (pack Z) a) :
    mass (rows Z) ≤ a * ∑ i, mass (Z i) := by
  rw [← row_gram,← total]
  unfold mass Join.gram
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => h (pack Z i)

theorem controlled {Z : I → A → B → ℝ} {a b : ℝ}
    (h : Cut (pack Z) a) (l : Cut (pack (flip Z)) b) :
    (univ.expect fun u => mass (Join.gram (mix Z u))) ≤ (a+2*b)*(∑ i, mass (Z i)) := by
  have e : ∑ i, mass (flip Z i) = ∑ i, mass (Z i) :=
    sum_congr rfl fun i _ => sum_comm
  have f := marginal l
  rw [e] at f
  change mass (cols Z) ≤ _ at f
  rw [add_mul,mul_assoc]
  exact (gram_mean Z).trans (add_le_add (marginal h)
    (mul_le_mul_of_nonneg_left f (by norm_num)))

end Growth.SignMatrix
end

/- Growth project. Trace of a family admitting rank approximations
   for every sign choice. Approximating ranges can vary with the signs.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.VariableRank
open Finset hiding diag
open BGT.Gap.Power.Rotations.Sketch Join SignMatrix
set_option maxHeartbeats 390000

variable {A B K I : Type} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] {X : A → B → ℝ} {V : K → A → ℝ} {r e : ℝ}

def Ortho (V : K → A → ℝ) := ∀ i j, Join.gram V i j = diag i j
def approx (V : K → A → ℝ) (R : K → B → ℝ) (a : A) (b : B) :=
  ∑ i, V i a * R i b
def residual (X : A → B → ℝ) (V : K → A → ℝ) (R : K → B → ℝ) :=
  mass (fun a b => X a b - approx V R a b)

def Near (X : A → B → ℝ) (r e : ℝ) :=
  ∃ (k : ℕ) (V : Fin k → A → ℝ) (R : Fin k → B → ℝ),
    (k:ℝ) ≤ r ∧ Ortho V ∧ residual X V R ≤ e

def proj (V : K → A → ℝ) (X : A → B → ℝ) (i : K) (b : B) :=
  ∑ a, V i a * X a b

theorem projection_mass (h : Ortho V) : mass (other V) = Fintype.card K := by
  rw [← Join.swap]
  unfold mass
  simp [show ∀ i j, Join.gram V i j = diag i j from h,diag]

theorem iso (h : Ortho V) (R : K → B → ℝ) : mass (approx V R) = mass R := by
  rw [mass,mass,sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [approx,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have e (j) : ∑ a, V i a * R i b * (V j a * R j b) = diag i j * (R i b * R j b) := by
    rw [← h i j,Join.gram,sum_mul]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp [e,diag]

omit [DecidableEq K] in
theorem transpose (X : A → B → ℝ) (V : K → A → ℝ) (R : K → B → ℝ) :
    ∑ a, ∑ b, X a b * approx V R a b = ∑ i, ∑ b, proj V X i b * R i b := by
  simp only [approx,proj,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem least (X : A → B → ℝ) (h : Ortho V) (R : K → B → ℝ) :
    mass X ≤ residual X V R + mass (proj V X) := by
  have z (x y : ℝ) : (x-y)^2 = x^2-2*(x*y)+y^2 := by ring
  have eq : residual X V R = mass X -
      2 * (∑ i, ∑ b, proj V X i b * R i b) + mass R := by
    rw [← transpose,← iso h R]
    simp only [residual,mass,z,sum_add_distrib,sum_sub_distrib,← mul_sum]
  have p := mass_pos (fun i b => proj V X i b - R i b)
  simp only [mass,z,sum_add_distrib,sum_sub_distrib,← mul_sum] at p
  rw [eq]
  unfold mass
  linarith only [p]



omit [DecidableEq K] in
theorem proj_eq (X : A → B → ℝ) (V : K → A → ℝ) :
    mass (proj V X) = ∑ a, ∑ c, other V a c * Join.gram X a c := by
  simp only [mass,proj,sq,other,Join.gram]
  conv_lhs => simp only [sum_mul_sum]
  have v (a c) : (∑ i, V i a * V i c)*(∑ b, X a b * X c b) =
      ∑ i, ∑ b, V i a * X a b * (V i c * X c b) := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp only [v]
  let f (p : (K × B) × (A × A)) := V p.1.1 p.2.1 * X p.2.1 p.1.2 *
    (V p.1.1 p.2.2 * X p.2.2 p.1.2)
  simpa only [f,Fintype.sum_prod_type,Equiv.prodComm_apply,Prod.swap] using
    ((Equiv.prodComm (A × A) (K × B)).sum_comp f).symm

theorem retained (X : A → B → ℝ) (h : Ortho V) :
    (mass (proj V X))^2 ≤ (Fintype.card K:ℝ)*mass (Join.gram X) := by
  rw [proj_eq,← projection_mass h]
  simpa only [Fintype.sum_prod_type,mass] using
    sum_mul_sq_le_sq_mul_sq univ (fun p : A × A => other V p.1 p.2)
      (fun p => Join.gram X p.1 p.2)

theorem near_bound (h : Near X r e) :
    mass X ≤ e + Real.sqrt (r * mass (Join.gram X)) := by
  obtain ⟨k,V,R,u,w,b⟩ := h
  refine (least X w R).trans (add_le_add b ?_)
  apply Real.le_sqrt_of_sq_le
  refine (retained X w).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right u (mass_pos _)

theorem trace_bound {Z : I → A → B → ℝ} {a b : ℝ}
    (h : Cut (pack Z) a) (l : Cut (pack (SignMatrix.flip Z)) b)
    (hr : 0 ≤ r) (hab : 0 ≤ a+2*b) (f : Flip I → ℝ) (p : ∀ u, Near (mix Z u) r (f u)) :
    ∑ i, mass (Z i) ≤ 2*(univ.expect f) + r*(a+2*b) := by
  let W := fun u => r * mass (Join.gram (mix Z u))
  let M := ∑ i, mass (Z i)
  have t : M ≤ univ.expect f + univ.expect (fun u => Real.sqrt (W u)) := by
    rw [← expect_add_distrib]
    exact (mean_mass Z).symm.trans_le (expect_le_expect fun u _ => near_bound (p u))
  have s := expect_mul_sq_le_sq_mul_sq univ (fun _ : Flip I => (1:ℝ))
    (fun u => Real.sqrt (W u))
  have wt (u) : 0 ≤ W u := mul_nonneg hr (mass_pos _)
  simp only [one_mul,one_pow,expect_const univ_nonempty,Real.sq_sqrt (wt _)] at s
  have v : univ.expect W ≤ r*(a+2*b)*M := by
    unfold W
    rw [← mul_expect,mul_assoc]
    exact mul_le_mul_of_nonneg_left (controlled h l) hr
  have m : 0 ≤ M := sum_nonneg fun _ _ => mass_pos _
  have s' := s.trans v
  have en : 0 ≤ univ.expect f := expect_nonneg fun u _ => by
    obtain ⟨k,V,R,_,_,e⟩ := p u
    exact (mass_pos _).trans e
  change M ≤ _
  by_cases hm : M = 0
  · rw [hm]
    positivity
  have mp := lt_of_le_of_ne m (Ne.symm hm)
  apply le_of_mul_le_mul_left _ mp
  nlinarith only [s',sq_nonneg (M - univ.expect (fun u => Real.sqrt (W u))),
    mul_le_mul_of_nonneg_left t m]



theorem trace_two {C D F H : Type} [Fintype C] [Fintype D] [Fintype F] [Fintype H]
    {Z : I → A → B → ℝ} (Y : I → C → D → ℝ) (L : I → F → H → ℝ)
    {a b c d : ℝ} (h : Cut (pack Z) a) (l : Cut (pack (SignMatrix.flip Z)) b)
    (hr : 0 ≤ r) (hab : 0 ≤ a+2*b)
    (p : ∀ u, Near (mix Z u) r (c * mass (mix Y u) + d * mass (mix L u))) :
    ∑ i, mass (Z i) ≤ 2*(c*(∑ i, mass (Y i)) + d*(∑ i, mass (L i))) + r*(a+2*b) := by
  have z := trace_bound h l hr hab (fun u => c * mass (mix Y u) + d * mass (mix L u)) p
  rw [expect_add_distrib,← mul_expect,← mul_expect,mean_mass,mean_mass] at z
  exact z

theorem uniform {C D F H : Type} [Fintype C] [Fintype D] [Fintype F] [Fintype H]
    {Z : I → A → B → ℝ} (Y : I → C → D → ℝ) (L : I → F → H → ℝ)
    {d m c z : ℝ} (hd : 0 < d) (hm : 0 < m) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : Cut (pack Z) (4/d)) (l : Cut (pack (SignMatrix.flip Z)) (4/d))
    (hy : ∑ i, mass (Y i) ≤ 1) (hz : ∑ i, mass (L i) ≤ z)
    (p : ∀ u, Near (mix Z u) (r/m) (c * mass (mix Y u) + mass (mix L u))) :
    ∑ i, mass (Z i) ≤ 2*(c+z) + 12*r/(m*d) := by
  refine (trace_two (c:=c) (d:=1) Y L h l (div_nonneg hr hm.le) (by positivity)
    (by simpa only [one_mul] using p)).trans ?_
  rw [one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ hz) (by norm_num)) ?_
  · exact (mul_le_mul_of_nonneg_left hy hc).trans_eq (mul_one _)
  · exact le_of_eq (by ring)

end Growth.VariableRank
end

/- Growth project. Removing the scalar from a rank approximation
   by estimating the residual on its orthogonal complement. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ScalarResidual
open Finset Join SignMatrix VariableRank
set_option maxHeartbeats 440000

variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
  {X Y : A → B → ℝ} {V : K → A → ℝ} {s r c z e : ℝ}

def dot (X Y : A → B → ℝ) := ∑ i, ∑ j, X i j * Y i j

theorem square (X Y : A → B → ℝ) : dot X Y ^ 2 ≤ mass X * mass Y := by
  simpa only [dot,mass,Fintype.sum_prod_type] using
    sum_mul_sq_le_sq_mul_sq univ (fun p : A × B => X p.1 p.2)
      (fun p => Y p.1 p.2)

theorem split (X Y : A → B → ℝ) :
    mass (fun i j => X i j - Y i j) = mass X - 2 * dot X Y + mass Y := by
  simp only [mass,dot,show ∀ x y : ℝ, (x-y)^2 = x^2-2*(x*y)+y^2 by intros; ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum]

theorem exact_residual (X : A → B → ℝ) (h : Ortho V) :
    residual X V (proj V X) = mass X - mass (proj V X) := by
  rw [VariableRank.residual,split,iso h]
  unfold dot
  rw [VariableRank.transpose]
  simp only [mass,sq]
  ring

theorem projection_bound (Y : A → B → ℝ) (h : Ortho V) :
    mass (proj V Y) ≤ mass Y := by
  have d : 0 ≤ residual Y V (proj V Y) := mass_pos _
  rwa [exact_residual Y h,sub_nonneg] at d

theorem flat_projection (h : Ortho V) (u : Cut Y s) (hv : 0 ≤ s) :
    mass (proj V Y) ≤ (Fintype.card K:ℝ)*s := by
  unfold mass
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  have z := Join.reverse u hv (V i)
  have v : ∑ j, V i j ^ 2 = 1 := by
    simpa only [sq,Join.gram,BGT.Gap.Power.Rotations.Sketch.diag_self] using h i i
  rw [v,mul_one] at z
  simpa only [proj,mul_comm (V i _) _] using z

theorem quarter {x a b : ℝ} (h : x^2 ≤ a*b) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2*x ≤ 4*a+b/4 := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h,sq_nonneg (4*a-b/4)]



omit [DecidableEq K] [Fintype B] [Fintype K] in
theorem project_sub (V : K → A → ℝ) (X Y : A → B → ℝ) :
    proj V (fun i j => X i j - Y i j) = fun i j => proj V X i j - proj V Y i j := by
  funext i j
  simp only [proj,mul_sub,sum_sub_distrib]

theorem remove (h : Near (fun i j => X i j - Y i j) r e)
    (f : Cut Y (c*s)) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (big : (1/2+r*c)*s ≤ mass Y)
    (hz : 0 ≤ z) (l : (dot X Y)^2 ≤ z*s) :
    Near X r (e + 4*(r*c)*mass X + 4*z) := by
  obtain ⟨k,V,R,hk,o,u⟩ := h
  have hr : 0 ≤ r := (Nat.cast_nonneg _).trans hk
  refine ⟨k,V,proj V X,hk,o,?_⟩
  have g := least (fun i j => X i j - Y i j) o R
  rw [split,project_sub,split] at g
  have b : mass (proj V Y) ≤ (r*c)*s := by
    have p := flat_projection o f (mul_nonneg hc hs)
    rw [Fintype.card_fin] at p
    rw [mul_assoc]
    exact p.trans (mul_le_mul_of_nonneg_right hk (mul_nonneg hc hs))
  have d : (-dot (proj V X) (proj V Y))^2 ≤ (r*c*mass X)*s := by
    rw [neg_sq,mul_comm (r*c) (mass X),mul_assoc]
    exact (square _ _).trans (mul_le_mul (projection_bound X o) b
      (mass_pos _) (mass_pos _))
  have v := quarter d (mul_nonneg (mul_nonneg hr hc) (mass_pos _)) hs
  rw [exact_residual _ o]
  linarith only [g,u,b,big,quarter l hz hs,v]



omit [DecidableEq K] in
theorem resolve (U : K → A → ℝ) :
    ∃ (n : ℕ) (W : Fin n → A → ℝ) (R : K → Fin n → ℝ),
      n ≤ Fintype.card K ∧ Ortho W ∧ ∀ k a, U k a = ∑ i, R k i * W i a := by
  classical
  let u : K → EuclideanSpace ℝ A := fun k => WithLp.toLp 2 (U k)
  let S := Submodule.span ℝ (Set.range u)
  have sz : Module.finrank ℝ S ≤ Fintype.card K := by
    refine (finrank_span_le_card (R:=ℝ) (Set.range u)).trans ?_
    rw [Set.toFinset_card]
    exact Fintype.card_range_le u
  let b := stdOrthonormalBasis ℝ S
  let x : K → S := fun k => ⟨u k,Submodule.subset_span (Set.mem_range_self k)⟩
  refine ⟨_,fun i a => (b i).val a,fun k i => b.repr (x k) i,sz,?_,?_⟩
  · intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [Submodule.coe_inner,PiLp.inner_apply] at h
    simpa only [Real.inner_apply,Join.gram,BGT.Gap.Power.Rotations.Sketch.diag] using h
  · intro k a
    let eval : S →ₗ[ℝ] ℝ :=
      { toFun := fun y => y.val a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h := congrArg eval (b.sum_repr (x k)).symm
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    exact h

omit [DecidableEq K] in
theorem replace (U : K → A → ℝ) (R : K → B → ℝ) (r : ℝ) (hk : (Fintype.card K:ℝ) ≤ r)
    (p : VariableRank.residual X U R ≤ e) : Near X r e := by
  obtain ⟨n,W,L,d,o,h⟩ := resolve U
  let N := fun j b => ∑ k, L k j * R k b
  have a : approx U R = approx W N := by
    funext i b
    simp only [approx,N,h,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold VariableRank.residual at p
  rw [a] at p
  exact ⟨n,W,N,(Nat.cast_le.mpr d).trans hk,o,p⟩



def mask (q : A → ℝ) (p : B → ℝ) (X : A → B → ℝ) (a : A) (b : B) := q a * p b * X a b

theorem compressed (q : A → ℝ) (p : B → ℝ)
    (hq : ∀ a, q a = 0 ∨ q a = 1) (hp : ∀ b, p b = 0 ∨ p b = 1)
    (h : Near X r e) : Near (mask q p X) r e := by
  obtain ⟨k,V,R,hk,_,u⟩ := h
  refine replace (fun i a => q a * V i a) (fun i b => p b * R i b) r
    (by simpa only [Fintype.card_fin] using hk) (le_trans ?_ u)
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rcases hq a with y|y <;> rcases hp b with z|z <;> simp [mask,approx,y,z,sq_nonneg]

theorem selected (q : A → ℝ) (p : B → ℝ)
    (hq : ∀ a, q a = 0 ∨ q a = 1) (hp : ∀ b, p b = 0 ∨ p b = 1)
    (h : Near (fun i j => X i j - Y i j) r e)
    (f : Cut Y (c*s)) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (big : (1/2+r*c)*s ≤ mass Y)
    (hz : 0 ≤ z) (l : (dot X Y)^2 ≤ z*s) :
    Near (mask q p X) r (e + 4*(r*c)*mass X + 4*z) :=
  compressed q p hq hp (remove h f hs hc big hz l)

end Growth.ScalarResidual
end

/- Growth project. A trace estimate for the upper eigenspace on
   one output and one repeated input. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.OneInput
open Finset Join SignMatrix VariableRank ScalarResidual DirectSumList
set_option maxHeartbeats 450000

variable {A B I C D : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
  [Fintype C] [Fintype D] {d r e z : ℝ} {q : A → ℝ} {p : B → ℝ}
  {X : A → B → ℝ} {L : C → D → ℝ}

def Shape (X : A → B → ℝ) (L : C → D → ℝ) (d r e : ℝ) :=
  ∃ (Y : A → B → ℝ) (s : ℝ), 0 ≤ s ∧
    Cut Y (d⁻¹*s) ∧ (1/2+r*d⁻¹)*s ≤ mass Y ∧ (dot X Y)^2 ≤ mass L*s ∧
    Near (fun i j => X i j - Y i j) r (e * mass X)

def masked (q : A → ℝ) (p : B → ℝ) (U : I → A → B → ℝ) (i : I) :=
  mask q p (U i)

theorem single (hd : 0 < d) (hq : Block q) (hp : Block p)
    (h : Shape X L d r e) :
    Near (mask q p X) r ((e + 4*r/d)*mass X + 4*mass L) := by
  obtain ⟨Y,s,a,b,c,l,m⟩ := h
  have f := selected q p hq hp m b a (by positivity) c (mass_pos _) l
  rw [show (e+4*r/d)*mass X + 4*mass L =
    e*mass X + 4*(r*d⁻¹)*mass X + 4*mass L by ring]
  exact f

omit [Fintype A] [Fintype B] [DecidableEq I] in
theorem commute (q : A → ℝ) (p : B → ℝ) (U : I → A → B → ℝ) (u : Flip I) :
    mix (masked q p U) u = mask q p (mix U u) := by
  funext i j
  simp only [mix,masked,mask,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem upper (U : I → A → B → ℝ) (Z : I → C → D → ℝ)
    (hd : 0 < d) (hr : 0 ≤ r) (he : 0 ≤ e) (hq : Block q) (hp : Block p)
    (rows : Cut (pack (masked q p U)) (4/d))
    (cols : Cut (pack (SignMatrix.flip (masked q p U))) (4/d))
    (massU : ∑ i, mass (U i) ≤ 1) (massZ : ∑ i, mass (Z i) ≤ z)
    (condition : ∀ u, Shape (mix U u) (mix Z u) d r e) :
    ∑ i, mass (masked q p U i) ≤ 2*e + 20*r/d + 8*z := by
  have t := trace_two (c:=e + 4*r/d) (d:=4) U Z rows cols hr (by positivity)
    (fun u => by rw [commute]; exact single hd hq hp (condition u))
  refine t.trans ?_
  calc
    _ ≤ 2*((e+4*r/d)*1 + 4*z) + r*(4/d+2*(4/d)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left massU (by positivity))
          (mul_le_mul_of_nonneg_left massZ (by positivity))) (by positivity)) le_rfl
    _ = _ := by ring

end Growth.OneInput
end

/- Growth project. One sample controls all orthonormal families
   exhibiting substantial loss of variance. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LostVariance
open Finset hiding diag
open BGT.Gap.Power.Rotations.Sketch MixedCost Nuclear SamplingExpansion DirectSumList
open LinkRotation
set_option maxHeartbeats 510000

variable {A W : Type} [Fintype A] [Fintype W] {U : A → W → ℝ}

theorem bounded (h : Iso U) : Join.Cut U 1 := by
  intro x
  rw [one_mul]
  exact le_of_eq (by simpa only [act,_root_.sq] using h x x)

def projection (U : A → W → ℝ) (p : A × A) := Join.gram U p.1 p.2

theorem on_vector (U : A → W → ℝ) (x : A → ℝ) (i : A) :
    ∑ j, projection U (i,j) * x j =
      ∑ k, U i k * ∑ j, U j k * x j := by
  simp only [projection,Join.gram,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem valid (h : Iso U) : Test (projection U) := by
  intro x
  simp_rw [on_vector]
  exact (bounded h (fun k => ∑ j, U j k * x j)).trans
    (mul_le_mul_of_nonneg_left ((Join.reverse (bounded h) zero_le_one x).trans_eq (one_mul _)) zero_le_one)

def quadratic (v : A → ℝ) (X : A × A → ℝ) :=
  pairing (fun p => v p.1 * v p.2) X

theorem decompose (U : A → W → ℝ) (X : A × A → ℝ) :
    pairing (projection U) X = ∑ k, quadratic (fun i => U i k) X := by
  simp only [quadratic,pairing,projection,Join.gram,sum_mul]
  rw [sum_comm]

theorem losses {X Y : A × A → ℝ} {r a b : ℝ}
    (tests : ∀ K, Test K → |pairing K (fun p => Y p - X p)| ≤ r)
    (h : Iso U) (hi : ∀ k, a ≤ quadratic (fun i => U i k) X)
    (lo : ∀ k, quadratic (fun i => U i k) Y ≤ b) :
    (Fintype.card W:ℝ) * (a-b) ≤ r := by
  have t := (abs_le.mp (tests _ (valid h))).1
  have e : pairing (projection U) (fun p => Y p - X p) =
      pairing (projection U) Y - pairing (projection U) X := by
    simp only [pairing,mul_sub,sum_sub_distrib]
  rw [e,decompose,decompose] at t
  have l := sum_le_sum (s:=univ) (fun k _ => hi k)
  have u := sum_le_sum (s:=univ) (fun k _ => lo k)
  rw [sum_const,card_univ,nsmul_eq_mul] at l u
  linarith only [t,l,u]



variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype E] {Z : Finset I → Type} [∀ s, Fintype (Z s)]

omit [DecidableEq D] in
theorem lower_form (T : A → (I → D) → ℝ) (y : A → ℝ) :
    quadratic y (base T) = ∑ x, (∑ i, y i * T i x)^2 := by
  simp only [quadratic,pairing,base,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [_root_.sq,sum_mul_sum,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Control all losses on all orthonormal families for the very same
sample, retaining the bound for the padded tensor. -/
theorem large_sample (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (T : A → (I → D) → ℝ) (V : E → (I → D) → ℝ) {q : D → ℝ} (h : Block q) (η : ℝ)
    (v w : Factors A D Z) (B : Pieces I A D)
    (e : ∀ s ∈ nonvoid I, ∀ p x, cuts T q s p x = terms (v s) (w s) p x + B s p x)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (small : budget M (nonvoid I) v w B ≤ r)
    (pad : (1 + η^2)^Fintype.card I * energy V ≤ t) :
    ∃ u : I → Table M D, energy (action V (fun i => extend q η (u i))) ≤ 2*t ∧
      ∀ (k : ℕ) (U : A → Fin k → ℝ) (a b : ℝ), Iso U →
        (∀ j, a ≤ quadratic (fun i => U i j) (base T)) →
        (∀ j, quadratic (fun i => U i j) (front T (fun i => list q (u i))) ≤ b) →
        (k:ℝ)*(a-b) ≤ 2*r := by
  obtain ⟨u,p,t⟩ := sample_with_padding M T V h η v w B e hr ht small pad
  exact ⟨u,p,fun _ _ _ _ iso hi lo => by simpa using losses t iso hi lo⟩

end Growth.LostVariance
end

/- Growth project. From operator bounds for cuts of a tensor to
   the sampling variance for each repeated input set. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.RepeatedInput
open Finset Join CutSlots Doubling SamplingExpansion SubsetNoise MixedCost DirectSumList
set_option maxHeartbeats 135000

variable {I D M : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] {a : ℝ}

def view (T : (Option I → D) → ℝ) (i : D) (x : I → D) := flatten T x i

omit [DecidableEq D] in
theorem view_energy (T : (Option I → D) → ℝ) : energy (view T) = normSq T := by
  rw [← measure T (extra I D),mass,sum_comm]
  simp only [energy,base,view,flatten,sq]

def slots (s : Finset I) := inc True (fun i => i ∈ s)

omit [DecidableEq I] in
theorem counted (s : Finset I) : count (slots s) = 1 + s.card := by
  rw [slots,(extra_count _).2]
  congr 1
  classical
  unfold count
  refine Eq.trans (@card_filter I (fun i => i ∈ s) (fun i => Classical.propDecidable _) univ).symm ?_
  exact congrArg Finset.card (Finset.ext (fun i => by simp))

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem separated (s : Finset I) :
    Split (fun i => i ∈ s) (merge s D) := by
  constructor
  · intro i h x y z
    simp [merge,h]
  · intro i h x z y
    simp [merge,h]

def array (T : (Option I → D) → ℝ) (s : Finset I) (x : (s → D) × D) (z : Back s D) :=
  view T x.2 (merge s D (x.1,z))

omit [DecidableEq D] in
theorem as_mass (T : (Option I → D) → ℝ) (s : Finset I) :
    mass (array T s) = normSq T :=
  measure T (right (merge s D))

omit [DecidableEq D] in
theorem array_cost [Nonempty D] {T : (Option I → D) → ℝ} {s : Finset I}
    (h : Holds T (slots s) a) :
    mass (gram (array T s)) ≤ a * normSq T := by
  have v := right_split (separated (D:=D) s)
  have t₀ := CutSlots.read (X:=T) v h
  have t : Cut (array T s) a := t₀
  rw [← as_mass T s]
  unfold mass gram
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => t (array T s i)

omit [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem all_or_none {q : D → ℝ} (h : Block q) (s : Finset I) (x : s → D) :
    (∏ i : s, q (x i)) = 0 ∨ (∏ i : s, q (x i)) = 1 := by
  by_cases t : ∃ i, q (x i) = 0
  · obtain ⟨i,b⟩ := t
    exact .inl (prod_eq_zero (mem_univ i) b)
  · exact .inr (prod_eq_one fun i _ => (h (x i)).resolve_left (fun z => t ⟨i,z⟩))

omit [DecidableEq D] in
theorem compare (T : (Option I → D) → ℝ) {q : D → ℝ} (h : Block q)
    (s : Finset I) (p : D × D) (x : Cell s D) :
    (cuts (view T) q s p x)^2 ≤
      (gram (array T s) (x.1,p.1) (x.2,p.2))^2 := by
  simp only [cuts,Nuclear.terms,Nuclear.entry,factor,gram,array]
  rcases all_or_none h s x.1 with w|w <;> rcases all_or_none h s x.2 with b|b <;>
    simp only [w,b,zero_mul,mul_zero,one_mul,sum_const_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,le_refl,sq_nonneg]



omit [DecidableEq D] in
theorem by_cut [Nonempty D] {T : (Option I → D) → ℝ} {s : Finset I}
    {q : D → ℝ} (hq : Block q) (h : Holds T (slots s) a) :
    (∑ p, Nuclear.sq (cuts (view T) q s p)) ≤ a * normSq T := by
  refine le_trans ?_ (array_cost h)
  let e : (D × D) × Cell s D ≃ ((s → D) × D) × ((s → D) × D) :=
    (Equiv.prodComm _ _).trans (Equiv.prodProdProdComm _ _ _ _)
  let f := fun p : ((s → D) × D) × ((s → D) × D) =>
    (gram (array T s) p.1 p.2)^2
  have m : mass (gram (array T s)) = ∑ p, ∑ x, f (e (p,x)) := by
    rw [← Fintype.sum_prod_type (f:=fun p => f (e p)),e.sum_comp,Fintype.sum_prod_type]
    rfl
  rw [m]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => compare _ hq _ _ _



omit [DecidableEq D] in
theorem universal [Nonempty D] (T : (Option I → D) → ℝ) (s : Finset I)
    {q : D → ℝ} (hq : Block q) (n : normSq T = 1) :
    (∑ p, Nuclear.sq (cuts (view T) q s p)) ≤ 1 :=
  (by_cut hq (simple_bound T (slots s))).trans_eq (by rw [n,one_mul])

omit [DecidableEq D] in
theorem proper [Nonempty D] {T : (Option I → D) → ℝ} {s : Finset I}
    {q : D → ℝ} (hq : Block q) (n : normSq T = 1) (h : All T a) (hs : s ≠ univ) :
    (∑ p, Nuclear.sq (cuts (view T) q s p)) ≤ a := by
  have hl : s.card < Fintype.card I := by
    simpa only [card_univ] using card_lt_card (ssubset_univ_iff.mpr hs)
  have b := h (slots s) (by rw [counted]; omega)
    (by rw [counted,Fintype.card_option]; omega)
  exact (by_cut hq b).trans_eq (by rw [n,mul_one])

omit [DecidableEq D] in
theorem three_repeated [Nonempty D] {T : (Option I → D) → ℝ} {s : Finset I}
    {q : D → ℝ} (hq : Block q) (n : normSq T = 1) (h : Sizes T 2 a) (ha : 0 ≤ a)
    (w : Fintype.card I = 5) (c : s.card = 3) :
    (∑ p, Nuclear.sq (cuts (view T) q s p)) ≤ a := by
  have b : Sizes T 4 a := dual h ha (by rw [Fintype.card_option,w])
  exact (by_cut hq (b _ (by rw [counted,c]))).trans_eq (by rw [n,mul_one])

end Growth.RepeatedInput
end

/- Growth project. The total sampling cost of a tensor for which
   every proper cut is small. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ProperCuts
open Finset CutSlots Doubling SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations.Sketch LinkRotation LostVariance
set_option maxHeartbeats 430000

variable {I D : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Nonempty D] {a : ℝ}

def charge (w a : ℝ) (j : ℕ) := ((1+w)^j - 1)*a + w^j

theorem binomial (I : Type) [Fintype I] [DecidableEq I] (w : ℝ) :
    ∑ s ∈ nonvoid I, w^s.card = (1+w)^Fintype.card I - 1 := by
  have p := prod_add (fun _ : I => w) (fun _ => (1:ℝ)) univ
  simp only [powerset_univ,prod_const,card_univ,one_pow,mul_one,add_comm w 1] at p
  rw [nonvoid,sum_erase_eq_sub (mem_univ ∅),← p,card_empty,pow_zero]

theorem one_term (I : Type) [Fintype I] [DecidableEq I] {w : ℝ} (h : 0 ≤ w) :
    (∑ s ∈ nonvoid I, if s = univ then w^(Fintype.card I) else 0) ≤ w^(Fintype.card I) := by
  by_cases z : (univ : Finset I) ∈ nonvoid I
  · simp [z]
  · simp [z,pow_nonneg h]

omit [DecidableEq D] in
theorem sum_cost (M : Type) [Fintype M] {T : (Option I → D) → ℝ} {q : D → ℝ}
    (hq : Block q) (n : normSq T = 1) (h : All T a) (ha : 0 ≤ a) :
    varianceFee M (nonvoid I) (cuts (view T) q) ≤
      charge (2/(Fintype.card M:ℝ)) a (Fintype.card I) := by
  let w : ℝ := 2/(Fintype.card M:ℝ)
  have wp : 0 ≤ w := by unfold w; positivity
  have u : varianceFee M (nonvoid I) (cuts (view T) q) ≤
      ∑ s ∈ nonvoid I, (w^s.card * a + if s = univ then w^(Fintype.card I) else 0) := by
    refine sum_le_sum fun s _ => ?_
    by_cases c : s = univ
    · subst s
      rw [ite_eq_left rfl,card_univ]
      exact (mul_le_mul_of_nonneg_left (universal T univ hq n) (by positivity)).trans
        ((mul_one _).trans_le (le_add_of_nonneg_left (by positivity)))
    · rw [ite_eq_right c,add_zero]
      exact mul_le_mul_of_nonneg_left (proper hq n h c) (by positivity)
  rw [sum_add_distrib,← sum_mul,binomial] at u
  exact u.trans (add_le_add le_rfl (one_term I wp))

def vacant (I D : Type) : Factors D D (fun _ : Finset I => Empty) :=
  fun _ z => z.elim

theorem no_fee (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] :
    averageFee (nonvoid I) (vacant I D) (vacant I D) = 0 := by
  simp [averageFee,Nuclear.bill]

omit [DecidableEq D] in
theorem budget_le (M : Type) [Fintype M] {T : (Option I → D) → ℝ} {q : D → ℝ}
    (hq : Block q) (n : normSq T = 1) (h : All T a) (ha : 0 ≤ a) {r : ℝ}
    (hr : 0 ≤ r)
    (room : (Fintype.card D:ℝ)*charge (2/(Fintype.card M:ℝ)) a (Fintype.card I) ≤ r^2) :
    budget M (nonvoid I) (vacant I D) (vacant I D) (cuts (view T) q) ≤ r := by
  rw [budget,no_fee,zero_add,Real.sqrt_le_iff]
  exact ⟨hr,(mul_le_mul_of_nonneg_left (sum_cost M hq n h ha) (Nat.cast_nonneg _)).trans room⟩



def Good (M : Type) [Fintype M] (T : (Option I → D) → ℝ) (q : D → ℝ) (η r t : ℝ) :=
  ∃ u : I → Table M D,
    energy (action (view T) (fun i => extend q η (u i))) ≤ 2*t ∧
    ∀ (k : ℕ) (U : D → Fin k → ℝ) (b c : ℝ), Iso U →
      (∀ j, b ≤ quadratic (fun i => U i j) (base (view T))) →
      (∀ j, quadratic (fun i => U i j) (front (view T) (fun i => list q (u i))) ≤ c) →
      (k:ℝ)*(b-c) ≤ 2*r

theorem sampling (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {T : (Option I → D) → ℝ} {q : D → ℝ}
    (hq : Block q) (n : normSq T = 1) (h : All T a) (ha : 0 ≤ a) {r t η : ℝ}
    (hr : 0 < r) (ht : 0 < t)
    (room : (Fintype.card D:ℝ)*charge (2/(Fintype.card M:ℝ)) a (Fintype.card I) ≤ r^2)
    (pad : (1+η^2)^Fintype.card I ≤ t) :
    Good M T q η r t := by
  refine large_sample M (view T) (view T) hq η (vacant I D) (vacant I D)
    (cuts (view T) q) ?_ hr ht (budget_le M hq n h ha hr.le room) ?_
  · intros; simp [Nuclear.terms]
  · rwa [view_energy,n,mul_one]

open SlotAction

omit [DecidableEq I] in
theorem from_three (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {T : (I → D) → ℝ} (hI : Fintype.card I = 3)
    (n : normSq T = 1) (h : Sizes T 1 a) (ha : 0 ≤ a) {r t η : ℝ}
    (hr : 0 < r) (ht : 0 < t)
    (room : let d : ℝ := Fintype.card D
            d*charge (2/(Fintype.card M:ℝ)) (d^3*a^4) 5 ≤ r^2)
    (pad : (1+η^2)^5 ≤ t) :
    ∃ W : (Option (Fin 5) → D) → ℝ, normSq W = 1 ∧ All W ((Fintype.card D:ℝ)^3*a^4) ∧
      (∀ R δ, Dot R → Shift R T δ → Shift R W (4*(Fintype.card D)*δ)) ∧
      ∀ q, Block q → Good M W q η r t := by
  obtain ⟨W,e,c,m⟩ := SlotAction.three hI n ha h
  let f : Fin 6 ≃ Option (Fin 5) := Fintype.equivOfCardEq (by simp)
  have b := (change_norm f W).trans e
  have g := renamed c f
  refine ⟨_,b,g,(fun R δ a b => renamed_shift f (m R δ a b)),fun q z => ?_⟩
  exact sampling M z b g (by positivity) hr ht (by simpa only [Fintype.card_fin] using room)
    (by simpa only [Fintype.card_fin] using pad)

end Growth.ProperCuts
end

/- Growth project. On six slots only the first two levels of the
   mixed sampling estimate need further splittings. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ShortRemainders
open Finset CutSlots Doubling SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations.Sketch LinkRotation LostVariance ProperCuts
set_option maxHeartbeats 445000

variable {I D M : Type} [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]
  [Fintype M] {Z : Finset I → Type} [∀ s, Fintype (Z s)]
  {T : (Option I → D) → ℝ} {q : D → ℝ} {a r t l g y : ℝ}

def w (M : Type) [Fintype M] := 2/(Fintype.card M:ℝ)

def limit (M : Type) [Fintype M] (a y : ℝ) :=
  y + (w M)^3 * a + (w M)^4

def cost (M D : Type) [Fintype M] [Fintype D] (g a y : ℝ) :=
  32*g + Real.sqrt ((Fintype.card D:ℝ) * (32 * limit M a y))

theorem individual (h : Block q) (n : normSq T ≤ 1) {s : Finset I}
    (p : Holds T (slots s) a) (ha : 0 ≤ a) :
    (∑ z, Nuclear.sq (cuts (view T) q s z)) ≤ a :=
  (by_cut h p).trans ((mul_le_mul_of_nonneg_left n ha).trans_eq (mul_one _))

theorem late (hI : Fintype.card I = 5) (h : Block q) (n : normSq T ≤ 1)
    (p : Sizes T 2 a) (ha : 0 ≤ a) (hy : 0 ≤ y) (hm : w M ≤ 1)
    {s : Finset I} (c : 3 ≤ s.card) :
    w M ^ s.card * (∑ p, Nuclear.sq (cuts (view T) q s p)) ≤ limit M a y := by
  have hw : 0 ≤ w M := by unfold w; positivity
  unfold limit
  rcases c.eq_or_lt with e|e
  · rw [← e]
    exact (mul_le_mul_of_nonneg_left (individual h n (s:=s) (dual (m:=4) p ha (by rw [Fintype.card_option,hI]) _ (by rw [counted,← e])) ha)
      (pow_nonneg hw 3)).trans ((le_add_of_nonneg_left hy).trans (le_add_of_nonneg_right (by positivity)))
  · have z := mul_le_mul_of_nonneg_left (individual h n (s:=s) (weaker (simple_bound _ _) n) zero_le_one) (pow_nonneg hw s.card)
    rw [mul_one] at z
    exact z.trans ((pow_le_pow_of_le_one hw hm (show 4 ≤ s.card from e)).trans
      (le_add_of_nonneg_left (by positivity)))

def eraseLarge (v : Factors D D Z) : Factors D D Z :=
  fun s => if s.card ≤ 2 then v s else fun _ _ _ => 0

def rest (T : (Option I → D) → ℝ) (q : D → ℝ) (B : Pieces I D D) : Pieces I D D :=
  fun s => if s.card ≤ 2 then B s else cuts (view T) q s

structure Low (M : Type) [Fintype M] (T : (Option I → D) → ℝ) (q : D → ℝ) (g y : ℝ)
    (v x : Factors D D Z) (B : Pieces I D D) : Prop where
  split : ∀ s ∈ nonvoid I, s.card ≤ 2 → ∀ p i,
    cuts (view T) q s p i = Nuclear.terms (v s) (x s) p i + B s p i
  bill : ∀ s ∈ nonvoid I, s.card ≤ 2 → 2^s.card * Nuclear.bill (v s) (x s) ≤ g
  variance : ∀ s ∈ nonvoid I, s.card ≤ 2 →
    (w M)^s.card * (∑ p, Nuclear.sq (B s p)) ≤ y

variable {v x : Factors D D Z} {B : Pieces I D D}

omit [Nonempty D] in
theorem split_all (e : Low M T q g y v x B) (s : Finset I) (hs : s ∈ nonvoid I)
    (p i) :
    cuts (view T) q s p i = Nuclear.terms (eraseLarge v s) (eraseLarge x s) p i +
      rest T q B s p i := by
  by_cases c : s.card ≤ 2
  · simpa only [eraseLarge,rest,ite_eq_left c] using e.split _ hs c p i
  · simp [eraseLarge,rest,c,Nuclear.terms,Nuclear.entry]

theorem accumulate (hI : Fintype.card I = 5) {f : Finset I → ℝ} (hl : 0 ≤ l)
    (h : ∀ s ∈ nonvoid I, f s ≤ l) :
    ∑ s ∈ nonvoid I, f s ≤ 32*l := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hl
  have u := card_le_univ (nonvoid I)
  rw [Fintype.card_finset,hI] at u
  exact_mod_cast (show (nonvoid I).card ≤ 32 by exact u)



omit [Nonempty D] in
theorem total_bill (hI : Fintype.card I = 5)
    (e : Low M T q g y v x B) (hg : 0 ≤ g) :
    averageFee (nonvoid I) (eraseLarge v) (eraseLarge x) ≤ 32*g := by
  refine accumulate hI hg fun s z => ?_
  by_cases c : s.card ≤ 2
  · simpa only [eraseLarge,ite_eq_left c] using e.bill _ z c
  · simpa [eraseLarge,c,Nuclear.bill,Nuclear.fee,Nuclear.sq] using hg

theorem total_variance (hI : Fintype.card I = 5)
    (e : Low M T q g y v x B) (h : Block q) (n : normSq T ≤ 1)
    (p : Sizes T 2 a) (ha : 0 ≤ a) (hy : 0 ≤ y) (hm : w M ≤ 1) :
    varianceFee M (nonvoid I) (rest T q B) ≤ 32 * limit M a y := by
  have hw : 0 ≤ w M := by unfold w; positivity
  refine accumulate hI (by unfold limit; positivity) fun s z => ?_
  by_cases c : s.card ≤ 2
  · unfold rest
    rw [ite_eq_left c]
    exact (e.variance _ z c).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  · unfold rest
    rw [ite_eq_right c]
    exact late hI h n p ha hy hm (by omega)

theorem total (hI : Fintype.card I = 5)
    (e : Low M T q g y v x B) (h : Block q) (n : normSq T ≤ 1)
    (p : Sizes T 2 a) (ha : 0 ≤ a) (hg : 0 ≤ g) (hy : 0 ≤ y) (hm : w M ≤ 1) :
    budget M (nonvoid I) (eraseLarge v) (eraseLarge x) (rest T q B) ≤ cost M D g a y :=
  add_le_add (total_bill hI e hg) (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (total_variance hI e h n p ha hy hm) (Nat.cast_nonneg _)))

def Covered (M : Type) [Fintype M] [DecidableEq D] (T V : (Option I → D) → ℝ) (q : D → ℝ) (η r t : ℝ) :=
  ∃ u : I → Table M D,
    energy (action (view V) (fun i => extend q η (u i))) ≤ 2*t ∧
    ∀ (k : ℕ) (U : D → Fin k → ℝ) (b c : ℝ), Iso U →
      (∀ j, b ≤ quadratic (fun i => U i j) (base (view T))) →
      (∀ j, quadratic (fun i => U i j) (front (view T) (fun i => list q (u i))) ≤ c) →
      (k:ℝ)*(b-c) ≤ 2*r

theorem short_with_padding [DecidableEq D] [Nonempty M] [DecidableEq M] (hI : Fintype.card I = 5)
    (e : Low M T q g y v x B) (h : Block q) (n : normSq T ≤ 1)
    (p : Sizes T 2 a) (ha : 0 ≤ a) (hg : 0 ≤ g) (hy : 0 ≤ y) (hm : w M ≤ 1)
    {η : ℝ} (hr : 0 < r) (ht : 0 < t) (room : cost M D g a y ≤ r)
    {V : (Option I → D) → ℝ} (nv : normSq V ≤ 1)
    (pad : (1+η^2)^5 ≤ t) :
    Covered M T V q η r t := by
  refine large_sample M (view T) (view V) h η (eraseLarge v) (eraseLarge x)
    (rest T q B) (split_all e) hr ht ((total hI e h n p ha hg hy hm).trans room) ?_
  rw [view_energy,hI]
  exact (mul_le_mul_of_nonneg_left nv (by positivity)).trans ((mul_one _).trans_le pad)

theorem short [DecidableEq D] [Nonempty M] [DecidableEq M] (hI : Fintype.card I = 5)
    (e : Low M T q g y v x B) (h : Block q) (n : normSq T ≤ 1)
    (p : Sizes T 2 a) (ha : 0 ≤ a) (hg : 0 ≤ g) (hy : 0 ≤ y) (hm : w M ≤ 1)
    {η : ℝ} (hr : 0 < r) (ht : 0 < t) (room : cost M D g a y ≤ r)
    (pad : (1+η^2)^5 ≤ t) :
    Good M T q η r t :=
  short_with_padding hI e h n p ha hg hy hm hr ht room n pad


open SlotAction

omit [DecidableEq I] in
theorem from_four [DecidableEq D] {S : (I → D) → ℝ} {b : ℝ}
    (hI : Fintype.card I = 4) (n : normSq S = 1)
    (l : Sizes S 1 a) (p : Sizes S 2 b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ W : (Option (Fin 5) → D) → ℝ,
      normSq W = 1 ∧ Sizes W 1 ((Fintype.card D:ℝ)*(a*a)) ∧
      Sizes W 2 ((Fintype.card D:ℝ)*(b*a)) ∧
      (∀ R δ, Dot R → Shift R S δ → Shift R W (2*Real.sqrt (Fintype.card D)*δ)) ∧
      ∀ (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
        (q : D → ℝ) (g y η r t : ℝ) (Z : Finset (Fin 5) → Type) [∀ s, Fintype (Z s)]
        (v x : Factors D D Z) (B : Pieces (Fin 5) D D),
        Low M W q g y v x B → Block q → 0 ≤ g → 0 ≤ y → w M ≤ 1 → 0 < r → 0 < t →
        cost M D g ((Fintype.card D:ℝ)*(b*a)) y ≤ r →
        (1+η^2)^5 ≤ t → Good M W q η r t := by
  obtain ⟨W,e,u,c,m⟩ := SlotAction.four hI n ha hb l p
  let f : Fin 6 ≃ Option (Fin 5) := Fintype.equivOfCardEq (by simp)
  have energy := (change_norm f W).trans e
  have pair := renamed_sizes f c
  refine ⟨_,energy,renamed_sizes f u,pair,(fun R δ x y => renamed_shift f (m R δ x y)),?_⟩
  intro M _ _ _ q g y η r t Z _ v x B low h hg hy hm hr ht room pad
  exact short (Fintype.card_fin _) low h energy.le pair (by positivity) hg hy hm hr ht room pad

end Growth.ShortRemainders
end

/- Growth project. Split a covariance before compression, then charge
   its two parts by different norms. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BeforeMask
open Finset Join SignMatrix CutSlots SamplingExpansion MixedCost DirectSumList
open OneInput ShortRemainders RepeatedInput
set_option maxHeartbeats 480000

variable {D J L I C K M : Type} [Fintype D] [Fintype J] [Fintype L]
  [Fintype C] [Fintype K] [Fintype M] [DecidableEq I]
  {s : Finset I} {q : D → ℝ} {a b d r e z g y : ℝ}

def output (q : D → ℝ) (T : (Option I → D) → ℝ) (x : Option I → D) :=
  q (x none) * T x

def allIn (q : D → ℝ) (s : Finset I) (x : s → D) := ∏ i, q (x i)

def clip (q : D → ℝ) (U : J → D → (s → D) → ℝ) := OneInput.masked q (allIn q s) U

def columns (U : J → D → (s → D) → ℝ) (a : (s → D) × D) (j : J) :=
  U j a.2 a.1

theorem total (U : J → D → (s → D) → ℝ) :
    Nuclear.bill U U = ∑ i, mass (U i) := by
  refine sum_congr rfl fun j _ => ?_
  unfold Nuclear.fee Nuclear.sq mass
  rw [sum_add_distrib]
  ring

theorem full (U : J → D → (s → D) → ℝ) :
    mass (columns U) = ∑ i, mass (U i) := by
  rw [mass,Fintype.sum_prod_type,sum_comm]
  simp only [columns,mass]
  rw [sum_comm (f:=fun i x => ∑ j, U i x j ^ 2)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem small (hq : Block q) (U : J → D → (s → D) → ℝ) :
    mass (columns (clip q U)) ≤ mass (columns U) := by
  refine sum_le_sum fun p _ => sum_le_sum fun j _ => ?_
  have f : Block (allIn q s) := all_or_none hq s
  rcases hq p.2 with h|h <;> rcases f p.1 with b|b <;>
    simp [columns,clip,OneInput.masked,ScalarResidual.mask,h,b,sq_nonneg]

theorem costSmall (hq : Block q) {U : J → D → (s → D) → ℝ}
    (hu : Cut (columns U) a) : Cut (columns (clip q U)) a := by
  intro u
  refine le_trans (sum_le_sum ?_) (hu u)
  intro p _
  simp only [columns,clip,OneInput.masked,ScalarResidual.mask]
  have f : Block (allIn q s) := all_or_none hq s
  rcases hq p.2 with h|h <;> rcases f p.1 with b|b <;>
    simp [h,b,sq_nonneg]

theorem variance (U : J → D → (s → D) → ℝ) (c : Cut (columns U) a) :
    (∑ p, Nuclear.sq (Nuclear.terms U U p)) ≤ a * mass (columns U) := by
  let f := fun p : ((s → D) × D) × ((s → D) × D) =>
    (Join.gram (columns U) p.1 p.2)^2
  let t : (D × D) × SubsetNoise.Cell s D ≃ ((s → D) × D) × ((s → D) × D) :=
    (Equiv.prodComm _ _).trans (Equiv.prodProdProdComm _ _ _ _)
  have m : mass (Join.gram (columns U)) = ∑ p, ∑ x, f (t (p,x)) := by
    rw [← Fintype.sum_prod_type (f:=fun p => f (t p)),t.sum_comp,Fintype.sum_prod_type]
    rfl
  change (∑ p, ∑ x, f (t (p,x))) ≤ _
  rw [← m]
  unfold mass Join.gram
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => c (columns U i)

variable [Fintype I] {T : (Option I → D) → ℝ}

def SplitAt (T : (Option I → D) → ℝ) (s : Finset I)
    (U : J → D → (s → D) → ℝ) (V : L → D → (s → D) → ℝ) :=
  ∀ x y, Join.gram (array T s) x y =
    Join.gram (columns U) x y + Join.gram (columns V) x y

variable {U : J → D → (s → D) → ℝ} {V : L → D → (s → D) → ℝ}

omit [Fintype D] [DecidableEq I] [Fintype I] in
theorem clip_gram (U : J → D → (s → D) → ℝ) (p : D × D) (x : SubsetNoise.Cell s D)
    (q : D → ℝ) :
    Nuclear.terms (clip q U) (clip q U) p x =
      (q p.1 * allIn q s x.1 * (q p.2 * allIn q s x.2)) *
        Join.gram (columns U) (x.1,p.1) (x.2,p.2) := by
  unfold Nuclear.terms Join.gram
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Nuclear.entry,clip,OneInput.masked,ScalarResidual.mask,columns]
  ring

theorem separate (f : SplitAt T s U V) (q : D → ℝ) (p : D × D) (x : SubsetNoise.Cell s D) :
    cuts (view (output q T)) q s p x =
      Nuclear.terms (clip q U) (clip q U) p x + Nuclear.terms (clip q V) (clip q V) p x := by
  rw [clip_gram,clip_gram,← mul_add,← f]
  unfold cuts Nuclear.terms Join.gram
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change ((∏ j, q (x.1 j)) * (q p.1 * array T s (x.1,p.1) i)) *
    ((∏ j, q (x.2 j)) * (q p.2 * array T s (x.2,p.2) i)) = _
  unfold allIn
  ring

theorem sums (f : SplitAt T s U V) : mass (columns U) + mass (columns V) = normSq T := by
  rw [← as_mass T s]
  simp only [mass,← sum_add_distrib,pow_two]
  exact sum_congr rfl fun i _ => (f i i).symm


theorem both (f : SplitAt T s U V) (n : normSq T ≤ 1) :
    (∑ j, mass (U j)) ≤ 1 ∧ mass (columns V) ≤ 1 := by
  have m := (sums f).le.trans n
  rw [← full]
  exact ⟨(le_add_of_nonneg_right (mass_pos _)).trans m,
    (le_add_of_nonneg_left (mass_pos _)).trans m⟩

theorem variance_bound (hq : Block q) (f : SplitAt T s U V) (n : normSq T ≤ 1)
    (ha : 0 ≤ a) (c : Cut (columns V) a) :
    (∑ p, Nuclear.sq (Nuclear.terms (clip q V) (clip q V) p)) ≤ a := by
  refine (variance _ (costSmall hq c)).trans ?_
  exact (mul_le_mul_of_nonneg_left ((small hq V).trans (both f n).2) ha).trans_eq (mul_one _)

def TraceTest [DecidableEq J] (q : D → ℝ) (s : Finset I)
    (U : J → D → (s → D) → ℝ) (d r e z : ℝ) : Prop :=
  Cut (pack (clip q U)) (4/d) ∧
  Cut (pack (SignMatrix.flip (clip q U))) (4/d) ∧
  ∃ (m l : ℕ) (Z : J → Fin m → Fin l → ℝ), (∑ i, mass (Z i)) ≤ z ∧
    ∀ u, Shape (mix U u) (mix Z u) d r e

theorem first_level [DecidableEq J] (hq : Block q)
    (f : SplitAt T s U V) (n : normSq T ≤ 1)
    (ht : TraceTest q s U d r e z) (hd : 0 < d) (hr : 0 ≤ r) (he : 0 ≤ e) :
    Nuclear.bill (clip q U) (clip q U) ≤ 2*e + 20*r/d + 8*z := by
  obtain ⟨h,k,_,_,Z,c,b⟩ := ht
  rw [total]
  exact OneInput.upper U Z hd hr he hq (all_or_none hq s) h k (both f n).1 c b

variable {J' L' : Finset I → Type} [∀ t, Fintype (J' t)] [∀ t, Fintype (L' t)]

def part (q : D → ℝ) (R : Factors D D L') : Pieces I D D :=
  fun t => Nuclear.terms (clip q (R t)) (clip q (R t))

def upperPart (q : D → ℝ) (R : Factors D D J') : Factors D D J' :=
  fun t => clip q (R t)

structure Tests [∀ t, DecidableEq (J' t)] (M : Type) [Fintype M]
    (q : D → ℝ) (T : (Option I → D) → ℝ) (U : Factors D D J')
    (V : Factors D D L') (a b d r e z g y : ℝ) : Prop where
  split : ∀ t ∈ nonvoid I, t.card ≤ 2 → SplitAt T t (U t) (V t)
  lower_one : ∀ t, t.card = 1 → Cut (columns (V t)) a
  lower_two : ∀ t, t.card = 2 → Cut (columns (V t)) b
  one : ∀ t, t.card = 1 → TraceTest q t (U t) d r e z
  two : ∀ t, t.card = 2 → 4 * (∑ j, mass (clip q (U t) j)) ≤ g
  cap : 2 * (2*e + 20*r/d + 8*z) ≤ g
  room1 : w M * a ≤ y
  room2 : w M ^ 2 * b ≤ y

theorem short_case [∀ t, DecidableEq (J' t)]
    {X : Factors D D J'} {Y : Factors D D L'}
    (h : Tests M q T X Y a b d r e z g y) (hq : Block q) (n : normSq T ≤ 1)
    (hd : 0 < d) (hr : 0 ≤ r) (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Low M (output q T) q g y (upperPart q X) (upperPart q X) (part q Y) := by
  have choice (t : Finset I) (u : t ∈ nonvoid I) (k : t.card ≤ 2) :
      t.card = 1 ∨ t.card = 2 := by
    have v := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp u).1)
    omega
  have hw : 0 ≤ w M := by unfold w; positivity
  constructor
  · intro t u k
    exact separate (h.split t u k) q
  · intro t u k
    unfold upperPart
    rcases choice t u k with l|l
    · rw [l,pow_one]
      exact (mul_le_mul_of_nonneg_left (first_level hq (h.split t u k) n (h.one t l)
        hd hr he) (by norm_num : (0:ℝ) ≤ 2)).trans h.cap
    · rw [total,l,show (2:ℝ)^2 = 4 by norm_num]
      exact h.two t l
  · intro t u k
    rcases choice t u k with l|l
    · rw [l,pow_one]
      exact (mul_le_mul_of_nonneg_left
        (variance_bound hq (h.split t u k) n ha (h.lower_one t l)) hw).trans h.room1
    · rw [l]
      exact (mul_le_mul_of_nonneg_left
        (variance_bound hq (h.split t u k) n hb (h.lower_two t l))
        (sq_nonneg _)).trans h.room2

end Growth.BeforeMask
end

/- Growth project. Extract a normalized, spread tensor from a large
   compressed upper covariance. The same vector works for every
   admissible letter. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TraceSelection
open Finset Join CutSlots SlotFilter DirectSumList Doubling SlotAction
open TraceLoss MovingMask BeforeMask
open scoped Classical
set_option maxHeartbeats 440000

variable {D Ω J I : Type} [Fintype D] [Fintype Ω] [Fintype J]
  {q p : D → ℝ} {L : J → ℝ} {U : J → (Ω → D) → ℝ}
  {a b r c k z h : ℝ}

structure Tighten (p q : D → ℝ) (L : J → ℝ) (U : J → (Ω → D) → ℝ)
    (a r c : ℝ) : Prop where
  mask : Block p
  subset : Nested p q
  rank : ∑ v, (q v - p v) ≤ r
  weights : ∀ j, 0 ≤ L j
  sum : ∑ j, L j ≤ 1
  norm : ∀ j, 0 < L j → normSq (U j) ≤ 1
  before : Marginal q L U a
  after : ∀ j, 0 < L j → ∀ i, Holds (one p i (U j)) (fun x => x = i) c

def Moves (p : D → ℝ) (X Y : (Ω → D) → ℝ) (b : ℝ) :=
  ∀ (R : D → D → ℝ) (δ η : ℝ), Dot R → Almost p R η → 0 ≤ η → Shift R X δ →
    Shift R Y (Real.sqrt (MovingMask.cost Ω D δ η/b))

theorem extract (t : Tighten p q L U a r c)
    (hq : Block q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b)
    (big : b + (Fintype.card Ω:ℝ) * (r*a) < TraceLoss.trace L U q) :
    ∃ (j : J) (Y : (Ω → D) → ℝ), 0 < L j ∧ normSq Y = 1 ∧ Sizes Y 1 (c/b) ∧
      Moves p (U j) Y b ∧ ∀ (n : ℕ) (u : ℝ), 0 ≤ u →
        Sizes (compress q (U j)) n u → Sizes Y n (u/b) := by
  obtain ⟨j,w,l⟩ := selection t.mask hq t.subset t.weights t.sum t.before ha t.rank hb.le big
  refine ⟨j,_,w,SlotFilter.unit (hb.trans l),?_,?_,?_⟩
  · exact SlotFilter.normalized (preserve_one t.mask hc (t.after j w)) hc hb l.le
  · exact fun _ _ _ h x y v => normalized_shift h t.mask x y (t.norm _ w) v hb l.le
  · intro n u hu g
    have s := sizes t.mask g hu
    rw [smaller t.mask t.subset] at s
    exact SlotFilter.normalized s hu hb l.le

theorem four [Nonempty D] (t : Tighten p q L U a r c)
    (hq : Block q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b)
    (big : b + (Fintype.card Ω:ℝ) * (r*a) < TraceLoss.trace L U q)
    (order : Fintype.card Ω = 4) (hk : 0 < k) (hz : 0 ≤ z)
    (top : ∀ j, 0 < L j → 1/k ≤ L j)
    (pairs : ∀ j, 0 < L j → Sizes (compress q (U j)) 2 (z/L j)) :
    let d : ℝ := Fintype.card D
    ∃ (j : J) (W : (Fin 6 → D) → ℝ), 0 < L j ∧ normSq W = 1 ∧
      Sizes W 1 (d*(c/b*(c/b))) ∧ Sizes W 2 (d*(z*k/b*(c/b))) ∧
      ∀ R δ η, Dot R → Almost p R η → 0 ≤ η → Shift R (U j) δ →
        Shift R W (2*Real.sqrt d * Real.sqrt (MovingMask.cost Ω D δ η/b)) := by
  intro d
  obtain ⟨j,Y,w,e,u,m,v⟩ := extract t hq ha hc hb big
  have eq : z/L j ≤ z*k := by
    have a' := (div_le_iff₀ hk).mp (top j w)
    rw [div_le_iff₀ w,mul_assoc,mul_comm k]
    exact le_mul_of_one_le_right hz a'
  have s : Sizes (compress q (U j)) 2 (z*k) := fun _ h => weaker (pairs j w _ h) eq
  obtain ⟨W,y,g,f,b'⟩ := SlotAction.four order e (by positivity) (by positivity) u
    (v _ _ (by positivity) s)
  exact ⟨j,W,w,y,g,f,fun R δ η h l r x => b' R _ h (m R δ η h l r x)⟩

variable [DecidableEq I] {s : Finset I} {V : J → (Option s → D) → ℝ}

def family (L : J → ℝ) (V : J → (Option s → D) → ℝ)
    (j : J) (a : D) (x : s → D) := Real.sqrt (L j) * flatten (V j) x a

omit [Fintype J] in
theorem mass_eq (q : D → ℝ) (j : J) (w : 0 ≤ L j) :
    mass (clip q (family L V) j) = L j * normSq (compress q (V j)) := by
  rw [← measure _ (extra s D),mass,mass,sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have u : keep q (extra s D (x,a)) = q a * allIn q s x := by
    rw [keep,Fintype.prod_option]
    rfl
  simp only [clip,OneInput.masked,ScalarResidual.mask,family,flatten,compress,u,
    mul_pow,Real.sq_sqrt w]
  ring

theorem as_trace (q : D → ℝ) (w : ∀ j, 0 ≤ L j) :
    ∑ j, mass (clip q (family L V) j) = TraceLoss.trace L V q :=
  sum_congr rfl fun j _ => mass_eq _ j (w j)


open ProperCuts

variable {M : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Nonempty D] [DecidableEq D]
  {ρ τ μ : ℝ}

def Spread (M : Type) [Fintype M] (p : D → ℝ) (X : (Ω → D) → ℝ) (c b ρ τ μ : ℝ) :=
  ∃ W : (Option (Fin 5) → D) → ℝ, normSq W = 1 ∧
    All W ((Fintype.card D:ℝ)^3*(c/b)^4) ∧
    (∀ R δ η, Dot R → Almost p R η → 0 ≤ η → Shift R X δ →
      Shift R W (4*(Fintype.card D)*Real.sqrt (MovingMask.cost Ω D δ η/b))) ∧
    ∀ q, Block q → Good M W q μ ρ τ

omit [DecidableEq I] in
theorem alternative (t : Tighten p q L U a r c) (h : Fintype.card Ω = 3)
    (hq : Block q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b)
    (hr : 0 < ρ) (ht : 0 < τ)
    (room : let d : ℝ := Fintype.card D
            d*charge (2/(Fintype.card M:ℝ)) (d^3*(c/b)^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) :
    TraceLoss.trace L U q ≤ b + (Fintype.card Ω:ℝ)*(r*a) ∨
      ∃ j, 0 < L j ∧ Spread M p (U j) c b ρ τ μ := by
  rcases le_or_gt (TraceLoss.trace L U q) (b + (Fintype.card Ω:ℝ)*(r*a)) with v|v
  · exact Or.inl v
  obtain ⟨j,Y,w,e,u,m,_⟩ := extract t hq ha hc hb v
  obtain ⟨W,y,g,f,k⟩ := from_three M h e u (by positivity) hr ht room pad
  exact .inr ⟨j,w,W,y,g,(fun R δ η b' l z x => f R _ b' (m R δ η b' l z x)),k⟩

theorem second_level (t : Tighten p q L V a r c) (h : s.card = 2)
    (hq : Block q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b)
    (hr : 0 < ρ) (ht : 0 < τ)
    (room : let d : ℝ := Fintype.card D
            d*charge (2/(Fintype.card M:ℝ)) (d^3*(c/b)^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) {g : ℝ} (hg : 4*(b+3*(r*a)) ≤ g) :
    4 * (∑ j, mass (clip q (family L V) j)) ≤ g ∨
      ∃ j, 0 < L j ∧ Spread M p (V j) c b ρ τ μ := by
  have order : Fintype.card (Option s) = 3 := by simp [h]
  rcases alternative t order hq ha hc hb hr ht room pad with v|v
  · rw [as_trace _ t.weights]
    rw [order] at v
    norm_num at v
    exact .inl ((mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 4)).trans hg)
  · exact .inr v

end Growth.TraceSelection
end
