/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhGridSavings

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A fully specified block plan with no residual asymptotic assumptions beyond a scale cutoff. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem GridCovers.ready (grid : GridCovers t n A)
    (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^71300000)
    (floor : 53000000 ≤ A) (inc : d*t^4 ≤ t^A) :
    ∃ plan : BandPlan d n, plan.FitsCell t ∧ plan.η = gridTheta t ∧
      plan.c = 1/10^24 ∧ plan.q 0+plan.v*4 ≤ t^(A+3) := by
  obtain ⟨e,l,c⟩ := probe_degree s dim
  obtain ⟨k,b,a,g⟩ := grid_numbers dp
  have h : d ≤ 2^(2^e) := (Nat.le_self_pow (by decide) _).trans l
  have p : 0 ≤ gridTheta t := (inv_pos.mpr (tower_pos _ _)).le
  have j : 0 < probeBits (2^e) := by unfold probeBits; positivity
  have tp : 0 < t := by omega
  let plan : BandPlan d n :=
    { a := 1/10^52, b := 1/10^52, c := 1/10^24, η := gridTheta t
      t := 10^49, k := gridCount d, j := gridCount d, l := 2^e, e := e,
      J := probeBits (2^e), h := 2^e, z := 6, N := t, p := heightN t 26221270,
      u := t, w := gridCount d, v := t^26224603
      H := fun i => t^(A+4*i), K := fun i => t^(A+4*i), q := fun i => t^(A+4*i+2)
      hc := by norm_num
      ha := by norm_num
      hb := by norm_num
      small := by norm_num
      many := by norm_num
      budget := b, jk := k, scale := a, dyadic := rfl
      dim := by exact_mod_cast l
      enough := probe_enough _, eta := p, pos := j, blocks := h
      fit := probe_depth e c, precision := grid_precision big s
      depth := probe_pulse, hp := height_pos _ _, hw := k, grid := g
      last := grid_last big s dp dim A
      cost := fun i _ => grid_cost big s dp dim (by omega : 53000000 ≤ A+4*i)
        (inc.trans (Nat.pow_le_pow_right tp (by omega)))
      price := fun _ _ => le_rfl
      saving := fun i _ => grid_savings big e c A i
      fine := grid_fine big
      step := fun i _ => grid i }
  exact ⟨plan,⟨grid_span big,le_rfl,grid_fit big s⟩,rfl,rfl,grid_bits big floor⟩

end

/-! The projected trace implication with the packing and word budgets discharged. -/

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

def PowersOn (X : Rot E) (P : Submodule ℝ E) (n l : ℕ) : Prop :=
  0 < l ∧ l ≤ finrank ℝ E ∧ 0 < n ∧
  dR E-realTr P.starProjection ≤ 1/10^24/4*dR E ∧
  dR E * (∑ k ∈ range l, tau (P.starProjection*op (X^k))^2) ≤ 1/10^24/16*l*n

theorem FieldDesign.grid_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (grid : GridCovers t n A) (floor : 53000000 ≤ A) (inc : finrank ℝ E*t^4 ≤ t^A)
    (pow : PowersOn X P n l)
    (v : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26231270) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26234603 η) T
      (heightN t 26231270) Y)
    (sep : UDSeparated A₁ (2*gridTheta t)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(t^(A+3)) := by
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨plan,f,h,c,u⟩ := grid.ready z.big g d z.dim floor inc
  obtain ⟨pl,le,pn,hi,wt⟩ := pow
  have b : FitsBands X plan :=
    bands_from_powers pl le pn (by rw [c]; exact hi) (by rw [c]; exact wt)
  have fine : plan.η ≤ cellRadius E := h.le.trans (grid_radius z.big g d z.dim)
  rw [← h] at sep
  obtain ⟨C,a,b,e⟩ := m.many_conjugates z f fine b v w sep
  exact ⟨C,a,b,e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))⟩

end

/-! The cost at the actual dimension, with no assumption that the dimension is a power. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

structure BandBill (t d k b : ℕ) : Prop where
  available : ∃ n A : ℕ, 0 < n ∧ d*t^10000 ≤ t^k*n ∧
    GridCovers t n A ∧ 53000000 ≤ A ∧ d*t^4 ≤ t^A ∧ t^(A+3) ≤ d*t^b

theorem band_bill (big : 120000000 ≤ t) (low : t^70479000 < d) (dim : d ≤ t^71300000)
    (enough : 4 ≤ r) (space : k ≤ 70479000)
    (give : ∀ e, 70479000 < e → e ≤ 71300000 →
      GridCovers t (t^(e+10000-k)) (e+r)) :
    BandBill t d k (r+4) := by
  have tp : 0 < t := by omega
  have ex : ∃ e : ℕ, d ≤ t^e := ⟨_,dim⟩
  let e := Nat.find ex
  have hi : e ≤ 71300000 := Nat.find_min' ex dim
  have u : d ≤ t^e := Nat.find_spec ex
  have l : 70479000 < e := by
    by_contra! j
    exact low.not_ge (u.trans (Nat.pow_le_pow_right tp j))
  have p : t^(e-1) < d := lt_of_not_ge (Nat.find_min ex (by omega : e-1 < e))
  refine ⟨t^(e+10000-k),e+r,by positivity,?_,give e l hi,by omega,?_,?_⟩
  · rw [← pow_add,Nat.add_sub_of_le (by omega : k ≤ e+10000),pow_add]
    exact Nat.mul_le_mul_right _ u
  · rw [pow_add]
    exact Nat.mul_le_mul u (Nat.pow_le_pow_right tp enough)
  · rw [show e+r+3=e-1+(r+4) by omega,pow_add]
    exact Nat.mul_le_mul_right _ p.le

end

/-! Two explicit budgets for the power tests at ratio 11 to 5. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Prior.middle_bill (cp : Prior H 1153847 4153870) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^70479000 < d) (dim : d ≤ t^71300000) :
    BandBill t d 8000000 16361604 := by
  refine band_bill (r:=16361600) big low dim (by decide) (by decide) ?_
  intro e l h
  exact Prior.grid cp big start (by omega) (by omega) (by omega) (by omega) le_rfl

theorem Prior.peak_bill (cp : Prior H 1153847 4153870) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^70479000 < d) (dim : d ≤ t^71300000) :
    BandBill t d 12960000 9493904 := by
  refine band_bill (r:=9493900) big low dim (by decide) (by decide) ?_
  intro e l h
  exact Prior.grid cp big start (by omega) (by omega) (by omega) (by omega) le_rfl

theorem Prior.long_bill (cp : Prior H 1153847 4153870) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^70479000 < d) (dim : d ≤ t^71300000) :
    BandBill t d 14985000 6690004 := by
  refine band_bill (r:=6690000) big low dim (by decide) (by decide) ?_
  intro e l h
  exact Prior.grid cp big start (by omega) (by omega) (by omega) (by omega) le_rfl

theorem Prior.first_bill (cp : Prior H 1153847 4153870) (start : H ≤ t)
    (big : 120000000 ≤ t) (low : t^70479000 < d) (dim : d ≤ t^71300000) :
    BandBill t d 20277000 1200804 := by
  refine band_bill (r:=1200800) big low dim (by decide) (by decide) ?_
  intro e l h
  exact Prior.grid cp big start (by omega) (by omega) (by omega) (by omega) le_rfl

end

/-! A band condition stated without any cost-plan data. -/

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

def LightAt (X : Rot E) (t k : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → finrank ℝ E*t^10000 ≤ t^k*n →
    ((bandLoss (angleBand X) n).card:ℝ) ≤ 1/10^24*dR E

omit [DecidableEq (Rot E)] in
theorem light_power (s : ProbeSpace t) (pl : 0 < l)
    (hi : l ≤ finrank ℝ E) (lo : t^k ≤ l)
    (small : dR E-realTr P.starProjection ≤ 1/10^24/4*dR E)
    (powers : ∑ i ∈ range l, tau (P.starProjection*op (X^i))^2 ≤ (t:ℝ)^5000) :
    LightAt X t k := by
  intro n pn v
  have big : (16:ℝ)*10^24 ≤ t := by
    exact_mod_cast (le_trans (by decide) s.large : 16*10^24 ≤ t)
  have tp : (1:ℝ) ≤ t := by linarith only [big]
  have a : (16:ℝ)*10^24*(t:ℝ)^5000 ≤ (t:ℝ)^10000 := by
    refine (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (t:ℝ)^5000)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ tp (by decide)
  have b : dR E*(t:ℝ)^10000 ≤ (l:ℝ)*n := by
    unfold dR
    exact_mod_cast v.trans (Nat.mul_le_mul_right _ lo)
  have c : dR E*(∑ i ∈ range l, tau (P.starProjection*op (X^i))^2) ≤
      1/10^24/16*l*n := by
    refine (mul_le_mul_of_nonneg_left powers (show 0 ≤ dR E from Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ dR E from Nat.cast_nonneg _),b]
  refine (angle_band_loss pl hi pn small c).trans_eq ?_
  ring

end

/-! The count for conjugates of a word with light spectral bands, at actual dimension. -/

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

theorem FieldDesign.count_light (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (bill : BandBill t (finrank ℝ E) k A)
    (light : LightAt X t k)
    (v : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26231270) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 26234603 η) T
      (heightN t 26231270) Y)
    (sep : UDSeparated A₁ (2*gridTheta t)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(finrank ℝ E*t^A) := by
  obtain ⟨n,r,pn,l,grid,floor,inc,cost⟩ := bill.available
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨plan,f,h,c,u⟩ := grid.ready z.big g d z.dim floor inc
  have b : FitsBands X plan := by
    unfold FitsBands
    rw [c]
    exact light n pn l
  have fine : plan.η ≤ cellRadius E := h.le.trans (grid_radius z.big g d z.dim)
  rw [← h] at sep
  obtain ⟨C,a,b,e⟩ := m.many_conjugates z f fine b v w sep
  exact ⟨C,a,b,e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (u.trans cost)))⟩

end

/-! The two uniform conjugate counts under the original pair of covered-product estimates. -/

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

def CountAt (D T : Finset (Rot E)) (η : ℝ) (t k b : ℕ) :=
  ∀ X, LightAt X t k →
    AtMost (D^windowN t 26234603 η) T (heightN t 26231270) X →
    ∀ A : Finset (Rot E), (∀ Y ∈ A, AtMost (D^windowN t 26234603 η) T
      (heightN t 26231270) Y) →
    UDSeparated A (2*gridTheta t) →
    ∃ C ⊆ A.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A.card ≤ C.card*2^(finrank ℝ E*t^b)

def BothCounts (D T : Finset (Rot E)) (η : ℝ) (t : ℕ) :=
  CountAt D T η t 14985000 6690004 ∧ CountAt D T η t 8000000 16361604

theorem FieldDesign.peak_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (cp : Prior r 1153847 4153870) (b : r ≤ t) :
    CountAt (relatives s B) T η t 12960000 9493904 := by
  intro X f x A w sep
  exact m.count_light z g (Prior.peak_bill cp b z.big z.high z.dim) f x w sep

theorem FieldDesign.first_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (cp : Prior r 1153847 4153870) (b : r ≤ t) :
    CountAt (relatives s B) T η t 20277000 1200804 := by
  intro X f x A w sep
  exact m.count_light z g (Prior.first_bill cp b z.big z.high z.dim) f x w sep

theorem FieldDesign.both_counts (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (_old : Earlier u) (_a : u ≤ t) (cp : Prior r 1153847 4153870) (b : r ≤ t) :
    BothCounts (relatives s B) T η t := by
  constructor
  · intro X f x A w sep
    exact m.count_light z g (Prior.long_bill cp b z.big z.high z.dim) f x w sep
  intro X f x A w sep
  exact m.count_light z g (Prior.middle_bill cp b z.big z.high z.dim) f x w sep

theorem FieldData.counts [Finite I]
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1153847 4153870) (b : r ≤ t) :
    ∃ T Q law, FieldDesign t p (relatives s B) T J K Q law η ∧
      BothCounts (relatives s B) T η t := by
  obtain ⟨T,Q,law,m⟩ := z.design
  exact ⟨T,Q,law,m,m.both_counts z g old a cp b⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
