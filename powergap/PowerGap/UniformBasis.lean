/- Growth project. Passing between arbitrary covers at different indices.
   Apache-2.0. -/
module
public import PowerGap.UniformScale
public import PowerGap.FrontExponents
public import PowerGap.WideTransfer
public import PowerGap.RatioGeometric
public import PowerGap.RatioComplete

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch.UniformTime

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
  {W D : Finset (E ≃ₗᵢ[ℝ] E)} {B : Finset (E →L[ℝ] E)}
  {n H c m p q a b : ℕ}

variable {t r i j l h d : ℕ}

set_option exponentiation.threshold 4000000000

def duration (t l i : ℕ) : ℕ := 2^(i*t^l)

theorem zero_duration (t l : ℕ) : duration t l 0 = 1 := by simp [duration]

theorem duration_bound (big : 4 ≤ t) (many : j ≤ t) (room : l+1 ≤ h)
    (hi : i ≤ j) : duration t l i ≤ 2^(t^h) := by
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_right _ (hi.trans many)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) room

def SteadyLengths (t r d l j : ℕ) : Prop :=
  ∀ i, i < j → ∀ u, AtScale t r i u →
    LimitedPacking (2^(t^l)) (t^d) (2^(u^(2*r))) (u^(2*r+4))

theorem retain (g : CenterCover W (2^(t^h)) B)
    (fine : ((↑(2^(t^h) : ℕ):ℝ)^100)⁻¹ ≤ 1/4000)
    (big : 4 ≤ t) (pos : 0 < r) (width : 2*r+1 ≤ t)
    (many : j ≤ t) (room : l+1 ≤ h)
    (dim : finrank ℝ E ≤ t^d) (sep : Packed W)
    (start : 2^(t^(2*r)) ≤ W.card)
    (test : SteadyLengths t r d l j) (hi : i ≤ j) :
    ∃ u : ℕ, AtScale t r i u ∧ ∃ D ⊆ (symmetric W)^(duration t l i),
      Packed D ∧ 2^(u^(2*r)) ≤ D.card := by
  induction i with
  | zero =>
    refine ⟨t,first_scale _ _,W,?_,sep,start⟩
    rw [zero_duration,pow_one]
    exact fun x hx => mem_insert_of_mem (mem_union_left _ hx)
  | succ i ih =>
    obtain ⟨u,a,F,sub,s,k⟩ := ih (by omega)
    obtain ⟨v,b⟩ := find_scale pos width (i+1)
    have q : duration t l i * 2^(t^l) ≤ duration t l (i+1) := by
      unfold duration
      rw [← pow_add,Nat.succ_mul]
    have o := q.trans (duration_bound big many room hi)
    have y := (Nat.le_mul_of_pos_left _ (by unfold duration; positivity)).trans o
    obtain ⟨V,w,z,f⟩ := g.step fine (by positivity) y o
      dim (test i hi u a) sub s k
    refine ⟨v,b,V,w.trans (pow_subset_pow_right (mem_insert_self _ _) q),z,?_⟩
    exact (Nat.pow_le_pow_right (by decide) (a.next b big)).trans f.le

theorem lift_rotation {t r j l h d : ℕ} (big : 4 ≤ t) (pos : 0 < r)
    (width : 2*r+1 ≤ t) (many : j ≤ t) (room : l+1 ≤ h)
    (endpt : d < r+j) (test : SteadyLengths t r d l j) :
    RotationPacking (2^(t^h)) (t^d) (2^(t^(2*r))) := by
  intro E _ _ _ _ W B dim size sep cent cover
  by_contra! start
  have g : CenterCover W (2^(t^h)) B := ⟨cent,cover⟩
  have fine := power_precision (h := h) big
  obtain ⟨u,a,D,sub,z,k⟩ := retain g fine big pos width many room dim sep start test le_rfl
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (a.last big endpt)).not_ge
    (k.trans ((g.limit fine (duration_bound big many room le_rfl) sub z).trans size))

end Sketch.UniformTime
end BGT.Gap.Power.Rotations
end
@[expose] public noncomputable section
namespace Growth.Uniform
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
open BGT.Gap.Power.Rotations.Sketch
open Finset Module
open scoped Pointwise RealInnerProductSpace

set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

section
variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem grid_shift (pos : 0 < t) (pd : 0 < D) (l : y^D ≤ t^n)
    (v : n*w ≤ D*x) : y^w ≤ t^x := by
  apply (Nat.pow_le_pow_iff_left pd.ne').mp
  rw [← pow_mul,← pow_mul,mul_comm w,mul_comm x,pow_mul y]
  exact (Nat.pow_le_pow_left l w).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right pos v))

theorem shrink_prec (pp : 0 < p) (len : p ≤ q) :
    ((q:ℝ)^100)⁻¹ ≤ ((p:ℝ)^100)⁻¹ := by
  have low : 0 < (p:ℝ) := by exact_mod_cast pp
  have high : 0 < q := pp.trans_le len
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_left₀ low.le (by exact_mod_cast len) 100)

theorem cover_relax (cp : CoveredProducts p d (2^G) H)
    (pp : 0 < p) (len : p ≤ q) (dim : n ≤ d) (cheap : G ≤ A)
    (budget : U ≤ H) : CoveredProducts q n (2^A) U := by
  intro E _ _ _ _ W B d' h sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) cheap)
  refine cp W B (d'.trans dim) (h.trans (Nat.pow_le_pow_right (by decide) budget)) sep ?_
  intro X hx
  obtain ⟨Y,l,e⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) len hx)
  exact ⟨Y,l,e.trans (shrink_prec pp len)⟩


end

variable {u v e j g d h T t x y a n k b : ℕ}

def Local (h d t : ℕ) : Prop :=
  ∀ y ≥ t, CoveredProducts (2^(t^(h-1))) (t^d) (2^(y^(d+h))) (y^(d+h+512))

def Covers (h d : ℕ) : Prop := ∃ T, ∀ t ≥ T, Local h d t

theorem Covers.inflate (seed : Covers h d) (np : 0 < n) :
    Covers (h*n) (d*n) := by
  obtain ⟨T,base⟩ := seed
  refine ⟨T+1,?_⟩
  intro t ht y hy
  have tp : 0 < t := by omega
  have yp : 0 < y := by omega
  have z : CoveredProducts (2^((t^n)^(h-1))) ((t^n)^d)
      (2^((y^n)^(d+h))) ((y^n)^(d+h+512)) := base (t^n) (le_trans (by omega : T ≤ t)
    (Nat.le_self_pow np.ne' _)) (y^n) (Nat.pow_le_pow_left hy _)
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm n d,
    Nat.mul_add n d,Nat.mul_comm n d,Nat.mul_comm n h,Nat.mul_add n (d+h),
    Nat.mul_add n d,Nat.mul_comm n d,Nat.mul_comm n h] at z
  have r : n*(h-1) ≤ h*n-1 := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm]
    omega
  have grow := Nat.le_mul_of_pos_left 512 np
  intro F _ _ _ _ S B
  exact cover_relax (U:=y^(d*n+h*n+512)) z (by positivity) (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right tp r)) le_rfl le_rfl (Nat.pow_le_pow_right yp (by omega)) S B

/-- One change of both bases, with the cover budget independent of the length. -/
theorem regrid (given : ∀ s ≥ T, Local h d s) (p : 1 ≤ d)
    (large : 2*(d+h+512)+1 ≤ T) (size : T^d ≤ t) (xp : 1 ≤ x)
    (len : (x+1)*h ≤ d*k)
    (volume : (x+1)*(d+h+512) ≤ d*b)
    (adjust : (a+1)*(d+h) ≤ (d+h+512)*b)
    (order : b ≤ a) :
    CoveredProducts (2^(t^k)) (t^x) (2^(t^b)) (t^a) := by
  have tg : T ≤ t := (Nat.le_self_pow (by omega : d ≠ 0) _).trans size
  have tp : 0 < t := by omega
  have low : T^d ≤ t^x := size.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨s,st,lo,hi⟩ := Fractional.round p (by omega : 2*d+1 ≤ T) low
  have cost : s^d ≤ t^(x+1) := by
    rw [pow_succ']
    exact hi.trans (Nat.mul_le_mul_right _ (by omega))
  have step : s^(h-1) ≤ t^k :=
    (Nat.pow_le_pow_right (by omega : 0 < s) (Nat.sub_le h 1)).trans
      (grid_shift tp p cost len)
  have price : s^(d+h+512) ≤ t^a :=
    (grid_shift tp p cost volume).trans (Nat.pow_le_pow_right tp order)
  obtain ⟨z,zs,lb,ub⟩ := Fractional.round (D:=d+h+512)
    (lt_of_lt_of_le (by decide : 0 < (512:ℕ)) (Nat.le_add_left _ _)) (large.trans st) price
  have fee : z^(d+h+512) ≤ t^(a+1) := by
    rw [pow_succ' t a]
    exact ub.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ t))
  intro F _ _ _ _ V B
  exact cover_relax (given _ st _ zs) (by positivity)
    (Nat.pow_le_pow_right (by decide) step) lo (grid_shift tp (by omega) fee adjust) lb V B

def Grid (u v t e j g : ℕ) : Prop :=
  ∀ i : ℕ, CoveredProducts (2^(t^(E v-10000*u))) (t^(narrow u e j))
    (2^(t^(cash u v e g+4*i))) (t^(cash u v e g+4*i+6))

theorem grid (given : ∀ s ≥ T, Local (E v) (old u v) s)
    (pos : 50000 ≤ u) (ratio : 8*u ≤ v)
    (large : 2*(Z u v+512)+1 ≤ T) (size : T^(old u v) ≤ t)
    (base : 550000*v ≤ e) (lim : j ≤ 165000*v) (r : g+3000*u ≤ E v)
    (ok : Fits u v e j g) : Grid u v t e j g := by
  intro i
  obtain ⟨x,l,a,b,_⟩ := actual_grid (by omega) ratio base lim r ok i
  have w := Nat.mul_le_mul_left (old u v)
    (Nat.le_add_right (cash u v e g) (4*i))
  intro F _ _ _ _ V B
  exact regrid (k:=E v-10000*u) (b:=cash u v e g+4*i) (a:=cash u v e g+4*i+6)
    given (by unfold old; omega) large size x
    (by rw [Nat.mul_comm (old u v)];exact l) (a.trans w) b (by omega) V B

def AllGrids (u v t : ℕ) : Prop :=
  ∀ e, 550000*v ≤ e → e ≤ nextDim u v →
    Grid u v t e (165000*v) (fast u v) ∧
    ∀ j, 57200*v ≤ j → j ≤ 165000*v → ∀ g ≤ flex v j, Grid u v t e j g

theorem all_grids (given : ∀ s ≥ T, Local (E v) (old u v) s)
    (pos : 50000 ≤ u) (ratio : 8*u ≤ v)
    (large : 2*(Z u v+512)+1 ≤ T) (size : T^(old u v) ≤ t) :
    AllGrids u v t := by
  intro e base cap
  refine ⟨grid given pos ratio large size base le_rfl
    (by unfold E fast;omega) (all_fast ratio cap base),?_⟩
  intro j lo hi g hg
  have a := (flex_bound ratio lo hi).1
  exact grid given pos ratio large size base hi (by omega) (all_flex ratio cap base lo hi hg)

def FreeGrid (u v t : ℕ) : Prop :=
  ∀ z ≥ t, CoveredProducts (2^(t^toll u v)) (t^free u v)
    (2^(t^free u v*z^(toll u v+1))) (2*(t^free u v)*z^(toll u v+1)*t^3)

theorem six_floor {a b : ℕ} (low : a/2 ≤ b) (pos : 0 < b) :
    2*a ≤ b*6 := by omega

theorem free_grid (given : ∀ s ≥ T, Local (E v) (old u v) s)
    (pos : 50000 ≤ u) (ratio : 8*u ≤ v)
    (large : 2*(Z u v+512)+1 ≤ T) (size : T^(old u v) ≤ t) :
    FreeGrid u v t := by
  obtain ⟨l,a,b,_⟩ := at_bottom (by omega) ratio
  have op : 1 ≤ old u v := by unfold old; omega
  have fp : 1 ≤ free u v := by unfold free old; omega
  have tg : T ≤ t := (Nat.le_self_pow (by omega : old u v ≠ 0) _).trans size
  have lower : 2*(free u v+toll u v)+1 ≤ t := by
    unfold free toll
    unfold Z at large
    omega
  have high : 6 ≤ t := by omega
  have tp : 0 < t := by omega
  intro z hz
  let G := t^free u v*z^(toll u v+1)
  have small : t^(free u v+toll u v) ≤ G/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [pow_add,Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hz _) (by omega)
  obtain ⟨w,wt,lo,hi⟩ := Fractional.round (by omega) lower small
  have bp : 0 < w := by omega
  have p : w^(free u v+toll u v) ≤ G := by omega
  have q : 2*(t^free u v)*z^(toll u v+1)*t^3 ≤ w^(free u v+toll u v+4) := by
    rw [Nat.mul_assoc 2]
    change 2*G*t^3 ≤ _
    have wp : 0 < w^(free u v+toll u v) := Nat.pow_pos bp
    have room : 2*G ≤ w^(free u v+toll u v)*6 := six_floor lo wp
    refine (Nat.mul_le_mul room (Nat.pow_le_pow_left wt 3)).trans ?_
    rw [pow_add w (free u v+toll u v) 4,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [show (4:ℕ) = 3+1 by decide,pow_succ' w 3]
    exact Nat.mul_le_mul_right _ (high.trans wt)
  have price : t^(free u v+toll u v+4) ≤ w^(free u v+toll u v+4) :=
    Nat.pow_le_pow_left wt _
  have sx : T^old u v ≤ t^free u v := size.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨s,st,cap,cost⟩ := Fractional.round op (by unfold Z at large;omega : 2*old u v+1 ≤ T) sx
  have mul : s^old u v ≤ t^(free u v+1) := by
    rw [pow_succ']
    exact cost.trans (Nat.mul_le_mul_right _ (by omega))
  have rg : s^(E v-1) ≤ t^toll u v :=
    (Nat.pow_le_pow_right (by omega : 0 < s) (Nat.sub_le _ 1)).trans
      (grid_shift tp op mul l)
  have pu : s^(Z u v+512) ≤ w^(free u v+toll u v+4) :=
    (grid_shift tp op mul a).trans price
  obtain ⟨y,ys,pl,pc⟩ := Fractional.round (D:=Z u v+512)
    (lt_of_lt_of_le (by decide : 0 < (512:ℕ)) (Nat.le_add_left _ _)) (large.trans st) pu
  have yb : y^(Z u v+512) ≤ w^(free u v+toll u v+5) := by
    rw [show free u v+toll u v+5 = free u v+toll u v+4+1 by omega,
      pow_succ' w (free u v+toll u v+4)]
    exact pc.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ w))
  intro F _ _ _ _ V B
  exact cover_relax (given _ st _ ys) (by positivity) (Nat.pow_le_pow_right (by decide) rg)
    cap ((grid_shift bp (by omega) yb b).trans p) (q.trans pl) V B

def Step : Prop :=
  ∀ u v, 50000 ≤ u → 8*u ≤ v → v ≤ u*u → ∃ L, ∀ t ≥ L,
    AllGrids u v t → FreeGrid u v t → Local (E v) (nextDim u v) t

theorem move (step : Step) (pos : 50000 ≤ u) (ratio : 8*u ≤ v)
    (room : v ≤ u*u) (start : Covers (E v) (old u v)) :
    Covers (E v) (nextDim u v) := by
  obtain ⟨T₀,h₀⟩ := start
  let T := max T₀ (2*(Z u v+512)+1)
  have large : 2*(Z u v+512)+1 ≤ T := le_max_right _ _
  have given : ∀ s ≥ T, Local (E v) (old u v) s :=
    fun _ h => h₀ _ ((le_max_left _ _).trans h)
  obtain ⟨L,l⟩ := step _ _ pos ratio room
  refine ⟨max L (T^old u v),fun t ht => ?_⟩
  obtain ⟨h,w⟩ := max_le_iff.mp ht
  exact l t h (all_grids given pos ratio large w) (free_grid given pos ratio large w)

/-- No condition on the ratio d/h is needed to pass from these covers
to the separated-centre rotation estimate. We can use d enlargements
because d ≤ t. -/
theorem packing {r : ℕ} (given : Local h d t) (hp : 1 ≤ h)
    (big : 4 ≤ t) (size : d+h+1 ≤ t) (eq : d+h=2*r) :
    RotationPacking (2^(t^h)) (t^d) (2^(t^(d+h))) := by
  rw [eq]
  apply UniformTime.lift_rotation (r:=r) (d:=d) (h:=h) (j:=d) (l:=h-1) big (by omega)
    (by omega) (by omega) (by omega) (by omega)
  intro i hi y scale F _ _ _ _ G W dim num sep _ cover
  have yp : 0 < y := by have := scale.lower;omega
  have cnt := num.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right yp (by omega : 2*r+4 ≤ d+h+512)))
  have z := given y scale.lower G W dim cnt sep cover
  rw [eq] at z
  exact z

theorem one_rotation (h : Local (E v) (nextDim u v) t)
    (pos : 50000 ≤ u) (ratio : 8*u ≤ v) (size : 2*nextDim u v+1 ≤ t) :
    RotationPacking (2^(t^(E v))) (t^nextDim u v) (2^(t^(nextDim u v+E v))) := by
  have eq : nextDim u v+E v = 2*(440000*v-110000*u) := by unfold nextDim E;omega
  have q : 1 ≤ E v ∧ E v ≤ nextDim u v := by unfold nextDim E;omega
  intro F _ _ _ _ G W
  have low : 4 ≤ t := by unfold E at q;omega
  exact packing h q.1 low (by omega) eq G W

universe w

def Both (α : ℝ) : Prop :=
  (∃ c, Certificate.{w} α c) ∧ (∃ c, Ratio.CompleteCertificate.{w} α c)

theorem to_growth (pos : 50000 ≤ u) (ratio : 8*u ≤ v)
    (given : Covers (E v) (nextDim u v)) :
    Both.{w} (1+(nextDim u v:ℝ)/E v) := by
  obtain ⟨T₀,h⟩ := given
  let T := max T₀ (2*nextDim u v+1)
  let N := T^nextDim u v+20000000000000
  have size : 2*nextDim u v+1 ≤ T := le_max_right _ _
  have p : 0 < E v := by unfold E;omega
  have lo : 2*E v ≤ nextDim u v := by unfold E nextDim;omega
  have hi : nextDim u v ≤ 3*E v := by unfold E nextDim;omega
  have packs (t : ℕ) (ht : T ≤ t) :
      RotationPacking (2^(t^(E v))) (t^nextDim u v) (2^(t^(nextDim u v+E v))) :=
    one_rotation (h _ ((le_max_left _ _).trans ht)) pos ratio (size.trans ht)
  have low : (2:ℝ) ≤ (nextDim u v:ℝ)/E v :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast lo)
  have high : (nextDim u v:ℝ)/E v ≤ 3 :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hi)
  have lower : 51/25 ≤ 1+(nextDim u v:ℝ)/E v := by linarith only [low]
  have nn : 0 < 1+(nextDim u v:ℝ)/E v := by positivity
  constructor
  · have big : 20000000000000 ≤ N := Nat.le_add_left _ _
    have lev := Fractional.levels_wide p (by omega) hi le_rfl size
      (show T^nextDim u v ≤ N from Nat.le_add_right _ _) big packs
    have lm : 100 ≤ 4*N^2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) N;omega
    exact ⟨_,lev.certificate_wide lm (by positivity) high⟩
  · obtain ⟨r,rp,ev⟩ := Ratio.relative_of_rotation p (by omega) hi le_rfl size packs lower
    obtain ⟨d,dp,f⟩ := Ratio.full_of_uniform nn rp ev
    obtain ⟨c,cp,g⟩ := f.complete lower (by linarith only [high]) dp
    exact ⟨c,g.certificate cp nn le_rfl⟩

theorem explicit_ratio (m : ℕ) (pos : 50000 ≤ u) (val : v=8*(2^m*u)) :
    1+(nextDim u v:ℝ)/E v = 4-1/(8*2^m:ℝ) := by
  have qp : 0 < 2^m := Nat.pow_pos (by decide)
  have ep : 0 < E v := by
    unfold E
    rw [val]
    have q : 0 < u := by omega
    positivity
  have f : (8*2^m:ℝ)*(E v+nextDim u v)+E v=(8*2^m:ℝ)*(4*E v) :=
    by exact_mod_cast exact_ratio m val
  field_simp
  linarith only [f]

/-- A conditional common endpoint. Both assumptions concern coverings of products
of rotations. The first is the fixed starting case and the second is the missing
local implication with two explicit families of smaller-dimensional estimates. -/
theorem approach (seed : Covers 27188000 74767000) (step : Step) (m : ℕ) :
    Both.{w} (4-1/(8*2^m:ℝ)) := by
  let a := 8*2^m
  let u := 6797*(a+50000)
  let v := 8*(2^m*u)
  have big : 50000 ≤ u := by unfold u;omega
  have dv : 6797 ∣ u := ⟨_,rfl⟩
  have eq : v = a*u := (Nat.mul_assoc 8 (2^m) u).symm
  have h : 8*u ≤ v := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have room : v ≤ u*u := eq.le.trans (Nat.mul_le_mul_right _ (by unfold u;omega))
  have r := iterate (P:=Covers) (fun _ hn => seed.inflate hn)
    (fun _ _ p q w => move step p q w) m big dv (rfl : v=8*(2^m*u)) room
  rw [← explicit_ratio m big (rfl : v=8*(2^m*u))]
  exact to_growth big h r

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [DecidableEq (Rot F)] {G : Finset (Rot F)}
  {W : Finset (F →L[ℝ] F)}

/-- The previously proved bound for the row C3, instantiated at maximum dimension. -/
def Pilot (t₀ : ℕ) : Prop :=
  ∀ x ≥ t₀, ∀ z ≥ x, CoveredProducts (2^(x^988100)) (x^2999941) (2^(z^5063958)) (z^5064004)

theorem c3_bound {t₀ : ℕ} (pilot : Pilot t₀) (pos : 50000 ≤ u) (ratio : 8*u ≤ v) (big : 120000000 ≤ t)
    (floor : t₀ ≤ t) (base : t ≤ y)
    (dim₀ : finrank ℝ F ≤ t^nextDim u v) (high₀ : 2^(y^(nextDim u v+E v)) ≤ G.card)
    (num₀ : W.card ≤ 2^(y^(nextDim u v+E v+512))) (packed : Packed G)
    (cover : ∀ U ∈ (symmetric G)^(2^(t^(E v-1))), ∃ Z ∈ W,
        ‖op U-Z‖ ≤ (((2^(t^(E v-1)):ℕ):ℝ)^100)⁻¹) :
    y^(nextDim u v+E v+512) < t^(1120000*v) := by
  have tp : 0 < t := by omega
  have yp : 0 < y := by omega
  obtain ⟨d,l,c,b,_⟩ := coarse (by omega) ratio
  by_contra! high
  obtain ⟨x,xq,xf,xc⟩ := Fractional.round (D:=1000) (by decide)
    (le_trans (by decide : 2*1000+1 ≤ 120000000) big)
    (Nat.pow_le_pow_right tp (by omega : 1000 ≤ 221*v))
  have xs : x^1000 ≤ t^(221*v+1) := by
    rw [pow_succ' t (221*v)]
    exact xc.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ t))
  have dim : t^nextDim u v ≤ x^2999941 := grid_shift (by omega) (by omega) xf d
  have tr : x^988100 ≤ t^(E v-1) := grid_shift tp (by decide) xs l
  have cnt : x^5064004 ≤ t^(1120000*v) := grid_shift tp (by decide) xs c
  obtain ⟨z,zq,zf,zc⟩ := Fractional.round (D:=5064004) (by decide)
    (le_trans (by decide : 2*5064004+1 ≤ 120000000) (big.trans xq)) (cnt.trans high)
  have upper : z^5064004 ≤ y^(nextDim u v+E v+513) := by
    rw [show nextDim u v+E v+513=nextDim u v+E v+512+1 by omega,
      pow_succ' y (nextDim u v+E v+512)]
    exact zc.trans (Nat.mul_le_mul_right _ (by omega))
  have cheap : z^5063958 ≤ y^(nextDim u v+E v) :=
    grid_shift yp (by decide) upper (by rw [Nat.mul_comm 5064004];exact b)
  have pack : CoveredProducts (2^(x^988100)) (x^2999941) (2^(z^5063958)) (z^5064004) :=
    pilot x (floor.trans xq) z zq
  have len : 2^(x^988100) ≤ (2:ℕ)^(t^(E v-1)) := Nat.pow_le_pow_right (by decide) tr
  exact high₀.not_gt (cover_relax pack (by positivity) len le_rfl cheap zf
    G W (dim₀.trans dim) num₀ packed cover)


def Marked (u v t y : ℕ) (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F)) : Prop :=
  finrank ℝ F ≤ t^nextDim u v ∧ 2^(y^(nextDim u v+E v)) ≤ G.card ∧
  W.card ≤ 2^(y^(nextDim u v+E v+512)) ∧ Packed G ∧
  ∀ U ∈ (symmetric G)^(2^(t^(E v-1))), ∃ Z ∈ W,
        ‖op U-Z‖ ≤ (((2^(t^(E v-1)):ℕ):ℝ)^100)⁻¹

def Large (u v : ℕ) : Prop := 50000 ≤ u ∧ 8*u ≤ v ∧ v ≤ u*u

end Growth.Uniform
end
