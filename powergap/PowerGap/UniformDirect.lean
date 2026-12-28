/- Selection and simultaneous control of a direct sum at variable indices. Growth project.
   Apache-2.0. -/
module
public import PowerGap.UniformBasis
public import PowerGap.CapConclude
public import PowerGap.FrontCounting
public import PowerGap.FrontLayerSize
public import PowerGap.FrontPairEvade
public import PowerGap.FrontSixthHit

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Rows

section
open Sketch
set_option exponentiation.threshold 400000000
set_option maxHeartbeats 850000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

structure Width (t : ℕ) : Prop where
  big : 120000000 ≤ t

theorem Width.pos (b : Width t) : 0 < t := lt_of_lt_of_le (by decide) b.big

theorem Width.height (_ : Width t) (k : d ≤ t) : t^d ≤ 2^(t^2) := by
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self : t < 2^t).le d).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ k)

structure ShapeAt (t d r a : ℕ) : Prop where
  small : r ≤ d
  top : d+1 ≤ t
  speed : 3 ≤ a

theorem ShapeAt.equal (g : ShapeAt t d r a) :
    t^d = rounds_p t d r*t^r := by
  rw [rounds_p,← pow_add,Nat.sub_add_cancel g.small]

theorem ShapeAt.ready (g : ShapeAt t d r a) (b : Width t) : t^d ≤ slots_p t d r*t^r := by
  rw [g.equal]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ b.pos)

theorem ShapeAt.huge (g : ShapeAt t d r a) (b : Width t) :
    80000*((t^d:ℕ):ℝ) ≤ speed_p t a := by
  have h := b.big
  have max := g.top
  have le : 80000*t^d ≤ (2:ℕ)^(t^a) := by
    have fit : 80000*t^d ≤ t^(d+1) := by
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact fit.trans ((b.height (by omega : d+1 ≤ t)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right b.pos (le_trans (by decide : 2 ≤ (3:ℕ)) g.speed))))
  unfold speed_p tower
  exact_mod_cast le

def scheduleAt (b : Width t) (g : ShapeAt t d r a) : Schedule (t^d) 1 (t^r) 0 :=
  geometric (j:=slots_p t d r) (z:=speed_p t a) (D:=3)
    (by have := b.pos; positivity) (by decide) (by have := b.pos; positivity)
    (by simp) (g.ready b) (g.huge b) (by norm_num)

theorem ShapeAt.fast (g : ShapeAt t d r a) (b : Width t) : 80000 ≤ speed_p t a :=
  tower_big (by have := b.big; omega) _ (by have := g.speed; omega)

end

/-! The smallest initial tolerance and the largest tested tolerance. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem ShapeAt.start (g : ShapeAt t d r a) (b : Width t) (limit : a+(d-r)+2 ≤ h) :
    (tower t h)⁻¹ ≤ (scheduleAt b g).δ i := by
  have high := b.big
  have ht := b.pos
  have len : slots_p t d r+2 ≤ t^(d-r+2) := by
    unfold slots_p rounds_p
    rw [← pow_succ,show d-r+2=d-r+1+1 by omega,pow_succ t (d-r+1)]
    have u : 1 ≤ t^(d-r+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact (show t^(d-r+1)+2 ≤ t^(d-r+1)*3 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have cost : (speed_p t a)^(slots_p t d r+2) ≤ tower t h := by
    unfold speed_p tower
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    exact (Nat.mul_le_mul_left _ len).trans
      ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right ht (by omega)))
  have big := g.fast b
  have pos : 0 < speed_p t a := by linarith
  have one := one_le_pow₀ (show 1 ≤ speed_p t a by linarith) (n:=i)
  change _ ≤ gap (slots_p t d r) (speed_p t a) i
  refine ((inv_le_inv₀ (tower_pos _ _) (by positivity)).mpr cost).trans ?_
  rw [gap,← one_div]
  exact div_le_div_of_nonneg_right (by linarith only [one]) (by positivity)

theorem ShapeAt.end (g : ShapeAt t d r a) (b : Width t) (idx : i*t^r < t^d)
    (pos : 0 < α) (reach : α ≤ tower t (a+(d-r))) :
    (scheduleAt b g).τ i ≤ (α^24)⁻¹/4 := by
  have stage := index_bound (g.equal).le idx
  have high := b.big
  have fast := g.fast b
  have p : 0 < speed_p t a := by linarith
  have room := Nat.mul_le_mul_left (rounds_p t d r) (by omega : 25 ≤ t)
  change cut (slots_p t d r) (speed_p t a) i ≤ _
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (b:=cut (slots_p t d r) (speed_p t a) (i+1)) ?_ ?_
  · rw [cut,cut,div_mul_eq_mul_div,pow_succ _ (i+1)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
  rw [← speed_many] at reach
  exact cut_max (by linarith) pos reach (by unfold slots_p; omega)

end

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem ShapeAt.ratio (g : ShapeAt t d r a) (b : Width t) (i : ℕ) :
    2*(scheduleAt b g).δ i ≤ (scheduleAt b g).τ i ∧
    tower t (a-1)*(scheduleAt b g).δ i ≤ (scheduleAt b g).τ i := by
  have high := g.fast b
  have pos : 0 < speed_p t a := by linarith
  have u := b.big
  have s : 3 ≤ tower t (a-1) :=
    le_trans (by norm_num : (3:ℝ) ≤ 80000) (tower_big (by omega) _ (by have := g.speed; omega))
  have large : 3*tower t (a-1) ≤ speed_p t a :=
    (mul_le_mul_of_nonneg_right s (tower_pos _ _).le).trans ((sq _).symm.le.trans
      (tower_raise (by omega) (by have := g.speed; omega) (by omega)))
  suffices strong : tower t (a-1)*gap (slots_p t d r) (speed_p t a) i ≤
      cut (slots_p t d r) (speed_p t a) i by
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [s] : 2 ≤ tower t (a-1))
      (by unfold gap; positivity : 0 ≤ gap (slots_p t d r) (speed_p t a) i)).trans strong,strong⟩
  rw [gap,cut,← mul_div_assoc,← mul_assoc,mul_comm _ 3,pow_succ' (speed_p t a) i]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right large
    (by positivity)) (by positivity)

theorem ShapeAt.precise (g : ShapeAt t d r a) (b : Width t) (idx : i*t^r < t^d)
    (lim : (P:ℝ)^2 ≤ tower t (a+(d-r))) (big : 80000 ≤ (P:ℝ))
    (fit : ((P:ℝ)^24)⁻¹ / ((P:ℝ)^24) ≤ σ) :
    2*(scheduleAt b g).δ i ≤ (scheduleAt b g).τ i ∧
    (scheduleAt b g).τ i ≤ σ/4 := by
  have hp : 0 < (P:ℝ) := by linarith
  refine ⟨(g.ratio b i).1,(g.end b idx (by positivity) lim).trans ?_⟩
  rw [← pow_mul,mul_comm (2:ℕ) 24,pow_mul,sq, mul_inv,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right fit (by norm_num)

variable {a' r' d' e' : ℕ}

theorem ShapeAt.next_size (g : ShapeAt t d r a) (y : ShapeAt t d' r' a') (b : Width t)
    (big : 80000 ≤ (P:ℝ)) (lim : (P:ℝ)^2 ≤ tower t (a+(d-r)))
    (ratio : a'+(d'-r')+2 ≤ a+(d-r))
    (hi : z ≤ r) (lo : r ≤ d') (part : e'+1 ≤ z)
    (cap : σ ≤ ((P:ℝ)^24)⁻¹) (fit : ((P:ℝ)^24)⁻¹ / ((P:ℝ)^24) ≤ σ) :
    LayerSize (scheduleAt b g) (t^d') (t^z) (t^e') P ((scheduleAt b y).δ 0) σ := by
  have ht := b.big
  have tp := b.pos
  refine ⟨by exact_mod_cast big,cap,Nat.pow_le_pow_right tp hi,Nat.pow_le_pow_right tp lo,
    ?_,by positivity,?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp part))
  intro i idx
  obtain ⟨u,v⟩ := g.precise b idx lim big fit
  refine ⟨u,v,?_⟩
  let h := a+(d-r)
  have start := y.start (i:=0) (h:=h) b ratio
  have w := g.end b idx (tower_pos t h) le_rfl
  have pos := tower_pos t h
  have le : tower t h ≤ (tower t h)^24 := le_self_pow₀ (tower_one _ _) (by decide)
  have small := (inv_le_inv₀ (by positivity) pos).mpr le
  exact le_trans (by linarith only [w,small,inv_nonneg.mpr pos.le]) start

end
open Growth.Uniform Sketch
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600
variable {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {A : I → Rot F} {t u v i x j : ℕ}

def rowR (u v i : ℕ) := rowRank u (row u v i)
def floorR (u v i : ℕ) := free u v-360*u-i
def dur (u v t : ℕ) := 2^(t^Growth.Uniform.height u v)
def fee (u v t i : ℕ) : ℝ := ((dur u v t:ℝ)^24)⁻¹ / 4^(2260-i)

/-- All assumptions about the scales of the subdivision. -/
structure Setting (u v t : ℕ) extends Width t where
  init : 50000 ≤ u
  ratio : 8*u ≤ v
  index : nextDim u v+1 ≤ t

namespace Setting
variable (b : Setting u v t)

include b in
theorem profile (k : i ≤ 2260) :
    ShapeAt t (row u v i) (rowR u v i) (Growth.Uniform.splitAt u v i) := by
  have lo := b.init
  have a := b.ratio
  have endpt := b.index
  have inc := Nat.mul_le_mul_left (100*u) k
  have upper := (rows a).2
  unfold row at upper
  exact ⟨Nat.sub_le _ _,by unfold row;omega,
    by unfold Growth.Uniform.splitAt Growth.Uniform.exponent Growth.Uniform.E; omega⟩

def set (b : Setting u v t) {i : ℕ} (k : i ≤ 2260) :=
  scheduleAt b.toWidth (b.profile k)

include b in
theorem admissible (k : i ≤ 2260) :
    Growth.Uniform.height u v+1 ≤ Growth.Uniform.splitAt u v i + (row u v i - rowR u v i) ∧
    Growth.Uniform.splitAt u v i + (row u v i - rowR u v i) + 2 ≤ Growth.Uniform.E v - 2 ∧
    Growth.Uniform.splitAt u v i + (row u v i - rowR u v i) = Growth.Uniform.splitAt u v i + 360*u := by
  have p := b.init
  have h := b.ratio
  have w : 360*u ≤ row u v i := by
    unfold row free old
    omega
  unfold Growth.Uniform.splitAt Growth.Uniform.exponent Growth.Uniform.height Growth.Uniform.E rowR rowRank
  omega

include b in
theorem large : 80000 ≤ (dur u v t:ℝ) ∧ (4:ℝ)^2260 ≤ dur u v t := by
  have high := b.toWidth.big
  have p := b.init
  have h := b.ratio
  have hp : 0 < Growth.Uniform.height u v := by unfold Growth.Uniform.height Growth.Uniform.E;omega
  have bound : (4:ℕ)^2260 ≤ dur u v t := by
    unfold dur
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((by omega : 2*2260 ≤ t).trans (Nat.le_self_pow hp.ne' _))
  have small : 80000 ≤ dur u v t := (show (80000:ℕ) ≤ 4^9 by decide).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 4) (by decide : 9 ≤ 2260)).trans bound)
  exact ⟨by exact_mod_cast small,by exact_mod_cast bound⟩

include b in
theorem in_time (k : i ≤ 2260) :
    (dur u v t:ℝ)^2 ≤ tower t (Growth.Uniform.splitAt u v i+(row u v i-rowR u v i)) := by
  have high := b.toWidth.big
  unfold dur tower
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  refine pow_le_pow_right₀ (by norm_num) ?_
  exact (Nat.mul_le_mul_left _ (by omega : 2 ≤ t)).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right b.toWidth.pos (b.admissible k).1))

include b in
theorem bounds (i : ℕ) :
    fee u v t i ≤ ((dur u v t:ℝ)^24)⁻¹ ∧
    ((dur u v t:ℝ)^24)⁻¹/((dur u v t:ℝ)^24) ≤ fee u v t i := by
  have high := b.large
  have dp : 1 ≤ (dur u v t:ℝ) := le_trans (by norm_num) high.1
  unfold fee
  constructor
  · exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.sub_le 2260 i)).trans
      (high.2.trans (le_self_pow₀ dp (by decide)))

theorem half_fee (k : i < 2260) : fee u v t (i+1)/2=2*fee u v t i := by
  unfold fee
  rw [show 2260-i=2260-(i+1)+1 by omega,pow_succ]
  ring

include b in
theorem adjacent (k : i < 2260) :
    LayerSize (b.set (i:=i+1) k) (t^row u v i) (t^floorR u v i) (t^floorR u v (i+1))
      (dur u v t) ((b.set k.le).δ 0) (fee u v t (i+1)) := by
  have p := b.init
  have h := b.ratio
  obtain ⟨_,eq,_,_,_,inc,_⟩ := one_row p h i k
  have before := (b.admissible k.le).2.2
  have after := (b.admissible (i:=i+1) k).2.2
  refine (b.profile (i:=i+1) k).next_size (b.profile k.le) b.toWidth b.large.1
    (b.in_time (i:=i+1) k) (by omega) ?_ ?_ ?_ (b.bounds _).1 (b.bounds _).2
  · have w : free u v ≤ row u v (i+1) := Nat.le_add_right _ _
    unfold rowR floorR rowRank
    omega
  · unfold rowR rowRank
    omega
  · unfold floorR free old
    omega

variable [Finite I]

def Gets (b : Setting u v t) (s : Finset I) (A : I → Rot F) (h : ℕ) : Prop :=
  ∃ (i : ℕ) (k : i < 2260),
    PairHit (b.set (i:=i+1) k) (t^row u v i) h (dur u v t) s A

include b in
theorem layer {h : ℕ} (miss : ¬ b.Gets s A h) (i : ℕ) (k : i ≤ 2260) :
    LayerBound s A (t^row u v i) (t^free u v) (t^floorR u v i) h (dur u v t)
      i (3+3*i) ((b.set k).δ 0) (2*fee u v t i) := by
  induction i with
  | zero =>
    have m0 : ¬ Hit (b.set (i:=0) k) (t^free u v) h (dur u v t) s A := by
      rintro ⟨i,K,k₁,k₂,k₃,T,Z,L,R,_,_,lo,hi,_⟩
      rw [(rows b.ratio).1] at hi
      exact lo.not_ge ((Nat.le_add_right _ _).trans hi)
    have high : 80000 ≤ dur u v t := by exact_mod_cast b.large.1
    have equal : rowR u v 0=floorR u v 0 := by
      unfold rowR rowRank floorR
      rw [(rows b.ratio).1,Nat.sub_zero]
    rw [← equal]
    intro V _ _ _ w Z L R dim sub ne tr
    refine first_bound (σ:=fee u v t 0) m0 high ?_ ?_ dim sub ne tr
    · intro j idx
      obtain ⟨p,q⟩ := (b.profile k).precise b.toWidth idx (b.in_time k) b.large.1
        (b.bounds 0).2
      exact ⟨p,q.trans (div_le_self (by unfold fee; positivity) (by norm_num))⟩
    · exact Nat.pow_le_pow_right b.toWidth.pos (by unfold rowR rowRank;rw [(rows b.ratio).1];omega)
  | succ i ih =>
    have bad : ¬ PairHit (b.set (i:=i+1) k) (t^row u v i) h (dur u v t) s A :=
      fun w => miss ⟨i,k,w⟩
    rw [show 3+3*(i+1)=3+3*i+3 by omega]
    intro V _ _ _ w Z L R dim sub ne tr
    refine (b.adjacent (i:=i) k).grow (k:=i) (c:=3+3*i) (q:=t^free u v) ?_ bad dim sub ne tr
    rw [half_fee (i:=i) k]
    intro V₁ _ _ _ w₁ Z₁ L₁ R₁ dim₁ sub₁ ne₁ tr₁
    exact ih (by omega) dim₁ sub₁ ne₁ tr₁

include b in
theorem choose {h : ℕ} (obstruct : ∀ (δ : ℝ), 0 ≤ δ →
    ¬LayerBound s A (t^nextDim u v) (t^free u v) (t^floorR u v 2260) h (dur u v t)
        2260 6783 δ (2*((dur u v t:ℝ)^24)⁻¹)) :
    b.Gets s A h := by
  by_contra miss
  have e : fee u v t 2260 = ((dur u v t:ℝ)^24)⁻¹ := by simp [fee]
  apply obstruct _ (b.set (i:=2260) le_rfl).initial
  rw [← (rows b.ratio).2,← e]
  exact b.layer miss 2260 le_rfl


/-- Output in the selected row. The lower dimension bound, relative tolerances
and obstruction to splitting are all part of the conclusion. -/
def Block (u v t i h : ℕ) (s₀ : Finset I) (A : I → Rot F) : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
    (_ : FiniteDimensional ℝ W) (s : Finset I) (B : I → Rot W)
    (L R : W →ₗᵢ[ℝ] F) (δ ρ : ℝ), s ⊆ s₀ ∧ s.Nonempty ∧
    t^row u v i < finrank ℝ W ∧ finrank ℝ W ≤ t^row u v (i+1) ∧
    (tower t (Growth.Uniform.E v-2))⁻¹ ≤ δ ∧
    tower t (Growth.Uniform.splitAt u v (i+1)-1)*δ ≤ ρ ∧ ρ ≤ ((dur u v t:ℝ)^24)⁻¹ ∧
    BGT.Gap.Power.Rotations.Tracks s A B L R δ ∧
    PairForce s B (t^row u v i) (t^rowR u v (i+1)) h (dur u v t) ρ

include b in
theorem select {h : ℕ} (obstruct : ∀ (δ : ℝ), 0 ≤ δ →
    ¬LayerBound s A (t^nextDim u v) (t^free u v) (t^floorR u v 2260) h (dur u v t)
        2260 6783 δ (2*((dur u v t:ℝ)^24)⁻¹)) :
    ∃ i, i < 2260 ∧ Block u v t i h s A := by
  obtain ⟨i,k,j,W,g₁,g₂,g₃,S,B,L,R,sub,ne,lo,hi,tr,strong⟩ := b.choose obstruct
  have dim : j*t^rowR u v (i+1) < t^row u v (i+1) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
  have good := b.profile (i:=i+1) k
  have top := (good.precise b.toWidth dim (b.in_time (i:=i+1) k) b.large.1 (b.bounds 0).2).2
  exact ⟨i,k,W,g₁,g₂,g₃,S,B,L,R,_,_,sub,ne,lo,(Nat.le_add_right _ _).trans hi,
    good.start b.toWidth (b.admissible (i:=i+1) k).2.1,(good.ratio b.toWidth j).2,
    top.trans ((div_le_self (by unfold fee;positivity) (by norm_num)).trans (b.bounds 0).1),tr,strong⟩

end Setting

end Rows
end Front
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
open BGT.Gap.Power.Rotations.Front.Rows
/-- The direct-sum part of the matrix problem, at the original dimension.
The only packing assumption here concerns the free summands. -/
def Direct : Prop := ∀ u v, Large u v → ∃ L, ∀ t ≥ L, ∀ y ≥ t, y ≤ t^2 →
  FreeGrid u v t →
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [DecidableEq (Rot F)] (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F)),
    Marked u v t y G W → ∀ (δ : ℝ), 0 ≤ δ →
    ¬ LayerBound G.attach (fun i => (i:Rot F)) (t^nextDim u v)
      (t^free u v) (t^floorR u v 2260) (t^(E v-4*u)) (dur u v t)
      2260 6783 δ (2*((dur u v t:ℝ)^24)⁻¹)

/-- The single selected row remaining for the local matrix estimates. -/
def Single : Prop := ∀ u v, Large u v → ∃ L, ∀ t ≥ L, AllGrids u v t →
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [DecidableEq (Rot F)] (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F)),
    W.card ≤ 2^(t^(1120000*v)) →
    (∀ U ∈ (symmetric G)^(2^(t^(E v-1))), ∃ Z ∈ W,
        ‖op U-Z‖ ≤ (((2^(t^(E v-1)):ℕ):ℝ)^100)⁻¹) →
    ∀ i < 2260, ¬ Setting.Block u v t i (t^(E v-4*u)) G.attach (fun j => (j:Rot F))

theorem suffice {t₀ : ℕ} (pilot : Pilot t₀) (direct : Direct) (single : Single) : Step := by
  intro u v p ratio room
  obtain ⟨L,first⟩ := direct u v ⟨p,ratio,room⟩
  obtain ⟨M,last⟩ := single u v ⟨p,ratio,room⟩
  refine ⟨max L (max M (max (nextDim u v+1) (max 120000000 t₀))),?_⟩
  intro t top grids bottom y base F _ _ _ _ G W dim num sep cover
  obtain ⟨l,m,idx,big,start⟩ := (show L ≤ t ∧ M ≤ t ∧ nextDim u v+1 ≤ t ∧
      120000000 ≤ t ∧ t₀ ≤ t by simpa only [max_le_iff] using top)
  by_contra! high
  have b : Setting u v t := ⟨⟨big⟩,p,ratio,idx⟩
  have cap := c3_bound pilot p ratio big start base dim high num sep cover
  have low : y ≤ t^2 := by
    apply (Nat.pow_le_pow_iff_left (by omega : nextDim u v+E v+512 ≠ 0)).mp
    rw [← pow_mul]
    have h := (coarse (by omega) ratio).2.2.2.2.1
    exact cap.le.trans (Nat.pow_le_pow_right b.toWidth.pos (by omega))
  have marked : Marked u v t y G W := ⟨dim,high,num,sep,cover⟩
  obtain ⟨i,k,block⟩ := b.select (first t l y base low bottom G W marked)
  exact last t m grids G W (num.trans (Nat.pow_le_pow_right (by decide) cap.le)) cover i k block

universe w

theorem reduction {t₀ : ℕ} (pilot : Pilot t₀) (seed : Covers 27188000 74767000) (direct : Direct) (single : Single)
    (m : ℕ) : Both.{w} (4-1/(8*2^m:ℝ)) :=
  approach seed (suffice pilot direct single) m

end Growth.Uniform
end

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Front.Family
open Finset Module Real Sketch ShortProbes
open scoped Pointwise RealInnerProductSpace
set_option exponentiation.threshold 4000000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3400

/-- The parameters in the direct-sum test. D is the dimension index, E
the logarithmic length unit, H and G are the inner length indices. -/
class Rates where
  D : ℕ
  E : ℕ
  H : ℕ
  Y : ℕ
  f : ℕ
  G : ℕ
  J : ℕ
  floor : ℕ
  g : ℕ
  bounds :
    2000000 ≤ D ∧ 200000 ≤ G ∧ G+1 ≤ H ∧ H+80000 ≤ E ∧ E ≤ D ∧
    Y+10000 ≤ E ∧ E ≤ 2*Y ∧
    f ≤ D ∧ floor+J ≥ D ∧ J ≤ D ∧ f+(G+1)+J+2 ≤ D+Y ∧
    8002*g ≤ D*6 ∧ D+1+D*2 < 8000*g ∧ g ≤ D

open Growth.Uniform in
@[instance_reducible] def indices (u v : ℕ) (h : Large u v) : Rates where
  D := nextDim u v
  E := Growth.Uniform.E v
  H := Growth.Uniform.height u v
  Y := Growth.Uniform.E v-4*u
  f := free u v
  G := Growth.Uniform.toll u v
  J := nextDim u v-(free u v-400*u)
  floor := Rows.floorR u v 2260
  g := nextDim u v/2000
  bounds := by
    obtain ⟨p,r,_⟩ := h
    unfold Rows.floorR free old nextDim Growth.Uniform.height Growth.Uniform.toll Growth.Uniform.E
    omega

variable {u t x d a l k i m h w y b c g R : ℕ}

theorem log_bound (hi : 10 ≤ k) : (k+1)^2 < 2^k := by
  induction k, hi using Nat.le_induction with
  | base => decide
  | succ k hi ih =>
    rw [pow_succ 2 k]
    nlinarith only [hi,ih]

theorem small_power (p : 10 ≤ k) (size : 2^k ≤ x) : x^k ≤ 2^(x-1) := by
  let r := Nat.log 2 x
  have high : k ≤ r := Nat.le_log_of_pow_le (by decide) size
  have xp : 0 < x := lt_of_lt_of_le (Nat.pow_pos (by decide)) size
  have b : (r+1)^2 < x :=
    (log_bound (p.trans high)).trans_le (Nat.pow_log_le_self 2 xp.ne')
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le k).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have s : (r+1)*k ≤ (r+1)^2 := by
    rw [sq];exact Nat.mul_le_mul_left _ (by omega)
  change (r+1)*k ≤ x-1
  omega

theorem logarithm (tp : 0 < t) (low : 2^k ≤ t) (want : 2*d ≤ k)
    (r : 2^(2*h) ≤ k) (hp : 10 ≤ 2*h) (dp : 0 < d) :
    ∃ x : ℕ, k ≤ x ∧ (∃ j : ℕ, 2^j=x) ∧ t^d ≤ 2^x ∧ x^h ≤ t := by
  let a := Nat.log 2 t + 1
  have hi : k ≤ a := Nat.le_trans (Nat.le_log_of_pow_le (by decide : 1 < 2) low) (Nat.le_succ _)
  have small : a^(2*h) ≤ t := (small_power hp (r.trans hi)).trans
    (by unfold a;rw [Nat.add_sub_cancel];exact Nat.pow_log_le_self 2 tp.ne')
  have pos : 0 < a := by unfold a; omega
  let i := Nat.log 2 (a*d)
  let x := 2^(i+1)
  have upper : x ≤ a^2 := by
    unfold x
    rw [pow_succ,sq a]
    refine (Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (Nat.mul_pos pos dp).ne')).trans ?_
    rw [Nat.mul_assoc,Nat.mul_comm d]
    exact Nat.mul_le_mul_left _ (want.trans hi)
  have lower : a*d ≤ x := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a*d)).le
  have ax : a ≤ x := (Nat.le_mul_of_pos_right _ dp).trans lower
  refine ⟨x,hi.trans ax,⟨_,rfl⟩,?_,?_⟩
  · have w : t ≤ 2^a := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
    exact (Nat.pow_le_pow_left w _).trans
      ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by decide) lower))
  · exact (Nat.pow_le_pow_left upper _).trans ((pow_mul _ _ _).symm.le.trans small)

/- One family of rates is fixed throughout a proof, then instantiated locally. -/
set_option linter.concreteInstances false
variable [C : Rates]

structure Scale (t x : ℕ) : Prop where
  big : 2000000000 ≤ t
  large : 6000001 ≤ x
  dyadic : ∃ k : ℕ, 2^k=x
  high : t^C.D ≤ 2^x
  slow : x^(10*C.D) ≤ t
  steps : 2*(separationIndex C.g+1) ≤ x
  many : 1000*C.D+10 ≤ t

def limit : ℕ :=
  2^(2^(2*(10*C.D)) + 2*C.D + 6000001 + 2*(separationIndex C.g+1)) +
    2000000000 + (1000*C.D+10)

theorem make_scale (fine : limit ≤ t) : ∃ x, Scale t x := by
  have n := C.bounds
  let k := 2^(2*(10*C.D)) + 2*C.D + 6000001 + 2*(separationIndex C.g+1)
  have x₁ := Nat.zero_le (2^k)
  have x₂ := Nat.zero_le (2^(2*(10*C.D)))
  have h : 2^k + 2000000000 + (1000*C.D+10) ≤ t := fine
  obtain ⟨x,xk,dyad,hi,lo⟩ := logarithm (t:=t) (k:=k) (h:=10*C.D) (d:=C.D) (by omega) (by omega : 2^k ≤ t)
    (by unfold k;omega : 2*C.D ≤ k) (by unfold k;omega : 2^(2*(10*C.D)) ≤ k) (by omega) (by omega)
  unfold k at xk
  exact ⟨x,by omega,by omega,dyad,hi,lo,by omega,by omega⟩

theorem Scale.small (s : Scale t x) (le : i ≤ 1490000) : x^i ≤ t :=
  (Nat.pow_le_pow_right (by have := s.large;omega : 0 < x)
    (by have := C.bounds;omega : i ≤ 10*C.D)).trans s.slow

theorem Scale.xt (s : Scale t x) : x ≤ t :=
  (Nat.le_self_pow (by decide : (1:ℕ) ≠ 0) _).trans (s.small (by decide))


theorem Scale.pos (s : Scale t x) : 0 < t := by have := s.big; omega
theorem Scale.two (s : Scale t x) : 2 ≤ t := by have := s.big; omega
theorem Scale.up (s : Scale t x) (le : d ≤ h) : t^d ≤ t^h := Nat.pow_le_pow_right s.pos le
theorem Scale.lt (s : Scale t x) (le : d < h) : t^d < t^h := Nat.pow_lt_pow_right s.two le

theorem Scale.raise (s : Scale t x) {i j : ℕ} (v : y ≤ t^i) (le : i ≤ j) : y ≤ t^j :=
  v.trans (s.up le)
theorem Scale.absorb (s : Scale t x) {i j : ℕ} (v : y ≤ b*t^i) (le : i ≤ j) : y ≤ b*t^j :=
  v.trans (Nat.mul_le_mul_left _ (s.up le))

theorem Scale.add (s : Scale t x) (p : y ≤ t^i) (q : b ≤ t^i) : y+b ≤ t^(i+1) := by
  rw [pow_succ]
  exact (Nat.add_le_add p q).trans ((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ s.two))

theorem Scale.sum (s : Scale t x) (p : y ≤ b*t^i) (q : w ≤ b*t^i) : y+w ≤ b*t^(i+1) := by
  rw [pow_succ,← mul_assoc]
  exact (Nat.add_le_add p q).trans ((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ s.two))

omit [Rates] in
theorem power_mul {j : ℕ} (p : y ≤ t^i) (q : b ≤ t^j) : y*b ≤ t^(i+j) := by
  rw [pow_add]; exact Nat.mul_le_mul p q

omit [Rates] in
theorem fee_mul {j : ℕ} (p : y ≤ b*t^i) (q : w ≤ t^j) : y*w ≤ b*t^(i+j) := by
  rw [pow_add,← mul_assoc]
  exact Nat.mul_le_mul p q

theorem Scale.clock (s : Scale t x) : ∃ h₀ : ℕ, 2^h₀=x^10 ∧ h₀ ≤ t := by
  obtain ⟨j,p⟩ := s.dyadic
  have e : 2^(j*10) = x^10 := by rw [pow_mul,p]
  exact ⟨_, e, (Nat.lt_two_pow_self).le.trans (e.trans_le (s.small (by decide)))⟩

theorem Scale.round (s : Scale t x) {i : ℕ} :
    ∃ h : ℕ, t^i ≤ 2^h ∧ 2^h ≤ t^(i+1) := by
  have p := Nat.pow_log_le_self 2 (pow_pos s.pos i).ne'
  refine ⟨Nat.log 2 (t^i)+1,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le,?_⟩
  rw [pow_succ,pow_succ]
  exact Nat.mul_le_mul p s.two

theorem Scale.log_gain (s : Scale t x) :
    32*(t^C.D)^3 ≤ 2^(x^2) := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s.high 3)).trans ?_
  rw [← pow_mul,show (32:ℕ)=2^5 by decide,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have z : 5 ≤ x := by have := s.large; omega
  rw [sq]
  nlinarith only [z]

theorem Scale.branch (s : Scale t x) :
    1+t^8000*x^2 ≤ t^8002 := by
  have z : t^8000*x^2 ≤ t^8001 := by
    rw [show 8001=8000+(1:ℕ) by decide,pow_succ]
    exact Nat.mul_le_mul_left _ (s.small (by decide))
  exact s.add (Nat.one_le_pow _ _ s.pos) z

theorem Scale.capacity (s : Scale t x) :
    (t^8002)^C.g ≤ (t^C.D)^6 := by
  rw [← pow_mul,← pow_mul]
  exact s.up (by have := C.bounds; omega)

theorem Scale.reserve (s : Scale t x) (p : y ≤ t^C.D) :
    (y+3)*(t^C.D)^2 < (t^8000)^C.g := by
  have le : 3 ≤ t^C.D := (by have := s.big; omega : 3 ≤ t).trans
    (Nat.le_self_pow (by have := C.bounds; omega) _)
  rw [← pow_mul,← pow_mul]
  exact (power_mul (s.add p le) (le_refl _)).trans_lt (s.lt (by have := C.bounds; omega))

structure Allowance (t u l c : ℕ) : Prop where
  low : t^(C.D+C.E-40000) ≤ u
  count : c ≤ u*t^41030
  high : u*t^40000 ≤ l

theorem Scale.unit (s : Scale t x) (ty : t ≤ y) (yt : y ≤ t^2) :
    ∃ u, Allowance t u (y^(C.D+C.E)) (y^(C.D+C.E+512)) := by
  let u := y^(C.D+C.E) / t^40000
  have p : 0 < t^40000 := pow_pos s.pos _
  have b : t^(C.D+C.E-40000) ≤ u := by
    apply (Nat.le_div_iff_mul_le p).mpr
    rw [← pow_add,show (C.D+C.E-40000)+40000 = ((C.D+C.E):ℕ) by have := C.bounds; omega]
    exact Nat.pow_le_pow_left ty _
  have hu : 1 ≤ u := (Nat.one_le_pow _ _ s.pos).trans b
  refine ⟨u,b,?_,Nat.div_mul_le_self _ _⟩
  have w : y^(C.D+C.E) ≤ u*t^40001 := by
    have r : u+1 ≤ u*t := (by omega : u+1 ≤ u+u).trans
      ((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ s.two))
    have a : y^(C.D+C.E) < (u+1)*t^40000 := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
    rw [show (40001:ℕ)=40000+1 by decide,pow_succ' t 40000,← mul_assoc]
    exact a.le.trans (Nat.mul_le_mul_right _ r)
  rw [show ((C.D+C.E+512):ℕ)=(C.D+C.E)+512 by have := C.bounds; omega,pow_add y]
  have f : y^512 ≤ t^1024 := (Nat.pow_le_pow_left yt _).trans_eq (pow_mul t 2 512).symm
  exact s.absorb (fee_mul w f) (by decide)

theorem Allowance.pos (u₀ : Allowance t u l c) (s : Scale t x) : 0 < u :=
  (pow_pos s.pos _).trans_le u₀.low

theorem Allowance.dim (u₀ : Allowance t u l c) (s : Scale t x) : t^C.D ≤ u :=
  (s.up (by have := C.bounds; omega : C.D ≤ (C.D+C.E-40000))).trans u₀.low

theorem Allowance.split (u₀ : Allowance t u l c) (s : Scale t x)
    (hp : 2^h ≤ t^(C.H+1)) :
    ∃ y, y*2^h ≤ u ∧ c ≤ y*(2^h*t^60000) := by
  have p : 0 < (2:ℕ)^h := by positivity
  have hu : 2^h ≤ u := (s.raise hp (by have := C.bounds; omega : (C.H+1) ≤ (C.D+C.E-40000))).trans u₀.low
  let y := u / 2^h
  have e : 1 ≤ y := (Nat.le_div_iff_mul_le p).mpr (by rwa [one_mul])
  refine ⟨y,Nat.div_mul_le_self _ _,?_⟩
  have a : u < (y+1)*2^h := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have b : u ≤ y*2^h*t := by
    have e' := (by omega : y+1 ≤ y+y).trans
      ((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ s.two))
    rw [mul_right_comm]
    exact a.le.trans (Nat.mul_le_mul_right _ e')
  refine u₀.count.trans ((Nat.mul_le_mul_right _ b).trans ?_)
  rw [mul_assoc (y*2^h),← pow_succ',← mul_assoc]
  exact Nat.mul_le_mul_left _ (s.up (by decide))

theorem Scale.probes (s : Scale t x) : C.g*t^8002 ≤ t^8003 := by
  rw [show 8003 = (8002:ℕ)+1 by decide,pow_succ' t 8002]
  exact Nat.mul_le_mul_right _ (by have := s.many; have := C.bounds;omega)

theorem Allowance.cell (u₀ : Allowance t u l c) (s : Scale t x)
    (hp : 2^h ≤ t^(C.H+1)) (fit : y*2^h ≤ u) :
    cellCost (t^C.D) x y C.g (t^8002) h ≤ u*t^39980 := by
  have a := Nat.mul_le_mul fit s.probes
  have b : (x^3*2^h)*t^C.D ≤ u := by
    have p : x^3 ≤ t^1 := by rw [pow_one]; exact s.small (by decide)
    exact (s.raise (power_mul (power_mul p hp) (le_refl _)) (by have := C.bounds; omega : 1+(C.H+1)+C.D ≤ (C.D+C.E-40000))).trans u₀.low
  have g := s.sum a (b.trans (Nat.le_mul_of_pos_right _ (pow_pos s.pos _)))
  unfold cellCost
  have small : h ≤ t^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have l : t^(C.H+1) ≤ 2^(t^2) := by
      refine (s.up (by have := C.bounds; omega : (C.H+1) ≤ C.D)).trans (s.high.trans ?_)
      exact Nat.pow_le_pow_right (by decide) (s.xt.trans (Nat.le_self_pow (by decide) _))
    exact hp.trans l
  exact s.absorb (fee_mul g small) (by decide)

theorem Allowance.move (u₀ : Allowance t u l c) (s : Scale t x) (ht : h ≤ t) :
    moveCost (t^C.D) x u C.g (t^8002) h ≤ u*t^32000 := by
  have a : C.g*t^8002*u ≤ u*t^8003 := by rw [mul_comm]; exact Nat.mul_le_mul_left _ s.probes
  have b : x^12*t^C.D ≤ u*t^8003 := by
    rw [mul_comm]
    exact Nat.mul_le_mul (u₀.dim s) ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _))
  have first := fee_mul (s.sum a b) (show h ≤ t^1 by rwa [pow_one])
  have c₁ : C.g*t^8002*x^2 ≤ t^(8003+1) := power_mul s.probes (by rw [pow_one];exact s.small (by decide))
  have c₂ := s.sum (fee_mul first (s.add
    ((s.small (by decide : 4 ≤ 1490000)).trans (Nat.le_self_pow (by decide) _)) c₁))
    (show x^15*t^C.D ≤ u*t^(8004+1+(8004+1)) from by
      rw [mul_comm]
      exact Nat.mul_le_mul (u₀.dim s) ((s.small (by decide)).trans (Nat.le_self_pow (by decide) _)))
  exact s.absorb c₂ (by decide)

def period (t : ℕ) := 2^(t^C.H)
def long (t : ℕ) := 2^(t^(C.E-1))

theorem Scale.p2 (s : Scale t x) : 2 ≤ period t :=
  Nat.le_self_pow (pow_pos s.pos _).ne' _

theorem Scale.p4 (s : Scale t x) : 4 ≤ period t :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ t^C.H from
    s.two.trans (Nat.le_self_pow (by have := C.bounds; omega) _))

theorem Scale.p_big (s : Scale t x) : (t^C.D)^300 ≤ period t := by
  refine (Nat.pow_le_pow_left s.high 300).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have rt : 300 ≤ t := by have := s.big; omega
  have p := Nat.mul_le_mul s.xt rt
  rw [← sq] at p
  exact s.raise p (by have := C.bounds; omega)

theorem Scale.p₀ (s : Scale t x) : 2^(x^16*t^60000) ≤ period t := by
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_right _ (s.small (by decide : 16 ≤ 1490000))).trans ?_
  rw [← pow_succ']
  exact s.up (by have := C.bounds; omega)

theorem Scale.p_long (s : Scale t x) : (period t)^8 ≤ long t := by
  unfold long period
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (by have := s.big; omega : 8 ≤ t)).trans ?_
  rw [← pow_succ]
  exact s.up (by have := C.bounds; omega)

theorem Scale.net (s : Scale t x) (hp : 2^h ≤ t^(C.H+1)) :
    2^(x^16*(2^h*t^60000)) ≤ long t := by
  apply Nat.pow_le_pow_right (by decide)
  have w := power_mul hp (le_refl (t^60000))
  exact s.raise (power_mul (show x^16 ≤ t^1 by rw [pow_one];exact s.small (by decide)) w) (by have := C.bounds; omega)

theorem Scale.len (s : Scale t x) (hp : 2^h ≤ t^(C.H+1)) :
    ((period t)^4*2+(period t)^4*2)*2^(x^16*(2^h*t^60000)) ≤ long t := by
  have e : (period t)^4*2+(period t)^4*2 ≤ (period t)^5 := by
    rw [← mul_two, mul_assoc,pow_succ (period t) 4]
    exact Nat.mul_le_mul_left _ s.p4
  refine (Nat.mul_le_mul_right _ e).trans ?_
  unfold period long
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a := power_mul hp (le_refl (t^60000))
  have z := power_mul (show x^16 ≤ t^1 by rw [pow_one];exact s.small (by decide)) a
  have y : t^C.H*5 ≤ t^(1+((C.H+1)+60000)) := by
    have w := Nat.mul_le_mul_left (t^C.H) (by have := s.big; omega : 5 ≤ t)
    rw [← pow_succ] at w
    exact s.raise w (by have := C.bounds; omega)
  exact s.raise (s.add y z) (by have := C.bounds; omega)

theorem Scale.env (s : Scale t x) :
    envelope (period t) x (t^60000) ≤ (period t)^6 := by
  have a : (period t)^4+(period t)^4 ≤ (period t)^5 := by
    rw [← mul_two,pow_succ (period t) 4]
    exact Nat.mul_le_mul_left _ s.p2
  exact (Nat.mul_le_mul a s.p₀).trans_eq (pow_succ _ _).symm

theorem Scale.len₀ (s : Scale t x) :
    envelope (period t) x (t^60000)*2 ≤ long t := by
  have h := Nat.mul_le_mul s.env s.p2
  rw [← pow_succ] at h
  exact h.trans ((Nat.pow_le_pow_right (by have := s.p2;omega : 0 < period t)
    (by decide : 6+1 ≤ 8)).trans s.p_long)

theorem Scale.cap (s : Scale t x) (hp : 2^h ≤ t^(C.H+1)) :
    2^h*t^60000 ≤ t^C.D ∧ (x^3*2^h+3)*(t^C.D)^2 < (t^8000)^C.g := by
  have p := power_mul hp (le_refl (t^60000))
  have w := power_mul (show x^3 ≤ t^1 by rw [pow_one];exact s.small (by decide)) hp
  exact ⟨s.raise p (by have := C.bounds; omega),s.reserve (s.raise w (by have := C.bounds; omega))⟩

variable {p e z f : ℝ}

omit [Rates] in
theorem track_margin (big : 4 ≤ p) (lim : z ≤ p^6) :
    z*(2*(2*(p^24)⁻¹)) ≤ (p^8)⁻¹ := by
  have pos : 0 < p := by linarith
  have v : 4 ≤ p^10 := big.trans (le_self_pow₀ (by linarith) (by decide))
  calc
    _ ≤ p^6*(2*(2*(p^24)⁻¹)) := mul_le_mul_of_nonneg_right lim (by positivity)
    _ = p^6*(4*(p^24)⁻¹) := by ring
    _ ≤ p^6*(p^10*(p^24)⁻¹) := by gcongr
    _ = (p^8)⁻¹ := by field_simp

omit [Rates] in
theorem slack_margin (big : 4 ≤ p) : 4*(p^8)⁻¹ ≤ (p^4)⁻¹ := by
  have pos : 0 < p := by linarith
  have v : 4 ≤ p^4 := big.trans (le_self_pow₀ (by linarith) (by decide))
  exact (mul_le_mul_of_nonneg_right v (show 0 ≤ (p^8)⁻¹ by positivity)).trans_eq
    (show p^4*(p^8)⁻¹=(p^4)⁻¹ by field_simp)

omit [Rates] in
theorem model_margin (big : 4 ≤ p) (lim : z ≤ p^6) (wide : p^8 ≤ e)
    (pos : 0 < f) (short : f ≤ p) :
    z*(2*(2*(p^24)⁻¹))+(e^100)⁻¹ ≤ f⁻¹ := by
  have pp : 1 ≤ p := by linarith
  have h := track_margin big lim
  have w : 1 ≤ e := (one_le_pow₀ pp).trans wide
  have a : (e^100)⁻¹ ≤ (p^8)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (wide.trans (le_self_pow₀ w (by decide)))
  have c := slack_margin big
  have d : (p^4)⁻¹ ≤ f⁻¹ :=
    (inv_le_inv₀ (by positivity) pos).mpr (short.trans (le_self_pow₀ pp (by decide)))
  have v : 0 ≤ (p^8)⁻¹ := by positivity
  linarith only [h,a,c,d,v]

omit [Rates] in
theorem cells_margin (big : 4 ≤ p) (lim : z ≤ p^6)
    (pos : 0 < f) (cost : p^8 ≤ f) :
    2*f⁻¹+2*(z*(2*(2*(p^24)⁻¹))) ≤ (p^4)⁻¹ := by
  have h := track_margin big lim
  have a := (inv_le_inv₀ pos (by positivity)).mpr cost
  linarith only [h,a,slack_margin big]

theorem Scale.real_p (s : Scale t x) : (4:ℝ) ≤ period t := by exact_mod_cast s.p4

theorem Scale.short (s : Scale t x) :
    (((period t)^4:ℕ):ℝ)*(2*(2*((period t:ℝ)^24)⁻¹)) ≤ invPower (t^C.D) 300 := by
  have b := s.real_p
  have w : (1:ℝ) ≤ period t := by linarith
  have d : (((period t)^4:ℕ):ℝ) ≤ (period t:ℝ)^6 := by
    rw [Nat.cast_pow]; exact pow_le_pow_right₀ w (by decide)
  refine (track_margin b d).trans ?_
  have g := s.p_big.trans (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _)
  have tp := s.pos
  unfold invPower power
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast g

theorem Scale.radius (s : Scale t x) (hp : t^C.H ≤ 2^h) :
    2*invPower (t^C.D) (100*2^h)+2*((((period t)^4:ℕ):ℝ)*
      (2*(2*((period t:ℝ)^24)⁻¹))) ≤ ((period t:ℝ)^4)⁻¹ := by
  have b := s.real_p
  have w : (1:ℝ) ≤ period t := by linarith
  have d : (((period t)^4:ℕ):ℝ) ≤ (period t:ℝ)^6 := by
    rw [Nat.cast_pow]; exact pow_le_pow_right₀ w (by decide)
  have g : (period t)^8 ≤ (t^C.D)^(100*2^h) := by
    unfold period
    rw [← pow_mul,mul_comm 100]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul hp (by decide : 8 ≤ 100))).trans
      (Nat.pow_le_pow_left (s.two.trans (Nat.le_self_pow (by have := C.bounds; omega) _)) _)
  have tp := s.pos
  unfold invPower power
  exact cells_margin b d (by positivity) (by exact_mod_cast g)

theorem Scale.fit₀ (s : Scale t x) :
    (envelope (period t) x (t^60000):ℝ)*(2*(2*((period t:ℝ)^24)⁻¹))+
    ((long t:ℝ)^100)⁻¹ ≤ ((2:ℝ)^(x^16*t^60000))⁻¹ := by
  exact model_margin s.real_p (by exact_mod_cast s.env) (by exact_mod_cast s.p_long)
    (by positivity) (by exact_mod_cast s.p₀)

theorem Scale.fit (s : Scale t x) (hp : 2^h ≤ t^(C.H+1)) :
    ((long t:ℝ)^100)⁻¹ ≤ ((2:ℝ)^(x^16*(2^h*t^60000)))⁻¹ := by
  have p : 0 < long t := by unfold long; positivity
  have z := (s.net hp).trans (Nat.le_self_pow (by decide : (100:ℕ) ≠ 0) _)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast z

theorem Scale.loglen (s : Scale t x) : 8*t^C.H+x^7 ≤ 2^(x^2) := by
  have u := s.raise (power_mul
    (show 8 ≤ t^1 by rw [pow_one];have := s.big;omega) (le_refl (t^C.H)))
      (by have := C.bounds; omega : 1+C.H ≤ (C.H+1))
  have v : x^7 ≤ t^(C.H+1) := (s.small (by decide)).trans (Nat.le_self_pow (by have := C.bounds; omega) _)
  exact (s.raise (s.add u v) (by have := C.bounds; omega : (C.H+1)+1 ≤ C.D)).trans
    (s.high.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)))

set_option maxHeartbeats 900000 in
theorem Allowance.fees (u₀ : Allowance t u l c) (s : Scale t x) :
    Nonempty (Fees (t^C.D) x (period t) (8*t^C.H) (long t) c
      (u*t^39980) (u*t^32000) (((period t:ℝ)^4)⁻¹) (2*((period t:ℝ)^24)⁻¹)) := by
  obtain ⟨h₀,clock,h₀t⟩ := s.clock
  obtain ⟨h,lower,hp⟩ := s.round (i:=C.H)
  obtain ⟨y,b,charge⟩ := u₀.split s hp
  have tn : t ≤ t^C.D := Nat.le_self_pow (by have := C.bounds; omega) _
  have xh := s.large
  have tp := s.pos
  exact ⟨⟨x^2,t^8002,C.g,t^8000,h,h₀,t^60000,t^60000,y,u,
    s.large,(s.small (by decide)).trans tn,s.high,s.loglen,
    Nat.one_le_pow _ _ (by omega),s.branch,s.up (by have := C.bounds; omega),s.log_gain,
    (s.small (by decide)).trans tn,s.capacity,s.reserve
      ((s.small (by decide)).trans (Nat.le_self_pow (by have := C.bounds; omega) _)),
    (s.cap hp).2,s.steps,clock,Nat.one_le_pow _ _ tp,s.up (by have := C.bounds; omega),
    Nat.one_le_pow _ _ tp,(s.cap hp).1,by positivity,s.len₀,s.fit₀,s.len hp,s.fit hp,
    s.short,s.radius lower,s.absorb u₀.count (by decide),charge,u₀.move s h₀t,u₀.cell s hp b⟩⟩

theorem Scale.last (s : Scale t x) :
    ((period t:ℝ)^8)⁻¹+((period t:ℝ)^8)⁻¹ ≤ invPower (t^C.D) 300 := by
  have z := s.real_p
  have r : 0 < (period t:ℝ) := by linarith
  have p := s.pos
  have le : (period t:ℝ)⁻¹ ≤ invPower (t^C.D) 300 := by
    unfold invPower power
    apply (inv_le_inv₀ r (by positivity)).mpr
    exact_mod_cast s.p_big
  have a : ((period t:ℝ)^4)⁻¹ ≤ (period t:ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) r).mpr (le_self_pow₀ (by linarith) (by decide))
  have h : 0 < ((period t:ℝ)^8)⁻¹ := by positivity
  linarith only [h,slack_margin z,a,le]

theorem Scale.rescale (s : Scale t x) :
    invPower (t^C.D) 300 ≤ invPower (t^C.D) 5 :=
  invPower_mono ((by have := s.big; omega : 6000001 ≤ t).trans
    (Nat.le_self_pow (by have := C.bounds; omega) _)) (by decide)



theorem Scale.quota (s : Scale t x) :
    cardRate x^C.f ≤ t^1 ∧ 4*cardRate x^C.f ≤ t := by
  have p : 0 < x := lt_of_lt_of_le (by decide) s.large
  have b := C.bounds
  have a : x^(5*C.f+1) ≤ t :=
    (Nat.pow_le_pow_right p (by omega : 5*C.f+1 ≤ 10*C.D)).trans s.slow
  have low : 4*cardRate x^C.f ≤ t := by
    unfold cardRate
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ (by have := s.large;omega : 4 ≤ x)).trans
      ((pow_succ' _ _).symm.le.trans a)
  exact ⟨by rw [pow_one];exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans low,low⟩

theorem Scale.overhead (s : Scale t x) :
    wordRate x^C.f ≤ (2:ℕ)^(t^3) := by
  have head := s.many
  have b := C.bounds
  have e := s.small (by decide : 8 ≤ 1490000)
  unfold wordRate
  rw [← pow_succ',← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (t*2)*C.f := Nat.mul_le_mul_right _ (by omega)
    _ ≤ t*t := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := (sq t).symm.le.trans (s.up (by decide))

theorem Scale.span (s : Scale t x) :
    Span x (t^C.D) (t^C.H) (2^(t^C.G)) (period t) := by
  have b := C.bounds
  have p := s.pos
  have a := s.big
  have high := s.many
  have w : t ≤ t^C.D := Nat.le_self_pow (by omega) _
  have q : 2^(x^8) ≤ (2:ℕ)^(t^C.G) :=
    Nat.pow_le_pow_right (by decide) ((s.small (by decide)).trans (Nat.le_self_pow (by omega) _))
  have f : t^C.D ≤ 2^(t^C.G) :=
    s.high.trans (Nat.pow_le_pow_right (by decide) (s.xt.trans (Nat.le_self_pow (by omega) _)))
  have c : (2^(t^C.G))^100 ≤ period t := by
    unfold period
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_left _ (by omega : 100 ≤ t)).trans
      ((pow_succ _ _).symm.le.trans (s.up (by omega)))
  refine ⟨(s.small (by decide)).trans w,s.high.trans (Nat.le_self_pow (by decide) _),
    s.large,(by omega),q,f,?_,c,rfl,s.loglen⟩
  have lo := (by omega : 2 ≤ t).trans (w.trans f)
  exact (Nat.mul_le_mul_right _ lo).trans
    ((sq _).symm.le.trans ((Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 100)).trans c))

theorem Scale.products (s : Scale t x) :
    wordRate x^C.f*2^(t^C.G)*t^C.J ≤ ((2:ℕ)^(t^C.G))^2 ∧
    2*wordRate x^C.f ≤ ((2:ℕ)^(t^C.G))^2 := by
  have b := C.bounds
  have small : wordRate x^C.f*t^C.J ≤ (2:ℕ)^(t^C.G) := by
    refine le_trans (Nat.mul_le_mul s.overhead ((s.up (by omega : C.J ≤ C.D)).trans s.high)) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (s.raise (s.add (le_refl _) (s.xt.trans (Nat.le_self_pow (by decide) _))) (by omega))
  constructor
  · rw [mul_right_comm,sq]
    exact Nat.mul_le_mul_right _ small
  · have a : wordRate x^C.f ≤ (2:ℕ)^(t^C.G) := s.overhead.trans
      (Nat.pow_le_pow_right (by decide) (s.up (by omega)))
    rw [sq]
    exact Nat.mul_le_mul (Nat.le_self_pow (pow_pos s.pos _).ne' _) a

theorem Scale.length (s : Scale t x) :
    ((2^(t^C.G))^2)^(400*C.D) ≤ period t := by
  have a := s.many
  have b := C.bounds
  unfold period
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ (by omega : 2*(400*C.D) ≤ t)).trans
    ((pow_succ _ _).symm.le.trans (s.up (by omega)))

theorem Scale.range (s : Scale t x) :
    (t^C.D)^180 < (t/2)^(400*C.D) := by
  have lo := s.big
  have b := C.bounds
  have a : t ≤ (t/2)^2 := by
    rw [sq]
    exact (by omega : t ≤ 3*(t/2)).trans (Nat.mul_le_mul_right _ (by omega))
  have w := Nat.pow_le_pow_left a (200*C.D)
  rw [←pow_mul,show 2*(200*C.D)=400*C.D by omega] at w
  rw [←pow_mul]
  exact (s.lt (by omega)).trans_le w

theorem Scale.duration (s : Scale t x) :
    firstLength x ≤ period t ∧ firstLength x*period t^3*(2*2^(x^8))^2260 ≤ period t^4 := by
  have x8 := s.small (by decide : 8 ≤ 1490000)
  have bound := C.bounds
  have e : (firstLength x)^2261 ≤ period t := by
    unfold firstLength period
    rw [show 1+1=(2:ℕ)^1 by decide,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have z : 1+x^8 ≤ t^2 := s.add (i:=1) (by rw [pow_one];exact s.pos) (by rwa [pow_one])
    exact s.raise (power_mul z (by rw [pow_one];have := s.big;omega : 2261 ≤ t^1)) (by omega)
  refine ⟨(Nat.le_self_pow (by decide : (2261:ℕ) ≠ 0) _).trans e,?_⟩
  change firstLength x * period t ^ 3 * (firstLength x)^2260 ≤ period t ^ 4
  rw [mul_right_comm,← pow_succ' (firstLength x) 2260,pow_succ' (period t) 3]
  exact Nat.mul_le_mul_right _ e

theorem Allowance.rank (u₀ : Allowance t u l c) (s : Scale t x) :
    t^C.D*t^C.Y ≤ u*t^30000 := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ u₀.low)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right s.pos (by have := C.bounds; omega)

theorem Allowance.chain (u₀ : Allowance t u l c) (s : Scale t x) (j : ℕ) :
    linkBits x (t^C.D*t^C.Y) (u*t^32000) j ≤ u*t^(32010+j*3) := by
  have pre := (u₀.rank s)
  have v := le_refl (u*t^32000)
  induction j with
  | zero =>
    rw [linkBits]
    exact s.sum (s.absorb pre (by decide : 30000 ≤ 32009)) (s.absorb v (by decide))
  | succ j ih =>
    rw [linkBits]
    have a := fee_mul ih (show x^4 ≤ t^1 by rw [pow_one]; exact s.small (by decide))
    have b := s.sum a (s.absorb v (by omega))
    exact s.absorb (s.sum (s.absorb pre (by omega)) b) (by omega)

theorem Allowance.high_cost (u₀ : Allowance t u l c) (s : Scale t x) :
    u*t^39980*x^4+u*t^32000+6783*t^C.D*t^C.Y ≤ l := by
  have a := fee_mul (le_refl (u*t^39980)) (show x^4 ≤ t^1 by rw [pow_one]; exact s.small (by decide))
  have b := s.sum a (Nat.mul_le_mul_left _ (s.up (d:=32000) (by decide)))
  have e : 6783*t^C.D*t^C.Y ≤ u*t^(30000+1) := by
    rw [mul_assoc,mul_comm]
    exact fee_mul (u₀.rank s) (by rw [pow_one];have := s.big;omega)
  exact (s.absorb (s.sum b (s.absorb e (by decide))) (by decide)).trans u₀.high

theorem Scale.rich (s : Scale t x) (u : ℕ) :
    4*cardRate x^C.f*(u*t^32000) ≤ u*t^39980 := by
  rw [mul_comm]
  exact s.absorb (fee_mul (le_refl _) (show 4*cardRate x^C.f ≤ t^1 by rw [pow_one];exact s.quota.2)) (by decide)

theorem Scale.group_price (s : Scale t x) :
    t^C.f * (2*t^(C.G+1)) * t^C.J ≤ t^C.D*t^C.Y := by
  have b := power_mul (show 2 ≤ t^1 by rw [pow_one];exact s.two)
    (le_refl (t^(C.G+1)))
  rw [← pow_add t C.D]
  exact s.raise (power_mul (power_mul (le_refl _) b) (le_refl _)) (by have := C.bounds; omega)

theorem Allowance.sum_cost (u₀ : Allowance t u l c) (s : Scale t x) :
    (t^C.f*(2*t^(C.G+1))*t^C.J+
     (linkBits x (t^C.D*t^C.Y) (u*t^32000) 2260*x^4+u*t^32000))*
     cardRate x^C.f < u*t^39980 := by
  have a := fee_mul (u₀.chain s 2260) (show x^4 ≤ t^1 by rw [pow_one];exact s.small (by decide))
  have b := s.sum a (Nat.mul_le_mul_left _ (s.up (d:=32000) (by decide)))
  have d := s.sum (s.absorb (s.group_price.trans (u₀.rank s)) (by decide : 30000 ≤ 32010+2260*3+1+1)) b
  exact (fee_mul d s.quota.1).trans_lt
    (Nat.mul_lt_mul_of_pos_left (s.lt (by decide)) (u₀.pos s))

theorem Scale.total (s : Scale t x) :
    (t^C.f*(2*t^(C.G+1))*t^C.J+x^16*t^C.D)*
      cardRate x^C.f < t^(C.D+C.E-20) := by
  have a := s.group_price
  rw [← pow_add t C.D] at a
  have b : x^16*t^C.D ≤ t^(C.D+C.Y) := by
    rw [mul_comm,pow_add]
    exact Nat.mul_le_mul_left _ ((s.small (by decide)).trans (Nat.le_self_pow (by have := C.bounds; omega) _))
  exact (power_mul (s.add a b) s.quota.1).trans_lt (s.lt (by have := C.bounds; omega))

theorem Scale.rich_grid (s : Scale t x) :
    4*cardRate x^C.f*(x^16*t^C.D) ≤ t^(C.D+C.E-20) := by
  have h : x^16 ≤ t^1 := by rw [pow_one]; exact s.small (by decide)
  exact s.raise (power_mul (show 4*cardRate x^C.f ≤ t^1 by rw [pow_one];exact s.quota.2) (power_mul h (le_refl _))) (by have := C.bounds; omega)



def Free (t : ℕ) := ∀ z ≥ t,
  CoveredProducts (2^(t^C.G)) (t^C.f) (2^(t^C.f*z^(C.G+1))) (2*t^C.f*z^(C.G+1)*t^3)

theorem Scale.table (s : Scale t x) (free : Free t) :
    Grid x (t^C.D) (8*t^C.H) (t^(C.D+C.E-20)) (period t)
      (t^C.J) (t^C.f) (2^(t^C.G)) t C.f
      (C.G+1) C.f ((2^(t^C.G))^2) (400*C.D)
      (((period t:ℝ)^12)⁻¹) (((period t:ℝ)^4)⁻¹) := by
  have b := C.bounds
  have h := s.many
  have tp := s.pos
  have a := s.span
  obtain ⟨_,pwr,time⟩ := a.time_fit
  obtain ⟨fine_p,short,eps,room,slack,small⟩ := a.precise (s.up (by omega : C.J ≤ C.D))
  have endpt : (t^C.D)^3 < (t/2)^(400*C.D)*t^(C.D+C.E-20) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by positivity) (by decide : 3 ≤ 180))
      (s.range.trans_le (Nat.le_mul_of_pos_right _ (by positivity)))
  obtain ⟨prod,reach⟩ := s.products
  refine ⟨a.params,pwr,fine_p,time,short,eps,room,by positivity,s.length,
    endpt,prod,reach,slack,small,le_rfl,?_,by omega,by omega,by omega,by omega,
    s.quota.2,s.rich_grid,s.total⟩
  intro z hz V _ _ _ _ W B
  simpa only [fineBits, mul_assoc, mul_left_comm, mul_comm] using free z hz W B

theorem Scale.window (s : Scale t x) (u₀ : Allowance t u l c) :
    ∃ r' : ℕ, ((2^(t^C.G))^2)^r' ≤ period t ∧
      ((t^C.D)^60)^3 < (t/2)^r'*(u*t^39980) := by
  have p := u₀.pos s
  have tp := s.pos
  refine ⟨_,s.length,?_⟩
  rw [←pow_mul]
  exact s.range.trans_le (Nat.le_mul_of_pos_right _ (by positivity))

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [DecidableEq (Rot F)] {G : Finset (Rot F)}
    {W : Finset (F →L[ℝ] F)}

theorem exclude (s : Scale t x) (ty : t ≤ y) (yt : y ≤ t^2)
    (free : Free t) (dim : finrank ℝ F ≤ t^C.D)
    (high : 2^(y^(C.D+C.E)) ≤ G.card) (nu : W.card ≤ 2^(y^(C.D+C.E+512))) (packed : Packed G)
    (cover : ∀ U ∈ (symmetric G)^(long t), ∃ Z ∈ W, ‖op U - Z‖ ≤ ((long t:ℝ)^100)⁻¹)
    (δ : ℝ) (start : 0 ≤ δ) :
    ¬ LayerBound G.attach (fun i => (i:Rot F)) (t^C.D) (t^C.f)
      (t^C.floor) (t^C.Y) (period t) 2260 6783 δ (2*((period t:ℝ)^24)⁻¹) := by
  obtain ⟨u,u₀⟩ := s.unit ty yt
  have sc := s.span
  have tp := s.pos
  have b := C.bounds
  have exp := (Nat.mul_pos (u₀.pos s) (pow_pos tp _)).trans_le u₀.high
  have nt : Nontrivial F := nontrivial_of_letters high exp
  obtain ⟨fees⟩ := u₀.fees s
  have ap := (add_le_add s.rescale (le_refl (2*(2*((period t:ℝ)^24)⁻¹)))).trans sc.other.1
  have last : ((2:ℝ)^(8*t^C.H))⁻¹+((2:ℝ)^(8*t^C.H))⁻¹ ≤
      invPower (t^C.D) 300 := by
    rw [sc.casts.2.2.2.2]
    exact s.last
  exact (s.table free).no_cheap_chain s.high (s.window u₀)
    (s.rich u) (u₀.sum_cost s) dim s.duration.1 (fees.carries dim nu cover)
    ap sc.casts.2.2.2.2 last s.duration.2 high exp packed
    (show t^C.D ≤ t^C.J*t^C.floor by rw [← pow_add];exact s.up (by omega))
    (by positivity) start (u₀.high_cost s)

end BGT.Gap.Power.Rotations.Front.Family
end

@[expose] public noncomputable section
namespace Growth.Uniform
open BGT.Gap.Power.Rotations.Front.Family
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

/-- The direct-sum part of the induction. -/
theorem direct : Direct := by
  intro u v h
  let _ : Rates := indices u v h
  refine ⟨limit,?_⟩
  intro t big y ty yt fg F _ _ _ _ G W marked δ start
  obtain ⟨x,s⟩ := make_scale big
  exact exclude s ty yt fg marked.1 marked.2.1 marked.2.2.1 marked.2.2.2.1 marked.2.2.2.2 δ start

universe w
theorem core {t₀ : ℕ} (pilot : Pilot t₀) (seed : Covers 27188000 74767000)
    (single : Single) (m : ℕ) : Both.{w} (4-1/(8*2^m:ℝ)) :=
  reduction pilot seed direct single m

end Growth.Uniform
end
