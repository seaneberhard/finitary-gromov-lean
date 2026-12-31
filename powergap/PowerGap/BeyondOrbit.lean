/- Growth project. A new short radius in a detected action with a small relative cost.
   Apache-2.0. -/
module
public import PowerGap.BeyondDetection
public import PowerGap.UniformBasis
public import PowerGap.RatioNets
public import PowerGap.Reentry
public import PowerGap.BeyondNormalTests

@[expose] public noncomputable section
namespace Growth.DetectedSize
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 780000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove
variable {G : Type} [Group G] {S : Finset G} {D m k e L j a b n d T J : ℕ} {H N α ε : ℝ}
variable (p : Ratio.ExtendedParameters D m k e L j H)
def dim (j : ℕ) := 4*(2*j+4)
def short (e : ℕ) := 2^(e/4)

include p

theorem dimension : (dim j:ℝ)*log D ≤ 9*H := by
  have a := mul_le_mul_of_nonneg_left p.high (Nat.cast_nonneg (α := ℝ) (2*j+4))
  rw [dim,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [a,p.dimension,p.hp]

theorem large : 1000 ≤ e := by have := p.init;have := p.far;omega

theorem time : 64 ≤ short e := Nat.pow_le_pow_right (n := 2) (by decide)
  (by have := large p;omega : 6 ≤ e/4)

theorem horizon : short e*short e+short e*short e ≤ L := by
  rw [← two_mul,short,← pow_add,← pow_succ',p.radix]
  exact Nat.pow_le_pow_right (by decide) (by have := large p;omega)

theorem inside : short e ≤ L := by
  rw [short,p.radix]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)

theorem radius : log (short e) ≤ log D ∧ log D ≤ 10^11*log (short e) := by
  have ep := large p
  have z := (inside p).trans ((ChangeRadius.reach L).trans (ChangeRadius.enough p))
  have u := time p
  refine ⟨log_le_log (by positivity) (Nat.cast_le.mpr z),?_⟩
  have a : (e:ℝ) ≤ 5*↑(e/4:ℕ) := by exact_mod_cast (show e ≤ 5*(e/4) by omega)
  have b : 0 < log 2 := log_pos (by norm_num)
  have q := p.high
  rw [p.logeq] at q
  rw [short,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  linarith only [q,mul_le_mul_of_nonneg_right a b.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (e/4)) b.le]
end Growth.DetectedSize
end
@[expose] public noncomputable section
namespace Growth.DetectedSize
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 780000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove
variable {G : Type} [Group G] {S : Finset G} {D m k e L j a b n d T J : ℕ} {H N α ε : ℝ}
variable (p : Ratio.ExtendedParameters D m k e L j H)
include p

theorem realize (h : Model S L j) (jp : 64 ≤ J) (lim : J ≤ short e)
    (bound : dim j ≤ d) :
    Ratio.Realized (S^(short e)).card J d := by
  obtain ⟨r,pl,rp,P,o,W,V,z⟩ := h
  have a := Nat.mul_le_mul_left (short e) lim
  have l := horizon p
  have b : short e*J ≤ L := by omega
  exact V.realize z o.sub jp (lim.trans ((inside p).trans p.scale))
    (b.trans p.scale) (by omega) bound

theorem cap (h : Model S L j) : (S^(short e)).card ≤ 2^((dim j)^2) := by
  obtain ⟨_,_,_,_,_,_,_,a⟩ := realize p h (time p) le_rfl le_rfl
  exact a.amount.trans ((card_le_card a.sub).trans a.centers)

theorem grows (h : Model S L j) (s : Alphabet S) (genS : gen S = ⊤)
    (miss : ∃ x, x ∉ S^(short e)) : log D ≤ 10^11*(dim j:ℝ)^2 := by
  obtain ⟨x,out⟩ := miss
  have v (n : ℕ) (q : n ≤ short e) : n ≤ (S^n).card := by
    induction n with
    | zero => omega
    | succ n ih =>
      have m : ¬∀ y ∈ gen S, y ∈ S^n := by
        intro z
        exact out (pow_subset_pow_right s.unit (by omega : n ≤ short e)
          (z x (by rw [genS];exact Subgroup.mem_top _)))
      exact lt_of_le_of_lt (ih (by omega)) (strict_card s (by omega : n < n+1) m)
  have z := (v _ le_rfl).trans (cap p h)
  have a := time p
  have b := log_le_log (show 0 < (short e:ℝ) by positivity) (Nat.cast_le.mpr z)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow] at b
  have c := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [(radius p).2,b,mul_le_of_le_one_right (sq_nonneg (dim j:ℝ))
    (by linarith only [c] : log 2 ≤ 1)]
end Growth.DetectedSize
end
@[expose] public noncomputable section
namespace Growth.PackingIndex
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 780000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove
variable {G : Type} [Group G] {S : Finset G} {D m k e L j a b n d T J : ℕ} {H N α ε : ℝ}
variable (p : Ratio.ExtendedParameters D m k e L j H)
open DetectedSize
def factor (b : ℕ) := (10^(100:ℕ)*(2:ℝ)^b)⁻¹
def power (a b : ℕ) := 1+(b:ℝ)/a
def epsilon (a b : ℕ) := (factor b)^((b:ℝ)/a)/(9*(2:ℝ)^b)

theorem factor_pos (b : ℕ) : 0 < factor b := by unfold factor;positivity
theorem small (b : ℕ) : factor b ≤ 1/10^90 := by
  unfold factor
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have v := one_le_pow₀ (n := b) (by norm_num : (1:ℝ) ≤ 2)
  linarith only [v]
theorem epsilon_pos (a b : ℕ) : 0 < epsilon a b := by
  unfold epsilon
  have := factor_pos b
  positivity

theorem choose (bp : 0 < b) (tp : 1 ≤ T) (big : T^b ≤ d) :
    ∃ n : ℕ, T ≤ n ∧ d ≤ n^b ∧ n^b ≤ 2^b*d := by
  have dp := lt_of_lt_of_le (pow_pos tp b) big
  have ex : ∃ n : ℕ, d ≤ n^b := ⟨d,Nat.le_self_pow bp.ne' _⟩
  let n := Nat.find ex
  have h : d ≤ n^b := Nat.find_spec ex
  have lo : T ≤ n := by
    by_contra! e
    have lt := Nat.pow_lt_pow_left e bp.ne'
    omega
  refine ⟨n,lo,h,?_⟩
  by_cases q : n = 1
  · rw [q,one_pow]
    exact Nat.mul_pos (by positivity) dp
  have l : (n-1)^b < d := lt_of_not_ge (Nat.find_min ex (show n-1 < n by omega))
  refine (Nat.pow_le_pow_left (show n ≤ 2*(n-1) by omega) b).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ l.le
end Growth.PackingIndex
end
@[expose] public noncomputable section
namespace Growth.PackingIndex
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 780000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove
variable {G : Type} [Group G] {S : Finset G} {D m k e L j a b n d T J : ℕ} {H N α ε : ℝ}
variable (p : Ratio.ExtendedParameters D m k e L j H)
open DetectedSize
theorem size (ap : 0 < a) (bp : 0 < b) (np : 0 < N) (dim : (d:ℝ)*N ≤ 9*H)
    (short : (n:ℝ)^b ≤ 2^b*d) (budget : H ≤ epsilon a b*N^(power a b)) :
    (n:ℝ)^a ≤ factor b*N := by
  have fp := factor_pos b
  have l : (n:ℝ)^b ≤ (factor b*N)^((b:ℝ)/a) := by
    apply le_of_mul_le_mul_right _ np
    calc
      _ ≤ (2:ℝ)^b*((d:ℝ)*N) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right short np.le
      _ ≤ (2:ℝ)^b*(9*H) := mul_le_mul_of_nonneg_left dim (by positivity)
      _ ≤ (2:ℝ)^b*(9*(epsilon a b*N^(power a b))) := by gcongr
      _ = _ := by
        rw [power,Real.rpow_add np,rpow_one,Real.mul_rpow fp.le np.le,epsilon]
        field_simp
  apply le_of_pow_le_pow_left₀ bp.ne' (mul_nonneg fp.le np.le)
  have l' := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (n:ℝ)^b) l a
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ factor b*N),
    div_mul_cancel₀ _ (by positivity),rpow_natCast,← pow_mul,mul_comm b, pow_mul] at l'
  exact l'
end Growth.PackingIndex
end
@[expose] public noncomputable section
namespace Growth.PackingIndex
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 780000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove
variable {G : Type} [Group G] {S : Finset G} {D m k e L j a b n d T J : ℕ} {H N α ε : ℝ}
variable (p : Ratio.ExtendedParameters D m k e L j H)
open DetectedSize
theorem cost (np : 0 < N) (dim : (d:ℝ)*N ≤ 9*H)
    (short : (n:ℝ)^b ≤ 2^b*d) (lim : (n:ℝ)^a ≤ factor b*N) :
    10^95*(n:ℝ)^(b+a) ≤ H := by
  have fp := factor_pos b
  have p := mul_le_mul short lim (by positivity) (by positivity)
  have z := mul_le_mul_of_nonneg_left dim
    (by positivity : (0:ℝ) ≤ 2^b*factor b)
  have same : (2:ℝ)^b*factor b = 1/10^100 := by unfold factor;field_simp
  rw [same] at z
  rw [pow_add]
  have eq : (2:ℝ)^b*d*(factor b*N) = (1/10^100)*((d:ℝ)*N) := by rw [← same];ring
  rw [eq] at p
  linarith only [p,z,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) np.le]
end Growth.PackingIndex
end
@[expose] public noncomputable section
namespace Growth.PackingDecrease
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 780000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove
variable {G : Type} [Group G] {S : Finset G} {D m k e L j a b n d T J : ℕ} {H N α ε : ℝ}
variable (p : Ratio.ExtendedParameters D m k e L j H)
open DetectedSize PackingIndex
def Pack (a b T : ℕ) := ∀ n : ℕ, T ≤ n →
    RotationPacking (2^(n^a)) (n^b) (2^(n^(b+a)))

def more (b T : ℕ) := 10^11*(((T^b:ℕ):ℝ)+10^112)^2

theorem big (h : N ≤ 10^11*(d:ℝ)^2) (l : more b T ≤ N) :
    T^b ≤ d ∧ 10^112 ≤ (d:ℝ) := by
  have z := l.trans h
  unfold more at z
  have m : ((T^b:ℕ):ℝ)+10^112 ≤ d := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.cast_nonneg _)
    linarith only [z]
  exact ⟨Nat.cast_le.mp (by linarith only [m] : ((T^b:ℕ):ℝ) ≤ d),
    by linarith only [m,Nat.cast_nonneg (α := ℝ) (T^b)]⟩

include p

theorem index (sz : ((n:ℝ)^a) ≤ factor b*log D) : n^a ≤ e/4 := by
  have z := sz.trans ((mul_le_mul_of_nonneg_right (small b) (ChangeRadius.pos p).le).trans
    (mul_le_mul_of_nonneg_left p.high (by positivity)))
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have u : (n:ℝ)^a*4 ≤ e := by
    linarith only [z,p.logle,Nat.cast_nonneg (α := ℝ) e]
  exact_mod_cast u
end Growth.PackingDecrease
end
@[expose] public noncomputable section
namespace Growth.PackingDecrease
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 780000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove
variable {G : Type} [Group G] {S : Finset G} {D m k e L j a b n d T J : ℕ} {H N α ε : ℝ}
variable (p : Ratio.ExtendedParameters D m k e L j H)
open DetectedSize PackingIndex
include p

theorem contraction (ap : 0 < a) (bp : 0 < b) (tp : 100 ≤ T) (pk : Pack a b T)
    (budget : H ≤ epsilon a b*(log D)^(power a b)) (high : more b T ≤ log D)
    (h : Model S L j) (s : Alphabet S) (top : gen S = ⊤)
    (miss : ∃ x, x ∉ S^(short e)) :
    Step (log D) H (log (short e)) (max (10^7*log (short e)) (mass S (short e))) := by
  have g := grows p h s top miss
  obtain ⟨l,z⟩ := big g high
  obtain ⟨n,np,d,r⟩ := PackingIndex.choose bp (by omega : 1 ≤ T) l
  have nd : (n:ℝ)^b ≤ 2^b*dim j := by exact_mod_cast r
  have u := ChangeRadius.pos p
  have m := PackingIndex.size ap bp u (dimension p) nd budget
  have sz := PackingIndex.cost u (dimension p) nd m
  have l₁ := Nat.le_self_pow ap.ne' n
  have hi : 64 ≤ 2^(n^a) := Nat.pow_le_pow_right (n := 2) (by decide)
    (by omega : 6 ≤ n^a)
  have len : 2^(n^a) ≤ short e := Nat.pow_le_pow_right (by decide) (index p m)
  have low := (realize p h hi len d).short (pk n np)
  have e₁ := log_le_log (pos_ball s (short e)) (Nat.cast_le.mpr low.le)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow] at e₁
  have r₂ := radius p
  have base : 10^100*log D ≤ H := by
    linarith only [dimension p,mul_le_mul_of_nonneg_right z u.le,u]
  refine BudgetRate.tiny (ChangeRadius.before p) r₂.2 r₂.1 base ?_
  have big₁ : (100:ℝ) ≤ (n:ℝ)^(b+a) := by
    exact_mod_cast (le_trans (tp.trans np) (Nat.le_self_pow (by omega : b+a ≠ 0) n))
  have nonneg := log_nonneg (show 1 ≤ (S.card:ℝ) by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,s.unit⟩))
  unfold mass volume
  have y := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith only [sz,nonneg,big₁,e₁,mul_le_of_le_one_right
    (show (0:ℝ) ≤ (n:ℝ)^(b+a) by positivity) (show log 2 ≤ 1 by linarith only [y])]
end Growth.PackingDecrease
end


/- Growth project. A lower bound in conjugation actions.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SmallRate
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
theorem truncate (s : Alphabet S)
    (f : Frame l X (S^D) τ (length A t i) A t w (left A t w i)) (d : n ≤ D) :
    Frame l X (S^n) τ (length A t i) A t w (left A t w i) := by
  have inc := pow_subset_pow_right s.unit d
  exact ⟨f.room,f.base,f.ob,f.cap,(card_le_card inc).trans_lt f.size,
    fun g hg => f.move g (inc hg),fun g hg => f.see g (inc hg)⟩

structure Estimate (a b T : ℕ) : Prop where
  fst : 0 < a
  snd : 0 < b
  start : 100 ≤ T
  pack : Pack a b T
  lo : 3 ≤ power a b
  hi : power a b ≤ 4

theorem both (est : Estimate a b T)
    (p : Ratio.ExtendedParameters D m k e L j H)
    (fit : Fits A t w) (dep : i+1 ≤ depth t)
    (budget : H ≤ epsilon a b*(log D)^(power a b)) (high : more b T ≤ log D)
    (v : Valid A t w i D H) : Move A t w i D H := by
  obtain ⟨J,g,G,b₁,l,X,τ,S,x,s,top,f,z⟩ := v
  let := x
  rcases DoubleMove.choose p s top f fit dep z with h|out
  · have r := (DetectedSize.inside p).trans ((ChangeRadius.reach L).trans (ChangeRadius.enough p))
    have y := truncate s f r
    have miss := y.open_ball (inner fit (by omega))
    have a := contraction p est.fst est.snd est.start est.pack budget high h s top miss
    refine ⟨i,DetectedSize.short e,_,le_rfl,by omega,?_,a,J,g,G,b₁,l,X,τ,S,x,s,top,y,le_max_right _ _⟩
    have := DetectedSize.time p
    omega
  exact out
end Growth.SmallRate
end
@[expose] public noncomputable section
namespace Growth.SmallRate
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
def floorCost (b T : ℕ) :=
  max (max 1 (Ratio.startAt 100 (10^10))) (max (more b T) (1/Ratio.price 100 5 (10^10)))

theorem pos (b T : ℕ) : 1 ≤ floorCost b T :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem parameters (p : Stage (log D) H)
    (l : floorCost b T ≤ log D) (hp : H ≤ (log D)^(4:ℕ)) :
    ∃ m k e L j, Ratio.ExtendedParameters D m k e L j H := by
  have dp : 0 < D := by
    by_contra! e
    have z := p.pos
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,log_zero] at z
    exact lt_irrefl _ z
  have fact := Ratio.price_pos (α := 5) (M := 100) le_rfl (by norm_num : (1:ℝ) ≤ 10^10)
  have lp := (pos b T).trans l
  have n := p.pos
  have g := (le_max_right _ _).trans l
  have y := (div_le_iff₀ fact).mp ((le_max_right _ _).trans g)
  refine Ratio.choose_scale dp ((le_max_right _ _).trans ((le_max_left _ _).trans l)) p.base ?_
  rw [show (5:ℝ) = ↑(5:ℕ) by norm_num,rpow_natCast,pow_succ' (log D) 4,← mul_assoc]
  rw [mul_comm] at y
  exact hp.trans (le_mul_of_one_le_left (by positivity) y)

theorem eps_le (a b : ℕ) : epsilon a b ≤ 1 := by
  have f := factor_pos b
  have l : factor b ≤ 1 := (small b).trans (by norm_num)
  have z := rpow_le_one f.le l (show (0:ℝ) ≤ (b:ℝ)/a by positivity)
  unfold epsilon
  rw [div_le_one (by positivity)]
  linarith only [z,one_le_pow₀ (n := b) (by norm_num : (1:ℝ) ≤ 2)]
end Growth.SmallRate
end
@[expose] public noncomputable section
namespace Growth.SmallRate
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
theorem excludes (est : Estimate a b T) (fit : Fits A t w)
    (dep : i+2*limit t ≤ depth t) (start : Stage (log D) H)
    (large : floorCost b T ≤ log D)
    (space : (floorCost b T)^7*H ≤ (log D)^8)
    (dp : 0 < D) (v : Valid A t w i D H)
    (budget : H ≤ epsilon a b*(log D)^(power a b)) : False := by
  have le : 1 ≤ log D := (pos b T).trans large
  have z : H ≤ (log D)^5 := by
    refine budget.trans ?_
    rw [← rpow_natCast]
    exact (mul_le_of_le_one_left (by have := start.pos;positivity) (eps_le a b)).trans
      (rpow_le_rpow_of_exponent_le le (by push_cast;linarith only [est.hi]))
  let F : ℕ → ℝ → ℝ → Prop := fun j u h =>
    ∃ r n : ℕ, r ≤ i+2*j ∧ 0 < n ∧ u = log n ∧ Valid A t w r n h
  have startF : F 0 (log D) H := ⟨i,D,by omega,dp,rfl,v⟩
  refine finish (F := F) start (RestrictionBudget.bounded fit (by omega) v dp) z startF ?_
  intro j u h k f
  obtain ⟨r,n,ri,np,rfl,w₀⟩ := f
  have dep₁ := k.finite
  have room : r+2 ≤ depth t := by omega
  have h₀ := k.floor start (by linarith only [pos b T]) space
  have price := k.applies start est.lo (by linarith only [est.hi]) budget
  have big := (pos b T).trans h₀
  have mass : h ≤ (log n)^4 := by
    refine price.trans ?_
    rw [← rpow_natCast]
    exact (mul_le_of_le_one_left (by have := k.stage.pos;positivity) (eps_le a b)).trans
      (rpow_le_rpow_of_exponent_le big (by push_cast;exact est.hi))
  obtain ⟨m,k₀,e,L,l,p⟩ := parameters k.stage h₀ mass
  have move := both est p fit (by omega) price
    ((le_max_left _ _).trans ((le_max_right _ _).trans h₀)) w₀
  obtain ⟨r',n',h',_,l',d',step,upper,v'⟩ := DoubleMove.bounded fit room move
  exact Or.inr ⟨_,_,step,upper,r',n',by omega,d',rfl,v'⟩
end Growth.SmallRate
end
@[expose] public noncomputable section
namespace Growth.ActionGrowth
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate
def threshold (a b T : ℕ) : ℝ :=
  max ((floorCost b T)^7) (max (10^7/epsilon a b) (1/epsilon a b))

theorem begin_at (a b T : ℕ) : floorCost b T ≤ threshold a b T :=
  (le_self_pow₀ (SmallRate.pos b T) (by decide : 7 ≠ 0)).trans (le_max_left _ _)

theorem safe (est : Estimate a b T) (big : threshold a b T ≤ N) :
    10^7*N ≤ epsilon a b*N^(power a b) ∧
    N^2 ≤ epsilon a b*N^(power a b) ∧
    epsilon a b*N^(power a b) ≤ N^4 := by
  have ep := epsilon_pos a b
  have lo := (SmallRate.pos b T).trans ((begin_at a b T).trans big)
  have np : 0 < N := by linarith
  have bound := (le_max_right _ _).trans big
  have l : 10^7 ≤ N*epsilon a b := (div_le_iff₀ ep).mp ((le_max_left _ _).trans bound)
  have r : 1 ≤ N*epsilon a b := (div_le_iff₀ ep).mp ((le_max_right _ _).trans bound)
  have p : epsilon a b*N^3 ≤ epsilon a b*N^(power a b) := by
    rw [← rpow_natCast]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le lo
      (by push_cast;exact est.lo)) ep.le
  refine ⟨?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right l np.le).trans ?_
    rw [show N*epsilon a b*N = epsilon a b*N^2 by ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ lo (by decide : 2 ≤ 3)) ep.le).trans p
  · have s := mul_le_mul_of_nonneg_right r (sq_nonneg N)
    linarith only [p,s]
  rw [← rpow_natCast]
  exact (mul_le_of_le_one_left (by positivity) (eps_le a b)).trans
    (rpow_le_rpow_of_exponent_le lo (by push_cast;exact est.hi))
end Growth.ActionGrowth
end
@[expose] public noncomputable section
namespace Growth.ActionGrowth
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate
theorem growth (est : Estimate a b T) (fit : Fits A t w)
    (dep : i+2*limit t ≤ depth t) (big : threshold a b T ≤ log D)
    (v : Valid A t w i D H) : epsilon a b*(log D)^(power a b) < H := by
  by_contra! h
  have lo := (begin_at a b T).trans big
  have l := (SmallRate.pos b T).trans lo
  have dp : 0 < D := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero,log_zero] at l
    linarith only [l]
  let u := max (10^7*log D) H
  have q := safe est big
  have k : u ≤ epsilon a b*(log D)^(power a b) := max_le q.1 h
  have p : Stage (log D) u := ⟨by linarith only [l],le_max_left _ _⟩
  have r : (floorCost b T)^7 ≤ (log D)^4 :=
    ((le_max_left _ _).trans big).trans (le_self_pow₀ l (by decide))
  have room := mul_le_mul r (k.trans q.2.2) p.hp.le (by positivity)
  rw [← pow_add] at room
  exact excludes est fit dep p lo room dp (adjusted v (le_max_right _ _)) k

theorem square (est : Estimate a b T) (fit : Fits A t w)
    (dep : i+2*limit t ≤ depth t) (big : threshold a b T ≤ log D)
    (v : Valid A t w i D H) : (log D)^2 ≤ H :=
  (safe est big).2.1.trans (growth est fit dep big v).le
end Growth.ActionGrowth
end
@[expose] public noncomputable section
namespace Growth.ShortProjections
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate ActionGrowth
variable {Y : Finset G}
def price (a b : ℕ) := epsilon a b/32
def enough (a b T : ℕ) := max (2*threshold a b T) (max 5 (3200/epsilon a b))

theorem price_pos (a b : ℕ) : 0 < price a b := div_pos (epsilon_pos _ _) (by norm_num)

theorem logs (p : enough a b T ≤ log n) :
    0 < n ∧ log n ≤ 2*log (↑(n-1:ℕ):ℝ) ∧ threshold a b T ≤ log (↑(n-1:ℕ):ℝ) := by
  have lo := (le_max_left _ _).trans ((le_max_right _ _).trans p)
  have g : (5:ℝ) ≤ n := by linarith only [lo,log_le_self (Nat.cast_nonneg n)]
  have k : 5 ≤ n := by exact_mod_cast g
  have z : n ≤ (n-1)^2 := by nlinarith [show 4 ≤ n-1 by omega,show n-1+1 = n by omega]
  have q := log_le_log (show (0:ℝ) < n by positivity) (Nat.cast_le.mpr z)
  rw [Nat.cast_pow,log_pow] at q
  push_cast at q
  exact ⟨by omega,q,by linarith only [q,(le_max_left _ _).trans p]⟩
end Growth.ShortProjections
end
@[expose] public noncomputable section
namespace Growth.ShortProjections
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate ActionGrowth
variable {Y : Finset G}
theorem cost (est : Estimate a b T) (fit : Fits A t w)
    (dep : i+2*limit t ≤ depth t) (p : enough a b T ≤ log n)
    (v : Valid A t w i (n-1) (mass Y n)) (y : Alphabet Y) :
    price a b*(log n)^(power a b) < log (((Y^n).card:ℝ)/Y.card) := by
  obtain ⟨np,q,k⟩ := logs p
  have h := growth est fit dep k v
  have lo := (le_max_left _ _).trans ((le_max_right _ _).trans p)
  have l : 1 ≤ log n := by linarith only [lo]
  have r := (SmallRate.pos b T).trans ((begin_at a b T).trans k)
  have pos := epsilon_pos a b
  have base : 3200 ≤ epsilon a b*log n := by
    rw [mul_comm]
    exact (div_le_iff₀ pos).mp ((le_max_right _ _).trans ((le_max_right _ _).trans p))
  have pay : 3200 ≤ epsilon a b*(log n)^(power a b) := by
    refine base.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    exact (Real.rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le l (by linarith only [est.lo]))
  have w₁ := Real.rpow_le_rpow (show 0 ≤ log n by linarith) q
    (by linarith only [est.lo] : 0 ≤ power a b)
  rw [Real.mul_rpow (by norm_num) (by linarith only [r])] at w₁
  have b₂ : (2:ℝ)^(power a b) ≤ 16 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) est.hi).trans ?_
    norm_num
  have z := w₁.trans (mul_le_mul_of_nonneg_right b₂
    (rpow_nonneg (by linarith only [r]) _))
  rw [mass_eq y] at h
  unfold price
  linarith only [h,pay,mul_le_mul_of_nonneg_left z pos.le]
end Growth.ShortProjections
end

/- Growth project. A single terminal group by simultaneous descent.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TerminalModel
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
def Projects (S : Finset G) (L a b T : ℕ) : Prop :=
  ∀ Y : Finset G, Alphabet Y → gen Y ≠ ⊥ → (gen Y).Normal → Y ⊆ S^L →
    ∀ n : ℕ, ShortProjections.enough a b T ≤ log n → n ≤ L^940000000 →
      ShortProjections.price a b*(log n)^(power a b) < log (((Y^n).card:ℝ)/Y.card)

structure Terminal (S : Finset G) (D m k e L j a b T : ℕ) (H α : ℝ) : Prop where
  mark : Alphabet S
  full : gen S = ⊤
  miss : ∃ x, x ∉ S^(D/2)
  params : Ratio.ExtendedParameters D m k e L j H
  mass_le : mass S D ≤ H
  upper : H ≤ (log D)^α
  model : Model S L j
  rigid : ¬Split S L
  projects : Projects S L a b T

def Reached (a b T : ℕ) (α K : ℝ) : Prop :=
  ∃ (G : Type) (_inst : Group G) (S : Finset G) (D m k e L j : ℕ) (H : ℝ),
    K ≤ log D ∧ Terminal S D m k e L j a b T H α

theorem subset (p : Ratio.ExtendedParameters D m k e L j H)
    (s : Alphabet S) (sub : Y ⊆ S^L) (b : n ≤ L^940000000) :
    Y^n ⊆ S^(L^945000000) := by
  have u : L*n ≤ L^945000000 := by
    have y := Nat.mul_le_mul_left L b
    have z := ChangeRadius.time p
    rw [mul_assoc] at z
    omega
  exact (Finset.pow_subset_pow_left (n:=n) sub).trans (by rw [← pow_mul];exact pow_subset_pow_right s.unit u)
end Growth.TerminalModel
end
@[expose] public noncomputable section
namespace Growth.TerminalModel
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
theorem outer (p : Ratio.ExtendedParameters D m k e L j (u^α))
    (first : Initial S D u v α (L^945000000) t w) (est : Estimate a b T) :
    Projects S L a b T := by
  intro Y y ny norm sub n lo up
  obtain ⟨np,_⟩ := ShortProjections.logs lo
  have z := OuterMove.initial first y ny norm (subset p first.original.mark sub up) np
  exact ShortProjections.cost est first.fit (by unfold depth;omega) lo z y

theorem inner_cost (p : Ratio.ExtendedParameters D m k e L j H)
    (s : Alphabet S) (top : gen S = ⊤)
    (f : Frame l X (S^D) τ (length A t i) A t w (left A t w i))
    (fit : Fits A t w) (dep : i+1+2*limit t ≤ depth t) (est : Estimate a b T) :
    Projects S L a b T := by
  intro Y y ny norm sub n lo up
  obtain ⟨np,_⟩ := ShortProjections.logs lo
  have v := (subset p s sub up).trans (pow_subset_pow_right s.unit (ChangeRadius.enough p))
  have z := OuterMove.reduce s top f
    (fun _ hx => BGT.Walks.in_power s.unit hx p.rad) fit (by omega) y ny norm v np
  exact ShortProjections.cost est fit dep lo z y
end Growth.TerminalModel
end
@[expose] public noncomputable section
namespace Growth.TerminalModel
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
structure High (a b T : ℕ) (α K : ℝ) : Prop where
  large : 10^9 ≤ K
  lower : ActionGrowth.threshold a b T ≤ K
  charge : ∀ N : ℝ, K ≤ N → N^α ≤ Ratio.price 100 5 (10^10)*N^(5:ℝ)

theorem eventually_high (a b T : ℕ) (short : α < 5) :
    ∀ᶠ K : ℝ in atTop, High a b T α K := by
  have fact := Ratio.price_pos (α := 5) (M := 100) le_rfl (by norm_num : (1:ℝ) ≤ 10^10)
  have rule : ∀ᶠ N : ℝ in atTop, N^α ≤ Ratio.price 100 5 (10^10)*N^(5:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_rpow_atTop (sub_pos.mpr short)).eventually
        (eventually_ge_atTop (1/Ratio.price 100 5 (10^10)))] with N hn c
    have f := (div_le_iff₀ fact).mp c
    rw [Real.rpow_sub hn] at f
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,mul_comm] at f
    exact f
  obtain ⟨l,d⟩ := eventually_atTop.1 rule
  filter_upwards [eventually_ge_atTop l,eventually_ge_atTop (10^9:ℝ),
    eventually_ge_atTop (ActionGrowth.threshold a b T)] with K hk h k
  exact ⟨h,k,fun N n => d _ (hk.trans n)⟩

theorem parameters (hi : High a b T α K) (stage : Stage (log D) H)
    (large : K ≤ log D) (upper : H ≤ (log D)^α) :
    ∃ m k e L j, Ratio.ExtendedParameters D m k e L j H := by
  have dp : 0 < D := by
    by_contra! z
    have p := stage.pos
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero,log_zero] at p
    exact lt_irrefl _ p
  have l := (ActionGrowth.begin_at a b T).trans (hi.lower.trans large)
  exact Ratio.choose_scale dp ((le_max_right _ _).trans ((le_max_left _ _).trans l)) stage.base
    (upper.trans (hi.charge _ large))
end Growth.TerminalModel
end
@[expose] public noncomputable section
namespace Growth.TerminalDescent
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel
theorem first_move (p : Ratio.ExtendedParameters D m k e L j (u^α))
    (first : Initial S D u v α (L^945000000) t w) (est : Estimate a b T)
    (lo : 4 ≤ α) (init : K ≤ log D) (big : 10^9 ≤ K)
    (upper : u^α ≤ (log D)^α) (sq : (log D)^2 ≤ u^α) :
    Reached a b T α K ∨ Move (L^945000000) t w 0 D (u^α) := by
  by_cases pair : Split S L
  · exact Or.inr (OuterMove.double p first pair (big.trans init) sq)
  have q := first.original
  have miss : ∃ x, x ∉ S^(D/2) := by
    by_contra! all
    exact q.miss (fun x _ => all x)
  exact Or.inl ⟨G,_,S,D,m,k,e,L,j,_,init,q.mark,q.full,miss,p,q.cost,upper,
    InitialDetection.detect q (by linarith only [lo]) p,pair,outer p first est⟩

theorem action_move (p : Ratio.ExtendedParameters D m k e L j H)
    (fit : Fits A t w) (dep : i+2+2*limit t ≤ depth t) (est : Estimate a b T)
    (hi : High a b T α K) (large : K ≤ log D) (upper : H ≤ (log D)^α)
    (v : Valid A t w i D H) :
    Reached a b T α K ∨ Move A t w i D H := by
  have sq := ActionGrowth.square est fit (by omega) (hi.lower.trans large) v
  obtain ⟨J,g,G,b₁,l,X,τ,S,x,s,top,f,z⟩ := v
  let := x
  rcases DoubleMove.choose p s top f fit (by omega) z with h|out
  · by_cases pair : Split S L
    · exact Or.inr (DoubleMove.double p s top f fit (by omega) pair z (hi.large.trans large) sq)
    obtain ⟨q,mq⟩ := f.open_ball (inner fit (by omega))
    have miss : q ∉ S^(D/2) := fun hx => mq (pow_subset_pow_right s.unit (by omega) hx)
    exact Or.inl ⟨G,_,S,D,m,k,e,L,j,H,large,s,top,⟨q,miss⟩,p,z,upper,h,pair,
      inner_cost p s top f fit (by omega) est⟩
  exact Or.inr out
end Growth.TerminalDescent
end
@[expose] public noncomputable section
namespace Growth.TerminalDescent
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel
def Later (A t w i : ℕ) (N H : ℝ) :=
    ∃ r n : ℕ, r ≤ 2*i ∧ 0 < n ∧ N = log n ∧ Valid A t w r n H

theorem next_step {i r : ℕ} (fit : Fits A t w) (depth_le : r+2 ≤ depth t)
    (idx : r ≤ 2*i) (move : Move A t w r D H) :
    ∃ N' H', Step (log D) H N' H' ∧ N' ≤ (t:ℝ) ∧ Later A t w (i+1) N' H' := by
  obtain ⟨r',n',h',_,l',d',step,upper,v'⟩ := DoubleMove.bounded fit depth_le move
  exact ⟨_,_,step,upper,r',n',by omega,d',rfl,v'⟩

theorem stop (p : Ratio.ExtendedParameters D m k e L j (u^α))
    (first : Initial S D u v α (L^945000000) t w)
    (est : Estimate a b T) (hi : High a b T α K) (lo : 4 ≤ α) (short : α < 5)
    (init : K ≤ log D) (bd : log D ≤ t)
    (upper : u^α ≤ (log D)^α) (sq : (log D)^2 ≤ u^α)
    (room : K^7*u^α ≤ (log D)^8) : Reached a b T α K := by
  let A := L^945000000
  have fit : Fits A t w := first.fit
  let F : ℕ → ℝ → ℝ → Prop := fun i N H =>
    (i=0 ∧ N=log D ∧ H=u^α) ∨ Later A t w i N H
  have startF : F 0 (log D) (u^α) := Or.inl ⟨rfl,rfl,rfl⟩
  have stage := ChangeRadius.before p
  have lp : 1 ≤ log D := by linarith only [init,hi.large]
  have z : u^α ≤ (log D)^5 := by
    rw [← rpow_natCast]
    exact upper.trans (rpow_le_rpow_of_exponent_le lp (by push_cast;exact short.le))
  refine finish (F := F) stage bd z startF ?_
  intro i N H tr state
  suffices Reached a b T α K ∨ ∃ N' H', Step N H N' H' ∧ N' ≤ (t:ℝ) ∧ Later A t w (i+1) N' H' by
    rcases this with h|⟨y,z,r,s,g⟩
    · exact Or.inl h
    exact Or.inr ⟨y,z,r,s,Or.inr g⟩
  rcases state with ⟨rfl,rfl,rfl⟩|⟨r,n,ri,_,rfl,valid⟩
  · rcases first_move p first est lo init hi.large upper sq with end₁|step
    · exact Or.inl end₁
    exact Or.inr (next_step fit (by unfold depth;omega) (by omega) step)
  have d := tr.finite
  have large := tr.floor stage (by linarith only [hi.large]) room
  have up : H ≤ (log n)^α := by
    simpa only [one_mul] using tr.applies (c:=1) stage (by linarith only [lo] : 3 ≤ α)
      (by linarith only [short]) (by rwa [one_mul])
  obtain ⟨m',k',e',L',j',p'⟩ := parameters hi tr.stage large up
  rcases action_move p' fit (by unfold depth;omega) est hi large up valid with end₁|step
  · exact Or.inl end₁
  exact Or.inr (next_step fit (by unfold depth;omega) ri step)
end Growth.TerminalDescent
end

/- Growth project. The cost of the initial descent and the reserve.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.InitialCost
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel SmallReserve
variable (p : Ratio.ExtendedParameters D m k e L j H)
def mult (t : ℕ) := 4*(t+1)

theorem crude (A t : ℕ) :
    total A t ≤ (mult t)^(2*depth t+4)*A := by
  let d := depth t
  let C := RestrictionBudget.cap A t
  let B := mult t
  have b : 4 ≤ B := by unfold B mult; omega
  have one : 1 ≤ B^d := Nat.one_le_pow _ _ (by omega)
  have a : A ≤ C := Nat.le_mul_of_pos_left _ one
  have r : d ≤ B^d := by
    have v : d < 2^d := Nat.lt_two_pow_self
    exact v.le.trans (Nat.pow_le_pow_left (by omega) _)
  have k : 16*t*(t+1)+1 ≤ B^2 := by unfold B mult;nlinarith
  have l : 2*t ≤ B^2 := by unfold B mult;nlinarith
  have s : RestrictionBudget.cost A t ≤ 9*B^2*C := by
    unfold RestrictionBudget.cost FiniteExclusion.cost
    have z := Nat.mul_le_mul k (by omega : C+2*A ≤ 3*C)
    change 3*((16*t*(t+1)+1)*(C+2*A)) ≤ _
    linarith only [z]
  have u : d*charge A t ≤ B^d*B^2*C := by
    change d*(2*(C*t)) ≤ _
    linarith only [Nat.mul_le_mul_right C (Nat.mul_le_mul r l)]
  have w : 9*B^2*C ≤ 9*(B^d*B^2*C) := by
    linarith only [Nat.le_mul_of_pos_left (B^2*C) one]
  have y : 10*(B^d*B^2*C) ≤ B^2*(B^d*B^2*C) :=
    Nat.mul_le_mul_right _ (by nlinarith only [b])
  change RestrictionBudget.cost A t+d*charge A t ≤ B^(2*d+4)*A
  refine le_trans (b:=B^2*(B^d*B^2*C)) (by linarith only [s,u,w,y]) ?_
  change B^2*(B^d*B^2*(B^d*A)) ≤ _
  exact le_of_eq (by rw [pow_add,pow_mul];ring)

theorem half_log : (1:ℝ)/2 ≤ log 2 := by
  have x := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at x
  linarith only [x]
end Growth.InitialCost
end
@[expose] public noncomputable section
namespace Growth.InitialCost
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel SmallReserve
variable (p : Ratio.ExtendedParameters D m k e L j H)
theorem logarithmic :
    ∀ᶠ a : ℝ in atTop, 1 ≤ log a ∧ 10^11*(log a)^2 ≤ a := by
  have q := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/10^11)
  filter_upwards [q,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with a h ha hp
  change ‖log a^(2:ℝ)‖ ≤ 1/10^11*‖a^(1:ℝ)‖ at h
  rw [rpow_one,show (2:ℝ)=↑(2:ℕ) by norm_num,rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_pos hp] at h
  exact ⟨ha,by linarith only [h]⟩

theorem factor (h : 100 ≤ e) (lo : 1 ≤ log e) (sq : 10^11*(log e)^2 ≤ e) :
    mult (e^10)^(2*depth (e^10)+4) ≤ 2^e := by
  have z : 0 < e := by omega
  have l : mult (e^10) ≤ e^11 := by
    have x := Nat.mul_le_mul_right (e^10) h
    have y : 1 ≤ e^10 := Nat.one_le_pow _ _ z
    unfold mult
    rw [show e^11=e*e^10 by ring]
    omega
  have s := log_le_log (show (0:ℝ) < ↑(mult (e^10)) by unfold mult; positivity)
    (Nat.cast_le.mpr l)
  rw [Nat.cast_pow,log_pow] at s
  push_cast at s
  have r : (limit (↑(e^10:ℕ)):ℝ) < 40000000*log e+1 := by
    unfold limit
    rw [Nat.cast_pow,log_pow]
    push_cast
    exact lt_of_lt_of_eq (Nat.ceil_lt_add_one (by linarith only [lo] :
        0 ≤ 4000000*(10*log e))) (by ring)
  have d : ((2*depth (e^10)+4:ℕ):ℝ) ≤ 4*10^8*log e := by
    unfold depth
    push_cast
    push_cast at r
    linarith only [lo,r]
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (Real.log_le_log_iff (by unfold mult; positivity) (by positivity)).mp
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_ofNat]
  have w := mul_le_mul d s (log_nonneg (by unfold mult; exact_mod_cast
    (by omega : 1 ≤ 4*(e^10+1)))) (by linarith only [lo])
  linarith only [w,sq,sq_nonneg (log e),mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg e)]
end Growth.InitialCost
end
@[expose] public noncomputable section
namespace Growth.InitialVolume
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 2000000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel SmallReserve
variable (p : Ratio.ExtendedParameters D m k e L j H)
open InitialCost
include p

theorem scale : (e:ℝ) ≤ log D ∧ log D ≤ 1000000001*e := by
  have x := mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg e)
  have a := p.low
  rw [p.logeq] at a
  exact ⟨by linarith only [x,a,Nat.cast_nonneg (α:=ℝ) e],
    by linarith only [p.high,p.logle]⟩

theorem log_bd : log D ≤ (↑(e^10:ℕ):ℝ) := by
  refine (scale p).2.trans ?_
  have z : 1000000001*e ≤ e^10 := by
    have b : 1000000001 ≤ e^9 := le_trans (b:=(100:ℕ)^9) (by decide)
      (Nat.pow_le_pow_left p.high_e _)
    rw [show e^10=e^9*e by ring]
    exact Nat.mul_le_mul_right e b
  exact_mod_cast z

theorem budget : (↑(L^945000001:ℕ):ℝ) ≤ (D:ℝ)^(98/100:ℝ) := by
  rw [← loss]
  have a : (↑(L^10000000:ℕ):ℝ) ≤ root D := by
    apply le_of_pow_le_pow_left₀ (show (100:ℕ) ≠ 0 by decide) (nonneg D)
    rw [hundred,← Nat.cast_pow,← pow_mul]
    exact Nat.cast_le.mpr p.within
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) a 98
  rw [← Nat.cast_pow,← pow_mul] at v
  refine le_trans ?_ v
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right p.lp (by omega))

theorem unit_scale : L^945000001*L ≤ D := by
  rw [← pow_succ]
  refine le_trans ?_ p.within
  exact Nat.pow_le_pow_right p.lp (by omega)

theorem room : L^945000001*e^10 ≤ D := by
  have a : e^10 ≤ L := by have := p.poly;omega
  exact (Nat.mul_le_mul_left _ a).trans (unit_scale p)

theorem half : L^945000001 ≤ D/2 :=
  (Nat.le_div_iff_mul_le (by decide)).mpr
    ((Nat.mul_le_mul_left _ (by have := p.big; omega : 2 ≤ L)).trans (unit_scale p))

theorem fits (l : 1 ≤ log e) (sq : 10^11*(log e)^2 ≤ e) :
    Fits (L^945000000) (e^10) (L^945000001) := by
  refine ⟨pow_pos p.lp _,(crude _ _).trans ?_⟩
  rw [show L^945000001=L*L^945000000 from pow_succ' _ 945000000]
  apply Nat.mul_le_mul_right
  rw [p.radix]
  exact factor p.high_e l sq
end Growth.InitialVolume
end
@[expose] public noncomputable section
namespace Growth.InitialVolume
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 2000000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel SmallReserve
variable (p : Ratio.ExtendedParameters D m k e L j H)
open InitialCost
include p

theorem card (s : Alphabet S) (model : Model S L j) :
    log S.card ≤ 16*((e^8:ℕ):ℝ) := by
  have x := card_le_card (show S ⊆ S^(DetectedSize.short e) from
    fun _ hx => BGT.Walks.in_power s.unit hx (by have := DetectedSize.time p;omega))
  have y := x.trans (DetectedSize.cap p model)
  have z : (DetectedSize.dim j)^2 ≤ 16*e^8 := by
    unfold DetectedSize.dim
    have b := Nat.pow_le_pow_left p.aux 2
    rw [← pow_mul] at b
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ b
  have h : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,s.unit⟩)
  have q := log_le_log h (Nat.cast_le.mpr (y.trans (Nat.pow_le_pow_right (by decide) z)))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_ofNat] at q
  exact q.trans (mul_le_of_le_one_right (by positivity) Ratio.two_high)

theorem volume_est (s : Alphabet S) (model : Model S L j) (bound : mass S D ≤ H) :
    4*volume S D < (↑(e^10:ℕ):ℝ) := by
  have a : 4*(e^5+16*e^8) < e^10 := by
    have x := Nat.pow_le_pow_right (by have := p.high_e;omega : 0 < e) (by decide : 5 ≤ 8)
    have y := Nat.mul_le_mul_left (e^8) p.high_e
    have z := Nat.pow_le_pow_right (by have := p.high_e;omega : 0 < e) (by decide : 9 ≤ 10)
    rw [show e^9=e^8*e by ring] at z
    have := Nat.pow_pos (n:=8) (by have := p.high_e; omega : 0 < e)
    omega
  have c : 4*((↑(e^5:ℕ):ℝ)+16*↑(e^8:ℕ)) < (↑(e^10:ℕ):ℝ) := by exact_mod_cast a
  unfold mass at bound
  linarith only [c,card p s model,bound,p.hsmall]

theorem count (s : Alphabet S) (model : Model S L j) (bound : mass S D ≤ H) :
    (S^D).card < 2^(e^10) := by
  have a := volume_est p s model bound
  have z : 0 < ((S^D).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem_pow s.unit⟩)
  apply (Nat.cast_lt (α:=ℝ)).mp
  apply (log_lt_log_iff z (by positivity)).mp
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  unfold volume at a
  linarith only [a,mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg (e^10)),
    Nat.cast_nonneg (α:=ℝ) (e^10)]

theorem small (s : Alphabet S) (model : Model S L j) (bound : mass S D ≤ H) :
    volume S D ≤ root D/4 := by
  have a : L^100 ≤ D := le_trans (Nat.pow_le_pow_right p.lp (by omega)) p.within
  have b : (L:ℝ) ≤ root D := by
    apply le_of_pow_le_pow_left₀ (show (100:ℕ) ≠ 0 by decide) (nonneg D)
    rw [hundred,← Nat.cast_pow]
    exact Nat.cast_le.mpr a
  have c : e^10 ≤ L := by have := p.poly;omega
  linarith only [volume_est p s model bound,b,Nat.cast_le (α:=ℝ) |>.mpr c]
end Growth.InitialVolume
end
@[expose] public noncomputable section
namespace Growth.GroupReduction
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel
theorem setup (first : First S D v α u) (large : 10^9 ≤ v) (lo : 4 ≤ α) :
    Stage (log D) (u^α) ∧ u^α ≤ (log D)^α ∧ (log D)^2 ≤ u^α := by
  have a : 10^9 ≤ u := large.trans first.lower
  have vp : 1 ≤ u := by linarith only [a]
  have b := first.log
  have c := OuterObstruction.upper first (by linarith only [large])
  have pp : 0 < log D := by linarith only [a,b]
  have d : u^4 ≤ u^α := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le vp (by push_cast;exact lo)
  have e : (log D)^2 ≤ u^α := by
    have g := pow_le_pow_left₀ pp.le c 2
    have p : 4 ≤ u^2 := by nlinarith only [a]
    linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg u),g,d]
  refine ⟨⟨pp,le_trans ?_ e⟩,rpow_le_rpow (by linarith only [a]) b (by linarith only [lo]),e⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by linarith only [a,b]) pp.le

theorem reserve (large : 10^9 ≤ K) (room : K^7 ≤ log D)
    (short : α < 5) (upper : u^α ≤ (log D)^α) : K^7*u^α ≤ (log D)^8 := by
  have k : 1 ≤ K := by linarith only [large]
  have h := (one_le_pow₀ k (n:=7)).trans room
  have e : u^α ≤ (log D)^5 := by
    rw [← rpow_natCast]
    exact upper.trans (rpow_le_rpow_of_exponent_le h (by push_cast;exact short.le))
  have l := mul_le_mul_of_nonneg_left e (pow_nonneg (by linarith only [k]) 7)
  refine l.trans ((mul_le_mul_of_nonneg_right room (by have := zero_le_one.trans h;positivity)).trans ?_)
  rw [← pow_succ']
  exact pow_le_pow_right₀ h (by decide)
end Growth.GroupReduction
end
@[expose] public noncomputable section
namespace Growth.GroupReduction
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel
theorem reduction (est : Estimate a b T) (lo : 4 ≤ α) (short : α < 5)
    (bad : ¬∃ v, Good v α) : ∀ᶠ K : ℝ in atTop, Reached a b T α K := by
  obtain ⟨x,c⟩ := eventually_atTop.1 InitialCost.logarithmic
  filter_upwards [eventually_high a b T short] with K hi
  let v := max (max K (K^7)) (1000000001*x)
  have lb : K ≤ v := (le_max_left _ _).trans (le_max_left _ _)
  have large := hi.large.trans lb
  obtain ⟨G,g,S,D,u,h⟩ := exists_first (show ¬Good v α from fun H => bad ⟨v,H⟩)
  obtain ⟨stage,upper,sq⟩ := setup h large lo
  have init := h.lower.trans h.log
  have bound := lb.trans init
  obtain ⟨m,k,e,L,j,p⟩ := TerminalModel.parameters hi stage bound upper
  have q : 1000000001*x ≤ v := le_max_right _ _
  have xe : x ≤ (e:ℝ) := by linarith only [q,init,(InitialVolume.scale p).2]
  have model : Model S L j := InitialDetection.detect h (by linarith only [lo]) p
  have f := InitialVolume.fits p (c _ xe).1 (c _ xe).2
  have pos : 0 < e^10 := Nat.pow_pos (by have := p.high_e;omega)
  have s : Initial S D u v α (L^945000000) (e^10) (L^945000001) :=
    ⟨h,by linarith only [large],InitialVolume.small p h.mark model h.cost,
      InitialVolume.half p,InitialVolume.budget p,pos,InitialVolume.count p h.mark model h.cost,
      InitialVolume.room p,f⟩
  have y : K^7 ≤ v := (le_max_right _ _).trans (le_max_left _ _)
  exact TerminalDescent.stop p s est hi lo short bound (InitialVolume.log_bd p) upper sq
    (reserve hi.large (y.trans init) short upper)

theorem criterion (est : Estimate a b T) (lo : 4 ≤ α) (short : α < 5)
    (blocked : ∃ K, ¬Reached a b T α K) :
    ∃ v, Good v α := by
  by_contra bad
  obtain ⟨K,r⟩ := blocked
  obtain ⟨m,h,l⟩ := ((reduction est lo short bad).and (eventually_ge_atTop K)).exists
  obtain ⟨G,g,S,D,m',k,e,L,j,H,z,s⟩ := h
  exact r ⟨G,g,S,D,m',k,e,L,j,H,l.trans z,s⟩
end Growth.GroupReduction
end

/- Growth project. Bounding the full volume by the earlier C3 row.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.LimitedCenters
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations Module
open Finset Filter Real
open scoped Pointwise Classical
set_option maxHeartbeats 1250000
-- Adapted from PowerGap.RatioSeparated.
open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

variable {d j q z J e : ℕ}
open Wave
set_option exponentiation.threshold 25000000

variable (V : Frame W L d C δ)

theorem short_cover (sep : V.Detect z) (sub : S ⊆ P.dom) (big : 64 ≤ J)
    (jl : J ≤ L) (len : n*J ≤ L) (room : n*J+n*J ≤ z) (dim : 4*d ≤ m) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (_ : DecidableEq (F →L[ℝ] F))
      (X Y : Finset (F →L[ℝ] F)), Y.card ≤ (P.dom^(n*J)).card ∧
        Data (S^n).card J m X Y := by
  classical
  have le := Nat.le_mul_of_pos_right n (by omega : 0 < J)
  have a := compress_precision V.big len
  have t : ((L:ℝ)^1599)⁻¹ ≤ ((J:ℝ)^1599)⁻¹ := by
    have jp : 0 < (J:ℝ) := by exact_mod_cast (by omega : 0 < J)
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ jp.le (Nat.cast_le.mpr jl) 1599)
  have acc := a.1.trans t
  have lim : n*J ≤ N := by have := V.room; omega
  have low := le.trans lim
  have small := (compress_precision V.big (le.trans len)).1.trans t
  let X := (P.dom^n).image V.Z.compress
  let Y := (P.dom^(n*J)).image V.Z.compress
  refine ⟨V.Z.space,inferInstance,inferInstance,inferInstance,inferInstance,X,Y,card_image_le,big,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : X.card = (P.dom^n).card := by
      apply card_image_of_injOn
      intro x hx y hy e
      by_contra ne
      have b := V.apart sep (le.trans len) (by omega) hx hy ne
      rw [e,sub_self] at b
      apply b.not_ge
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro v
      change ‖(0 : V.Z.space)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg v)
    rw [eq]
    exact card_le_card (pow_subset_pow_left sub)
  · rw [V.Z.dim_space]
    exact (Nat.mul_le_mul_left 4 V.rank).trans dim
  · exact mem_image.mpr ⟨1,one_mem_pow W.unit,compress_one V.Z⟩
  · exact image_mono _ (pow_subset_pow_right W.unit le)
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact V.Z.compress_norm u
  · intro x hx v
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left small 1) (norm_nonneg v)).trans
      (compress_lower V.Z low hu v)
  · intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact V.apart sep len room hu hv (fun e => ne (congrArg _ e))
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have hy := inv_power W.inv hu
    refine ⟨_,mem_image_of_mem _ hy,?_⟩
    have e := compress_pair V.Z (pow_subset_pow_right W.unit low hu) low hy
    rw [mul_inv_cancel,BGT.Gap.Power.compress_one] at e
    exact e.trans small
  intro x hx
  obtain ⟨u,hu,b⟩ := compress_products V.Z low lim hx
  exact ⟨_,mem_image_of_mem _ hu,b.trans (by rw [← Nat.cast_mul]; exact acc)⟩
end Growth.LimitedCenters
end
@[expose] public noncomputable section
namespace Growth.LimitedCenters
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations Module
open Finset Filter Real
open scoped Pointwise Classical
set_option maxHeartbeats 1250000
-- Adapted from PowerGap.RatioModel.
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [DecidableEq (H →L[ℝ] H)] {A B : Finset (H →L[ℝ] H)}
  {m J n K : ℕ}

theorem count {c : ℕ} (h : Data m J n A B) (packing : Sketch.CoveredProducts J n K c)
    (amount : B.card ≤ 2^c) : m < K := by
  classical
  have jp : 0 < J := by have := h.big; omega
  have pos : 0 ≤ ((J:ℝ)^1599)⁻¹ := by positivity
  have a := rotation_precision h.big jp le_rfl
  have upper : ∀ X ∈ A, ‖X‖ ≤ 1 := fun X hX => h.upper _ (h.sub hX)
  obtain ⟨W,num,sep,close⟩ := rotate pos a.1 upper h.lower
    (fun _ hx _ hy => h.separate _ (h.sub hx) _ (h.sub hy))
  apply h.amount.trans_lt
  rw [← num]
  apply packing W B (by have := h.dim; omega) amount sep
  intro U hu
  obtain ⟨X,hx,ex⟩ := trace_word upper (trace_alphabet pos h.one upper h.inv close) hu
  obtain ⟨Y,hy,ey⟩ := h.cover _ hx
  refine ⟨Y,hy,?_⟩
  rw [← sub_add_sub_cancel (op U) X Y]
  exact (norm_add_le _ _).trans ((add_le_add ex ey).trans a.2)
end Growth.LimitedCenters
end
@[expose] public noncomputable section
namespace Growth.LimitedCenters
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Gap.Power.Rotations Module
open Finset Filter Real
open scoped Pointwise Classical
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 2000000000
open Growth.Uniform DetectedSize DoubleMove
theorem alphabet {G : Type} [Group G] {S : Finset G} {D m k e L j J d K c : ℕ} {H : ℝ}
    (p : ExtendedParameters D m k e L j H) (model : Model S L j)
    (big : 64 ≤ J) (early : J ≤ short e) (bound : dim j ≤ d)
    (packing : Sketch.CoveredProducts J d K c) (small : (S^D).card ≤ 2^c) :
    S.card < K := by
  obtain ⟨r,pl,rp,P,o,W,V,z⟩ := model
  have u := Nat.mul_le_mul_left (short e) early
  have l := horizon p
  have b : short e*J ≤ L := by omega
  have a := short_cover V z o.sub big (early.trans ((inside p).trans p.scale))
    (b.trans p.scale) (by omega) bound
  obtain ⟨F,f,g,h,i,X,Y,sub,cov⟩ := a
  have q : r*(short e*J) ≤ D := by
    refine le_trans (Nat.mul_le_mul pl b) ?_
    rw [← sq]
    refine le_trans ?_ p.within
    exact Nat.pow_le_pow_right p.lp (by omega)
  rw [o.dom,← pow_mul] at sub
  have hY := sub.trans ((card_le_card (pow_subset_pow_right o.letters.unit q)).trans small)
  have cp : S ⊆ S^(short e) := fun _ hx =>
    BGT.Walks.in_power o.letters.unit hx (by have := time p;omega)
  exact (card_le_card cp).trans_lt (count cov packing hY)
end Growth.LimitedCenters
end
@[expose] public noncomputable section
namespace Growth.PilotScale
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 20000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open Growth.Uniform InitialCost
theorem half_power {x d : ℕ} (xp : 0 < x) (big : 2*d ≤ x) :
    (x:ℝ)^d ≤ 2*(↑(x-1:ℕ):ℝ)^d := by
  have p : (0:ℝ) < x := Nat.cast_pos.mpr xp
  have b : 2*(d:ℝ) ≤ x := by exact_mod_cast big
  have l : (1:ℝ) ≤ x := by exact_mod_cast xp
  have m : -2 ≤ -(1/(x:ℝ)) := by
    have t := one_div_le_one_div_of_le zero_lt_one l
    linarith only [t]
  have s : 1/2 ≤ ((↑(x-1:ℕ):ℝ)/x)^d := by
    rw [Nat.cast_sub xp,Nat.cast_one,sub_div,div_self (ne_of_gt p),sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow m d)
    have h := (div_le_iff₀ p).mpr (show (d:ℝ) ≤ 1/2*x by linarith only [b])
    rw [mul_neg,mul_one_div]
    linarith only [h]
  rw [div_pow,le_div_iff₀ (by positivity)] at s
  linarith only [s]

theorem locate {N : ℝ} {d y : ℕ} (p : 0 < d) (lo : (y:ℝ)^d < N) :
    ∃ x : ℕ, y < x ∧ N ≤ (x:ℝ)^d ∧ (↑(x-1:ℕ):ℝ)^d < N := by
  have h : ∃ x : ℕ, N ≤ (x:ℝ)^d := by
    obtain ⟨z,hz⟩ := exists_nat_gt (max 1 N)
    exact ⟨z,(le_max_right _ _).trans (hz.le.trans (le_self_pow₀
      ((le_max_left _ _).trans hz.le) p.ne'))⟩
  let x := Nat.find h
  have a : N ≤ (x:ℝ)^d := Nat.find_spec h
  have b : y < x := by
    by_contra! m
    exact lo.not_ge (a.trans (pow_le_pow_left₀ (Nat.cast_nonneg x) (Nat.cast_le.mpr m) _))
  exact ⟨x,b,a,lt_of_not_ge (Nat.find_min h (show x-1 < Nat.find h by unfold x at *;omega))⟩
end Growth.PilotScale
end
@[expose] public noncomputable section
namespace Growth.PilotScale
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 20000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open Growth.Uniform InitialCost
theorem pick (y : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∃ x : ℕ, y ≤ x ∧ 10^8 ≤ x ∧
      (x:ℝ)^997000 ≤ N ∧ N ≤ (x:ℝ)^998000 := by
  filter_upwards [eventually_gt_atTop ((↑(max y (10^8:ℕ)):ℝ)^998000)] with N n
  obtain ⟨x,h,v,l⟩ := locate (by decide : 0 < 998000) n
  have e := (le_max_right _ _).trans h.le
  have b := half_power (x:=x) (d:=998000) (by omega) (by omega)
  have t : 2 ≤ (x:ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
  have m : (x:ℝ)^997000*2 ≤ (x:ℝ)^998000 := by
    rw [show 998000=997000+1000 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left (t.trans (le_self_pow₀ (by linarith only [t])
      (by decide : 1000 ≠ 0))) (by positivity)
  exact ⟨x,(le_max_left _ _).trans h.le,e,by linarith only [l,b,m],v⟩

theorem below {x : ℕ} (b : 10^8 ≤ x) (p : Ratio.ExtendedParameters D m k e L j H)
    (le : (x:ℝ)^997000 ≤ log D) : 64 ≤ 2^(x^988100) ∧
      2^(x^988100) ≤ DetectedSize.short e := by
  have z : 6 ≤ x^988100 := le_trans (b:=x) (by omega)
    (Nat.le_self_pow (by decide : 988100 ≠ 0) _)
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < 2) z, Nat.pow_le_pow_right (by decide) ?_⟩
  have upper := le.trans (InitialVolume.scale p).2
  rw [← Nat.cast_pow] at upper
  have v : x^997000 ≤ 1000000001*e := by exact_mod_cast upper
  have q : 4*1000000001 ≤ x^8900 := by
    have xx : (10^8:ℕ)^2 ≤ x^2 := Nat.pow_le_pow_left b 2
    exact le_trans (b:=x^2) (by omega) (Nat.pow_le_pow_right (by omega) (by decide))
  have r := Nat.mul_le_mul_left (x^988100) q
  rw [← pow_add,show 988100+8900 = 997000 by decide] at r
  omega
end Growth.PilotScale
end
@[expose] public noncomputable section
namespace Growth.PilotVolume
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 20000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open Growth.Uniform InitialCost
open PilotScale
variable {x : ℕ}
theorem tiny (b : 10^8 ≤ x) (p : Ratio.ExtendedParameters D m k e L j H)
    (v : log D ≤ (x:ℝ)^998000)
    (upper : H ≤ (log D)^α) (top : α ≤ 40000001/10^7) :
    DetectedSize.dim j ≤ x^2999941 := by
  have l : 1 ≤ log D := by
    have t : (1:ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by have := p.high_e;omega)
    exact t.trans (InitialVolume.scale p).1
  have z : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have h := upper.trans (rpow_le_rpow_of_exponent_le l top)
  have u : H ≤ log D * (log D)^(30000001/10^7:ℝ) := by
    rw [show (40000001/10^7:ℝ) = 1+30000001/10^7 by norm_num,
      Real.rpow_add (by linarith only [l] : 0 < log D),rpow_one] at h
    exact h
  have d := DetectedSize.dimension p
  have f : (DetectedSize.dim j:ℝ) ≤ 9*(log D)^(30000001/10^7:ℝ) := by
    apply (mul_le_mul_iff_left₀ (show 0 < log D by linarith only [l])).mp
    linarith only [u,d]
  have g := Real.rpow_le_rpow (zero_le_one.trans l) v
    (show (0:ℝ) ≤ 30000001/10^7 by norm_num)
  rw [← rpow_natCast (x:ℝ) 998000,← Real.rpow_mul (Nat.cast_nonneg _)] at g
  have w : (log D)^(30000001/10^7:ℝ) ≤ (x:ℝ)^2994001 := by
    refine g.trans ?_
    rw [← rpow_natCast (x:ℝ) 2994001]
    exact Real.rpow_le_rpow_of_exponent_le z (by norm_num)
  have q : 9 ≤ (x:ℝ)^5940 :=
    le_trans (b:=(x:ℝ)) (by exact_mod_cast (show 9 ≤ x by omega))
      (le_self_pow₀ z (by decide))
  have a := f.trans (mul_le_mul q w (by positivity) (by positivity))
  rw [← pow_add,show 5940+2994001=2999941 by decide] at a
  exact_mod_cast a

theorem pay (b : 10^8 ≤ x) (p : Ratio.ExtendedParameters D m k e L j H)
    (v : log D ≤ (x:ℝ)^998000) : H ≤ (x:ℝ)^5063958 := by
  have a := (InitialVolume.scale p).1.trans v
  have h := pow_le_pow_left₀ (Nat.cast_nonneg e) a 5
  rw [← pow_mul] at h
  have c := p.hsmall
  rw [Nat.cast_pow] at c
  exact (c.trans h).trans (pow_le_pow_right₀
    (by exact_mod_cast (show 1 ≤ x by omega)) (by decide))

theorem fit (b : 10^8 ≤ x) (le : (x:ℝ)^997000 ≤ N) :
    (x:ℝ)^5064004 ≤ N^(127/25:ℝ) := by
  have z := Real.rpow_le_rpow (by positivity) le (by norm_num : (0:ℝ) ≤ 127/25)
  rw [← rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)] at z
  refine le_trans ?_ z
  rw [← rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
end Growth.PilotVolume
end
@[expose] public noncomputable section
namespace Growth.PilotVolume
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 20000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open Growth.Uniform InitialCost
open PilotScale
variable {x : ℕ}
theorem lower_size (s : Alphabet S) {M : ℕ}
    (c : volume S D ≤ (M:ℝ)*log 2) : (S^D).card ≤ 2^M := by
  have h : 0 < ((S^D).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem_pow s.unit⟩)
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (log_le_log_iff h (by positivity)).mp
  rwa [Nat.cast_pow,Nat.cast_ofNat,log_pow]

theorem invert (b : 10^8 ≤ x) (s : Alphabet S) (bound : mass S D ≤ H)
    (pay : H ≤ (x:ℝ)^5063958)
    (count : ∀ z ≥ x, (S^D).card ≤ 2^(z^5064004) → S.card < 2^(z^5063958)) :
    volume S D ≤ (x:ℝ)^5064004 := by
  by_contra! big
  have q : (x:ℝ)^5064004 < volume S D/log 2 := by
    apply (lt_div_iff₀ Ratio.two_pos).mpr
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) Ratio.two_high) big
  obtain ⟨z,gt,up,down⟩ := locate (by decide : 0 < 5064004) q
  have a := (div_le_iff₀ Ratio.two_pos).mp up
  rw [← Nat.cast_pow] at a
  have u := count z gt.le (lower_size s a)
  have c := log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,s.unit⟩)) (Nat.cast_le.mpr u.le)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow] at c
  have d := c.trans (mul_le_of_le_one_right (by positivity) Ratio.two_high)
  have low := (lt_div_iff₀ Ratio.two_pos).mp down
  have high := half_power (x:=z) (d:=5064004) (by omega) (by omega)
  have t := mul_le_mul_of_nonneg_left half_log (pow_nonneg (Nat.cast_nonneg (z-1)) 5064004)
  have f := pay.trans (pow_le_pow_left₀ (Nat.cast_nonneg x) (Nat.cast_le.mpr gt.le) _)
  have more : 8*(z:ℝ)^5063958 ≤ (z:ℝ)^5064004 := by
    have l : 8 ≤ (z:ℝ)^46 := le_trans (b:=(z:ℝ))
      (by exact_mod_cast (show 8 ≤ z by omega))
      (le_self_pow₀ (by exact_mod_cast (show 1 ≤ z by omega)) (by decide))
    have v := mul_le_mul_of_nonneg_right l (pow_nonneg (Nat.cast_nonneg z) 5063958)
    rwa [← pow_add,show 46+5063958=5064004 by decide] at v
  unfold mass at bound
  linarith only [bound,d,low,high,t,f,more]
end Growth.PilotVolume
end
@[expose] public noncomputable section
namespace Growth.Simultaneous
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 20000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open Growth.Uniform InitialCost
open PilotScale PilotVolume TerminalModel
variable {x : ℕ}
theorem total {r : ℕ} (pilot : Pilot r) (top : α ≤ 40000001/10^7)
    (h : Terminal S D m k e L j a b T H α)
    (y : r ≤ x) (b : 10^8 ≤ x) (le : (x:ℝ)^997000 ≤ log D)
    (v : log D ≤ (x:ℝ)^998000) : volume S D ≤ (log D)^(127/25:ℝ) := by
  have p := h.params
  obtain ⟨big,early⟩ := below b p le
  refine le_trans (invert b h.mark h.mass_le (pay b p v) ?_) (fit b le)
  intro z h₁ size
  exact LimitedCenters.alphabet p h.model big early (tiny b p v h.upper top)
    (pilot _ y _ h₁) size

theorem alphabet_range (p : Ratio.ExtendedParameters D m k e L j H)
    (hp : 0 < n) (le : 4*log n ≤ log D) : n ≤ L^940000000 := by
  have l : 0 < L^940000000 := ChangeRadius.middle p
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (log_le_log_iff (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr l)).mp
  rw [Nat.cast_pow,log_pow]
  push_cast
  linarith only [p.logp,p.high,le]

theorem normal_growth (h : Terminal S D m k e L j a b T H α)
    (sub : Y ⊆ S^L) (y : Alphabet Y) (ny : gen Y ≠ ⊥) (norm : (gen Y).Normal)
    (large : ShortProjections.enough a b T ≤ log n)
    (le : 4*log n ≤ log D) :
    ShortProjections.price a b*(log n)^(power a b) < log (((Y^n).card:ℝ)/Y.card) :=
  h.projects Y y ny norm sub n large (alphabet_range h.params (ShortProjections.logs large).1 le)
end Growth.Simultaneous
end
@[expose] public noncomputable section
namespace Growth.Simultaneous
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 20000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open Growth.Uniform InitialCost
open PilotScale PilotVolume TerminalModel
variable {x : ℕ}
def Example (a b T : ℕ) (α K : ℝ) : Prop :=
  ∃ (G : Type) (_inst : Group G) (S : Finset G) (D m k e L j : ℕ) (H : ℝ),
    K ≤ log D ∧ Terminal S D m k e L j a b T H α ∧ volume S D ≤ (log D)^(127/25:ℝ)

theorem examples {r : ℕ} (pilot : Pilot r) (est : Estimate a b T)
    (lo : 4 ≤ α) (top : α ≤ 40000001/10^7) (bad : ¬∃ v, Good v α)
    (K : ℝ) : Example a b T α K := by
  have s := GroupReduction.reduction est lo (by linarith only [top]) bad
  obtain ⟨x,p⟩ := eventually_atTop.1 (pick r)
  obtain ⟨M,u,high⟩ := (s.and (eventually_ge_atTop (max K x))).exists
  obtain ⟨G,g,S,D,m,k,e,L,j,H,large,h⟩ := u
  obtain ⟨z,d,b,l,v⟩ := p _ ((le_max_right _ _).trans (high.trans large))
  exact ⟨G,g,S,D,m,k,e,L,j,H,(le_max_left _ _).trans (high.trans large),h,total pilot top h d b l v⟩
end Growth.Simultaneous
end

/- Growth project. A terminal marking admits no further restriction of the prescribed cost.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.WideReturn
open BGT.Gap BGT.Gap.Power BGT.Walks Finset Subgroup Real Filter
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 950000
set_option exponentiation.threshold 25000000
open LiftSeries SmallReserve MinimalVolume RestrictInner ActionMarking
variable {G : Type} [Group G] {S E : Finset G}
  {R D b w m k e L j r D' : ℕ} {u v α H : ℝ}
open LengthSections TransferData
variable {J : Type} [Group J] {l : J → ℕ} {X : Finset J} {T : Finset G}
  {τ : G →* MulAut J} {A t U U' : ℕ}
open BudgetRate RestrictionBudget DoubleMove
variable {N N' H' : ℝ} {i : ℕ}
def fee : ℝ := 1/10^5

theorem pay (lo : 4 ≤ α) : 1+fee ≤ Ratio.increase^α := by
  unfold fee Ratio.increase
  refine le_trans ?_ (one_add_mul_self_le_rpow_one_add
    (by norm_num : (-1:ℝ) ≤ 3965/1000000000) (by linarith : 1 ≤ α))
  linarith only [lo]

theorem initial (h : First S D v α u) (lo : 4 ≤ α)
    (p : Ratio.ExtendedParameters D m k e L j (u^α)) (short : r ≤ L) (pos : 0 < r)
    (z : Ratio.Descent S D (r*L) L (L^1000003970) (u^α) fee) : False := by
  obtain ⟨X,E,n,_,⟨x,hx,xk,ne⟩,loss,s,_,sub,cost,_,back⟩ := z
  let := n
  let q := QuotientGroup.mk' (gen X)
  have ker : q.ker = gen X := QuotientGroup.ker_mk' _
  have xp : x ∈ q.ker := by rwa [ker]
  have sz := loss _ _ (Classical.typeDecidableEq _) q ker.ge
  have small :=
    (add_le_add h.cost sz).trans p.small_charge
  have a : 1 ≤ Ratio.increase := by unfold Ratio.increase;norm_num
  have up := h.room.pos
  have price : mass E (L^1000003970) ≤ (Ratio.increase*u)^α := by
    have bound := Ratio.pay up (by norm_num : (0:ℝ) ≤ 1) a (pay lo)
    simp only [one_mul] at bound
    exact cost.trans bound
  have room : (4:ℝ)^100*exp (Ratio.increase*u) ≤ ((L^1000003970:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.log (by linarith))) (by positivity)).trans
      p.far_return
  have series := series_of_short (back (InitialDetection.subgroup h s up h.lower a price room sub))
  have coverage := p.far_half short
  have u₀ := p.far_budget short
  have l : 0 < r*L := Nat.mul_pos pos p.lp
  have bound : (D:ℝ) ≤ (↑(D-r*L):ℝ)+(D:ℝ)^(98/100:ℝ) := by
    rw [Nat.cast_sub (by omega : r*L ≤ D)]
    linarith only [u₀]
  have t := h.small_image (QuotientGroup.mk'_surjective (gen X)) p.large_root
    (by omega : D-r*L+r*L ≤ D) (by omega) bound hx xp ne small
  rw [ker] at t
  exact t series
end Growth.WideReturn
end
@[expose] public noncomputable section
namespace Growth.WideReturn
open BGT.Gap BGT.Gap.Power BGT.Walks Finset Subgroup Real Filter
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 950000
set_option exponentiation.threshold 25000000
open LiftSeries SmallReserve MinimalVolume RestrictInner ActionMarking
variable {G : Type} [Group G] {S E : Finset G}
  {R D b w m k e L j r D' : ℕ} {u v α H : ℝ}
open LengthSections TransferData
variable {J : Type} [Group J] {l : J → ℕ} {X : Finset J} {T : Finset G}
  {τ : G →* MulAut J} {A t U U' : ℕ}
open BudgetRate RestrictionBudget DoubleMove
variable {N N' H' : ℝ} {i : ℕ}
theorem inner (f : Frame l X (S^D) τ R A t w U)
    (d : Budget R A t U U') (s : Alphabet S) (b : gen S = ⊤)
    (p : Ratio.ExtendedParameters D m k e L j H)
    (a : Ratio.Descent S D (r*L) L (L^1000003970) H fee) :
    Ready (maxLength R A t) A t w U' (L^1000003970-1) ((1+fee)*H) := by
  obtain ⟨_,F,_,_,_,_,z,n,sub,cost,live,_⟩ := a
  have i : S ⊆ S^D := fun _ hx => in_power s.unit hx p.rad
  have h := live (ActionDetection.rigid f d s b i)
  have eq : L^1000003970-1+1 = L^1000003970 := Nat.sub_add_cancel
    (show 0 < L^1000003970 from pow_pos p.lp _)
  apply ActionMarking.reduce f d s b i z h n
  · rw [eq]
    exact sub.trans (pow_subset_pow_right s.unit (by omega))
  rwa [eq]
end Growth.WideReturn
end
@[expose] public noncomputable section
namespace Growth.WideReturn
open BGT.Gap BGT.Gap.Power BGT.Walks Finset Subgroup Real Filter
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 950000
set_option exponentiation.threshold 25000000
open LiftSeries SmallReserve MinimalVolume RestrictInner ActionMarking
variable {G : Type} [Group G] {S E : Finset G}
  {R D b w m k e L j r D' : ℕ} {u v α H : ℝ}
open LengthSections TransferData
variable {J : Type} [Group J] {l : J → ℕ} {X : Finset J} {T : Finset G}
  {τ : G →* MulAut J} {A t U U' : ℕ}
open BudgetRate RestrictionBudget DoubleMove
variable {N N' H' : ℝ} {i : ℕ}
theorem advanced (s : Stage N H) (z : improve*N ≤ N')
    (upper : N' ≤ (1+3970/10^9)*N) (cost : H' ≤ (1+fee)*H) :
    Step N H N' (max (10^7*N') H') := by
  have h : (1+fee) ≤ cut*improve^(3:ℝ) := by
    unfold fee BudgetRate.cut improve
    norm_num
  refine rising s (by unfold improve; norm_num : 1 ≤ improve) z
    (max_le ?_ (cost.trans (mul_le_mul_of_nonneg_right h s.hp.le))) (le_max_left _ _)
  have p := s.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h s.hp.le)
  unfold fee
  linarith only [upper,p,s.base]


theorem step (p : Ratio.ExtendedParameters D m k e L j H)
    (v : Valid A t w (i+1) (L^1000003970-1) ((1+fee)*H)) :
    Move A t w i D H :=
  ⟨i+1,_,_,by omega,by omega,ChangeRadius.plus p,
    advanced (ChangeRadius.before p) (ChangeRadius.increase p) (ChangeRadius.ceiling p) le_rfl,
    adjusted v (le_max_right _ _)⟩
end Growth.WideReturn
end
@[expose] public noncomputable section
namespace Growth.ReturnTestGroup
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel
def Returns (S : Finset G) (D L : ℕ) (H : ℝ) :=
  Ratio.Descent S D (L*L) L (L^1000003970) H WideReturn.fee

def Ready (a b T : ℕ) (α K : ℝ) : Prop :=
  ∃ (G : Type) (_inst : Group G) (S : Finset G) (D m k e L j : ℕ) (H : ℝ),
    K ≤ log D ∧ Terminal S D m k e L j a b T H α ∧ ¬Returns S D L H

theorem descend (p : Ratio.ExtendedParameters D m k e L j H)
    (s : Alphabet S) (top : gen S = ⊤)
    (f : Frame l X (S^D) τ (length A t i) A t w (left A t w i))
    (fit : Fits A t w) (dep : i+1 ≤ depth t)
    (ret : Returns S D L H) :
    Move A t w i D H :=
  WideReturn.step p (WideReturn.inner f (enough fit dep) s top p ret)
end Growth.ReturnTestGroup
end
@[expose] public noncomputable section
namespace Growth.ReturnTestGroup
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel
theorem first_move (p : Ratio.ExtendedParameters D m k e L j (u^α))
    (first : Initial S D u v α (L^945000000) t w) (est : Estimate a b T)
    (lo : 4 ≤ α) (init : K ≤ log D) (big : 10^9 ≤ K)
    (upper : u^α ≤ (log D)^α) (sq : (log D)^2 ≤ u^α) :
    Ready a b T α K ∨ Move (L^945000000) t w 0 D (u^α) := by
  by_cases pair : Split S L
  · exact Or.inr (OuterMove.double p first pair (big.trans init) sq)
  have q := first.original
  have miss : ∃ x, x ∉ S^(D/2) := by
    by_contra! all
    exact q.miss (fun x _ => all x)
  have guard : ¬Returns S D L (u^α) :=
    WideReturn.initial q lo p le_rfl p.lp
  exact Or.inl ⟨G,_,S,D,m,k,e,L,j,_,init,⟨q.mark,q.full,miss,p,q.cost,upper,
    InitialDetection.detect q (by linarith only [lo]) p,pair,outer p first est⟩,guard⟩

theorem action_move (p : Ratio.ExtendedParameters D m k e L j H)
    (fit : Fits A t w) (dep : i+2+2*limit t ≤ depth t) (est : Estimate a b T)
    (hi : High a b T α K) (large : K ≤ log D) (upper : H ≤ (log D)^α)
    (v : Valid A t w i D H) :
    Ready a b T α K ∨ Move A t w i D H := by
  have sq := ActionGrowth.square est fit (by omega) (hi.lower.trans large) v
  obtain ⟨J,g,G,b₁,l,X,τ,S,x,s,top,f,z⟩ := v
  let := x
  by_cases guard : Returns S D L H
  · exact Or.inr (descend p s top f fit (by omega) guard)
  rcases DoubleMove.choose p s top f fit (by omega) z with h|out
  · by_cases pair : Split S L
    · exact Or.inr (DoubleMove.double p s top f fit (by omega) pair z (hi.large.trans large) sq)
    obtain ⟨q,mq⟩ := f.open_ball (inner fit (by omega))
    have miss : q ∉ S^(D/2) := fun hx => mq (pow_subset_pow_right s.unit (by omega) hx)
    exact Or.inl ⟨G,_,S,D,m,k,e,L,j,H,large,⟨s,top,⟨q,miss⟩,p,z,upper,h,pair,
      inner_cost p s top f fit (by omega) est⟩,guard⟩
  exact Or.inr out
end Growth.ReturnTestGroup
end
@[expose] public noncomputable section
namespace Growth.ReturnTestGroup
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel
open TerminalDescent

theorem stop (p : Ratio.ExtendedParameters D m k e L j (u^α))
    (first : Initial S D u v α (L^945000000) t w)
    (est : Estimate a b T) (hi : High a b T α K) (lo : 4 ≤ α) (short : α < 5)
    (init : K ≤ log D) (bd : log D ≤ t)
    (upper : u^α ≤ (log D)^α) (sq : (log D)^2 ≤ u^α)
    (room : K^7*u^α ≤ (log D)^8) : Ready a b T α K := by
  let A := L^945000000
  have fit : Fits A t w := first.fit
  let F : ℕ → ℝ → ℝ → Prop := fun i N H =>
    (i=0 ∧ N=log D ∧ H=u^α) ∨ Later A t w i N H
  have startF : F 0 (log D) (u^α) := Or.inl ⟨rfl,rfl,rfl⟩
  have stage := ChangeRadius.before p
  have lp : 1 ≤ log D := by linarith only [init,hi.large]
  have z : u^α ≤ (log D)^5 := by
    rw [← rpow_natCast]
    exact upper.trans (rpow_le_rpow_of_exponent_le lp (by push_cast;exact short.le))
  refine finish (F := F) stage bd z startF ?_
  intro i N H tr state
  suffices Ready a b T α K ∨ ∃ N' H', Step N H N' H' ∧ N' ≤ (t:ℝ) ∧ Later A t w (i+1) N' H' by
    rcases this with h|⟨y,z,r,s,g⟩
    · exact Or.inl h
    exact Or.inr ⟨y,z,r,s,Or.inr g⟩
  rcases state with ⟨rfl,rfl,rfl⟩|⟨r,n,ri,_,rfl,valid⟩
  · rcases first_move p first est lo init hi.large upper sq with end₁|step
    · exact Or.inl end₁
    exact Or.inr (next_step fit (by unfold depth;omega) (by omega) step)
  have d := tr.finite
  have large := tr.floor stage (by linarith only [hi.large]) room
  have up : H ≤ (log n)^α := by
    simpa only [one_mul] using tr.applies (c:=1) stage (by linarith only [lo] : 3 ≤ α)
      (by linarith only [short]) (by rwa [one_mul])
  obtain ⟨m',k',e',L',j',p'⟩ := parameters hi tr.stage large up
  rcases action_move p' fit (by unfold depth;omega) est hi large up valid with end₁|step
  · exact Or.inl end₁
  exact Or.inr (next_step fit (by unfold depth;omega) ri step)
end Growth.ReturnTestGroup
end
@[expose] public noncomputable section
namespace Growth.ReturnTestGroup
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel
open GroupReduction

theorem reduction (est : Estimate a b T) (lo : 4 ≤ α) (short : α < 5)
    (bad : ¬∃ v, Good v α) : ∀ᶠ K : ℝ in atTop, Ready a b T α K := by
  obtain ⟨x,c⟩ := eventually_atTop.1 InitialCost.logarithmic
  filter_upwards [eventually_high a b T short] with K hi
  let v := max (max K (K^7)) (1000000001*x)
  have lb : K ≤ v := (le_max_left _ _).trans (le_max_left _ _)
  have large := hi.large.trans lb
  obtain ⟨G,g,S,D,u,h⟩ := exists_first (show ¬Good v α from fun H => bad ⟨v,H⟩)
  obtain ⟨stage,upper,sq⟩ := setup h large lo
  have init := h.lower.trans h.log
  have bound := lb.trans init
  obtain ⟨m,k,e,L,j,p⟩ := TerminalModel.parameters hi stage bound upper
  have q : 1000000001*x ≤ v := le_max_right _ _
  have xe : x ≤ (e:ℝ) := by linarith only [q,init,(InitialVolume.scale p).2]
  have model : Model S L j := InitialDetection.detect h (by linarith only [lo]) p
  have f := InitialVolume.fits p (c _ xe).1 (c _ xe).2
  have pos : 0 < e^10 := Nat.pow_pos (by have := p.high_e;omega)
  have s : Initial S D u v α (L^945000000) (e^10) (L^945000001) :=
    ⟨h,by linarith only [large],InitialVolume.small p h.mark model h.cost,
      InitialVolume.half p,InitialVolume.budget p,pos,InitialVolume.count p h.mark model h.cost,
      InitialVolume.room p,f⟩
  have y : K^7 ≤ v := (le_max_right _ _).trans (le_max_left _ _)
  exact stop p s est hi lo short bound (InitialVolume.log_bd p) upper sq
    (reserve hi.large (y.trans init) short upper)
end Growth.ReturnTestGroup
end
@[expose] public noncomputable section
namespace Growth.StrongModel
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel ReturnTestGroup
variable {F : Finset G}
theorem image_cost (h : Terminal S D m k e L j a b T H α)
    {Q : Type} [Group Q] [DecidableEq Q] (q : G →* Q) :
    log (S.image q).card ≤ L*log 2 := by
  have p := h.params
  have g : 0 < ((S.image q).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_image_of_mem _ h.mark.unit⟩)
  have v := (log_le_log g (Nat.cast_le.mpr card_image_le)).trans
    (InitialVolume.card p h.mark h.model)
  have c : 32*e^8 ≤ L := by have := p.num 8 (by decide);have := p.poly;omega
  have l : 32*↑(e^8:ℕ) ≤ (L:ℝ) := by exact_mod_cast c
  linarith only [v,l,mul_le_mul_of_nonneg_left InitialCost.half_log (Nat.cast_nonneg L)]

theorem back (h : Terminal S D m k e L j a b T H α)
    (sub : Y ⊆ F) (normal : (gen Y).Normal)
    (witness : ∃ x ∈ S^(L*L), x ∈ gen Y ∧ x ≠ 1)
    (f : Alphabet F)
    (room : F^(2*L^1000003970+1) ⊆ S^(D/2))
    (dense : log S.card ≤ log F.card + WideReturn.fee*H) :
    Returns S D L H := by
  obtain ⟨Z,z,eq,bound,cost⟩ := restart_section h.mark f sub room (by omega : D/2 ≤ D) dense
  have ny : gen Y ≠ ⊥ := by
    obtain ⟨x,_,hx,ne⟩ := witness
    intro e
    rw [e] at hx
    exact ne (Subgroup.mem_bot.mp hx)
  refine ⟨Y,Z,normal,?_,witness,?_,z,?_,bound,?_,?_,?_⟩
  · exact fun x hx => room (BGT.Walks.in_power f.unit (sub hx) (by omega))
  · intro Q g dec q _
    exact image_cost h q
  · rwa [eq]
  · linarith only [cost,h.mass_le]
  · rw [eq]
    exact fun _ => ny
  rw [eq]
  exact fun x => x
end Growth.StrongModel
end
@[expose] public noncomputable section
namespace Growth.StrongModel
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open TerminalModel ReturnTestGroup
variable {F : Finset G}
structure Strong (S : Finset G) (D m k e L j a b T : ℕ) (H α : ℝ) : Prop
    extends Terminal S D m k e L j a b T H α where
  cap : volume S D ≤ (log D)^(127/25:ℝ)
  stop : ¬Returns S D L H

theorem obstruction (h : Strong S D m k e L j a b T H α)
    (sub : Y ⊆ F) (normal : (gen Y).Normal)
    (witness : ∃ x ∈ S^(L*L), x ∈ gen Y ∧ x ≠ 1)
    (f : Alphabet F)
    (room : F^(2*L^1000003970+1) ⊆ S^(D/2)) :
    log F.card + WideReturn.fee*H < log S.card :=
  lt_of_not_ge fun e => h.stop (back h.toTerminal sub normal witness f room e)

def Large (a b T : ℕ) (α K : ℝ) : Prop :=
  ∃ (G : Type) (_inst : Group G) (S : Finset G) (D m k e L j : ℕ) (H : ℝ),
    K ≤ log D ∧ Strong S D m k e L j a b T H α

theorem examples {r : ℕ} (pilot : Growth.Uniform.Pilot r) (est : Estimate a b T)
    (lo : 4 ≤ α) (top : α ≤ 40000001/10^7) (bad : ¬∃ v, Good v α)
    (K : ℝ) : Large a b T α K := by
  have s := ReturnTestGroup.reduction est lo (by linarith only [top]) bad
  obtain ⟨x,p⟩ := eventually_atTop.1 (PilotScale.pick r)
  obtain ⟨M,u,high⟩ := (s.and (eventually_ge_atTop (max K x))).exists
  obtain ⟨G,g,S,D,m,k,e,L,j,H,large,h,stop⟩ := u
  obtain ⟨z,d,b,l,v⟩ := p _ ((le_max_right _ _).trans (high.trans large))
  exact ⟨G,g,S,D,m,k,e,L,j,H,(le_max_left _ _).trans (high.trans large),h,
    Simultaneous.total pilot top h d b l v,stop⟩
end Growth.StrongModel
end

/- Growth project. The small-displacement alternative for displaced centres.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ShiftedCell
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Spectral BGT.Walks
open Finset Filter Real Matrix
open scoped Classical Pointwise
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n D M d J : ℕ} {δ η C : ℝ} {W : Window P ι r}
    {Y : Finset G} {x y : G} {c : ι → ℝ}
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
-- Only the original vector has a support requirement.
theorem transfer (F : Wave.Source W C δ)
    (sub : Y ⊆ P.dom^(2*r)) (yp : 0 ≤ η)
    (tiny : ∀ y ∈ Y, len (W.jump (F.v+c) y) ≤ η)
    (cost : 2*len c + D*η < len F.v) :
    Y^D ⊆ P.dom^(2*r) := by
  have aux (j : ℕ) (hj : j ≤ D) {x : G} (hx : x ∈ Y^j) :
      x ∈ P.dom^(2*r) ∧ len (W.jump F.v x - c) ≤ len c + j*η := by
    induction j generalizing x with
    | zero =>
      rw [pow_zero,Finset.mem_one] at hx
      refine ⟨hx ▸ one_mem_pow W.unit,?_⟩
      simp [hx,Moves.jump,W.on_center F.supp]
    | succ j ih =>
      rw [pow_succ'] at hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
      obtain ⟨vn,vm⟩ := ih (by omega) hv
      have un := sub hu
      have eq : W.jump F.v (u*v) - c =
          W.jump (F.v+c) u + W.move u (W.jump F.v v - c) := by
        rw [W.jump_mul F.supp (pow_subset_pow_right W.unit (by omega) un)
          (pow_subset_pow_right W.unit (by omega) vn)]
        unfold Moves.jump Moves.move
        simp only [mulVec_add,mulVec_sub]
        abel
      have b : len (W.jump F.v (u*v) - c) ≤ len c + ((j+1:ℕ):ℝ)*η := by
        rw [eq]
        apply (len_add _ _).trans
        rw [W.move_len,Nat.cast_succ,add_mul,one_mul]
        linarith only [vm,tiny u hu]
      refine ⟨F.inside (mem_power_le W.unit un vn (by omega)) ?_,b⟩
      linarith only [cost,b,len_diff (W.jump F.v (u*v)) c,
        mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hj) yp]
  exact fun _ hx => (aux D le_rfl hx).1
end Growth.ShiftedCell
end
@[expose] public noncomputable section
namespace Growth.ShiftedCell
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Spectral BGT.Walks
open Finset Filter Real Matrix
open scoped Classical Pointwise
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n D M d J : ℕ} {δ η C : ℝ} {W : Window P ι r}
    {Y : Finset G} {x y : G} {c : ι → ℝ}
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
variable (V : Ratio.Frame W M d C δ)

def projected (a : V.Z.space) (x : G) := V.coord x + V.Z.compress x a

def actual (a : V.Z.space) (x : G) := V.O.b x + V.O.U x *ᵥ V.Z.out a

theorem shifted (a : V.Z.space) (x : G) :
    W.jump (V.F.v + V.Z.out a) x = actual V a x - V.Z.out a := by
  unfold actual Moves.jump Moves.move
  rw [mulVec_add]
  change V.O.U x *ᵥ V.F.v + V.O.U x *ᵥ V.Z.out a - _ =
    V.O.U x *ᵥ V.F.v - V.F.v + V.O.U x *ᵥ V.Z.out a - _
  abel

theorem subtract (a : V.Z.space) (hx : x ∈ P.dom^r) (hy : y ∈ P.dom^r) :
    V.O.U x *ᵥ W.jump (V.F.v + V.Z.out a) y = actual V a (x*y) - actual V a x := by
  have m := (V.Z.valid_of_fixed (V.Z.out_fixed a)).2 x hx y hy
  have b := V.O.add (V.O.pad hx (by omega)) (V.O.pad hy (by omega))
  rw [shifted]
  unfold actual
  rw [b,m,mulVec_sub,mulVec_add]
  abel

theorem height (a : V.Z.space) (hx : x ∈ P.dom) : ‖projected V a x‖ ≤ C + ‖a‖ :=
  (norm_add_le _ _).trans (add_le_add (V.coord_bound x hx)
    ((V.Z.compress x).le_of_opNorm_le (V.Z.compress_norm x) a |>.trans (by rw [one_mul])))

theorem compare (a : V.Z.space) (hx : x ∈ P.dom) :
    len (actual V a x - V.Z.out (projected V a x)) ≤
    ((M:ℝ)^24)⁻¹ + ((M:ℝ)^1600)⁻¹*‖a‖ := by
  have h := V.keep x hx
  rw [sub_mulVec,one_mulVec] at h
  have b : len (V.O.U x *ᵥ V.Z.out a - V.Z.out (V.Z.compress x a)) ≤
      ((M:ℝ)^1600)⁻¹*‖a‖ := by
    rw [V.Z.out_compress]
    simpa only [Nat.cast_one,one_mul,V.Z.out_len] using
      V.Z.leak W.pos (W.letter hx (le_refl 1)) (V.Z.out_fixed a)
  change len (V.O.b x + V.O.U x *ᵥ V.Z.out a -
    (V.Z.out (V.coord x) + V.Z.out (V.Z.compress x a))) ≤ _
  rw [add_sub_add_comm,V.coord_eq]
  exact (len_add _ _).trans (add_le_add h b)
end Growth.ShiftedCell
end
@[expose] public noncomputable section
namespace Growth.ShiftedCell
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Ratio BGT.Spectral BGT.Walks
open Finset Filter Real Matrix
open scoped Classical Pointwise
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    {P : Law G} {r n D M d J : ℕ} {δ η C : ℝ} {W : Window P ι r}
    {Y : Finset G} {x y : G} {c : ι → ℝ}
set_option maxHeartbeats 980000
set_option exponentiation.threshold 25000000
variable (V : Ratio.Frame W M d C δ)

theorem diff (a : V.Z.space) (hx : x ∈ P.dom) (hy : y ∈ P.dom)
    (close : ‖projected V a x-projected V a y‖ ≤ η) :
    len (W.jump (V.F.v + V.Z.out a) (x⁻¹*y)) ≤
      η+2*(((M:ℝ)^24)⁻¹+((M:ℝ)^1600)⁻¹*‖a‖) := by
  have p := V.room
  have q := V.big
  have hxy : x⁻¹*y ∈ P.dom^r := mem_power_le W.unit
    (W.letter (W.inv _ hx) (le_refl 1)) (W.letter hy (le_refl 1)) (by omega)
  have b : len (V.Z.out (projected V a x) - V.Z.out (projected V a y)) ≤ η := by
    rw [← V.Z.out_len] at close
    exact close
  rw [← V.O.isometry x,subtract V a (W.letter hx W.pos) hxy,mul_inv_cancel_left,len_comm]
  refine (len_chain _ (V.Z.out (projected V a x)) _).trans ((add_le_add (compare V a hx)
    (len_chain _ (V.Z.out (projected V a y)) _)).trans ?_)
  rw [len_comm (V.Z.out (projected V a y))]
  linarith only [compare V a hy,b]

theorem packing (a : V.Z.space) (p : 0 < η) (fits : 4*(C+‖a‖)+η ≤ 2^n*η) :
    ∃ X : Finset G, Alphabet X ∧ X ⊆ P.dom^2 ∧ P.dom.card ≤ 2^(n*d)*X.card ∧
      ∀ x ∈ X, len (W.jump (V.F.v + V.Z.out a) x) ≤
        η+2*(((M:ℝ)^24)⁻¹+((M:ℝ)^1600)⁻¹*‖a‖) := by
  obtain ⟨U,sub,ne,h,small⟩ := Ratio.cell P.dom ⟨1,W.unit⟩ (projected V a)
    p fits V.dim (fun _ hx => height V a hx)
  obtain ⟨s,inc,amt⟩ := differences V.alpha sub ne
  refine ⟨U⁻¹*U,s,inc,h.trans (Nat.mul_le_mul_left _ amt),?_⟩
  intro g hg
  obtain ⟨f,hf,b,hb,rfl⟩ := mem_mul.mp hg
  obtain ⟨u,hu,rfl⟩ := Finset.mem_inv.mp hf
  exact diff V a (sub hu) (sub hb) (small _ hu _ hb)

theorem inverse (a : V.Z.space) (hx : x ∈ P.dom^r) :
    len (W.jump (V.F.v + V.Z.out a) x⁻¹) =
      len (W.jump (V.F.v + V.Z.out a) x) := by
  have q : actual V a 1 = V.Z.out a := by
    unfold actual
    rw [V.O.zero,(V.Z.valid_of_fixed (V.Z.out_fixed a)).1,zero_add]
  rw [← V.O.isometry x,subtract V a hx (inv_power W.inv hx),mul_inv_cancel,q,
    len_comm,shifted]
end Growth.ShiftedCell
end
@[expose] public noncomputable section
namespace Growth.ShiftBudget
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open BGT.Walks BGT.Spectral Matrix StrongModel ShiftedCell
variable {h' : ℝ} {r : ℕ} {P : Law G}
    {W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997)}
    (p : Ratio.ExtendedParameters D m k e L j H)
    (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹))
set_option exponentiation.threshold 2000000000
include p

theorem net (le : u ≤ (L:ℝ)^100) :
    4*((L:ℝ)+u) + ((L:ℝ)^4002)⁻¹ ≤ 2^(e*4200)*((L:ℝ)^4002)⁻¹ := by
  have b : (2:ℝ)^e = L := by exact_mod_cast p.radix.symm
  have lp := p.posL
  have s := inv_le_one_of_one_le₀ (one_le_pow₀ p.one (n:=4002))
  rw [pow_mul,b,show 4200=198+4002 by decide,pow_add,mul_assoc,
    mul_inv_cancel₀ (by positivity),mul_one]
  have h := pow_le_pow_right₀ p.one (by decide : 101 ≤ 198)
  rw [pow_succ (L:ℝ) 100] at h
  linarith only [s,le,h,p.cast,le_self_pow₀ p.one (by decide : 100 ≠ 0),
    mul_le_mul_of_nonneg_left p.cast (pow_nonneg lp.le 100)]

theorem error (le : u ≤ (L:ℝ)^100) :
    ((L:ℝ)^4002)⁻¹ + 2*((((↑(L^200:ℕ):ℝ)^24)⁻¹) +
      (((↑(L^200:ℕ):ℝ)^1600)⁻¹)*u) ≤ ((L:ℝ)^4000)⁻¹ := by
  have lp := p.posL
  rw [Nat.cast_pow,← pow_mul,← pow_mul]
  have h : ((L:ℝ)^(200*24))⁻¹ ≤ ((L:ℝ)^4002)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2
      (pow_le_pow_right₀ p.one (by decide))
  have z : ((L:ℝ)^(200*1600))⁻¹*u ≤ ((L:ℝ)^4002)⁻¹ := by
    rw [mul_comm,← div_eq_mul_inv,← one_div,div_le_div_iff₀
      (by positivity) (by positivity),one_mul]
    apply (mul_le_mul_of_nonneg_right le (pow_nonneg lp.le _)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ p.one (by decide)
  have w : 5*((L:ℝ)^4002)⁻¹ ≤ ((L:ℝ)^4000)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show 4002=2+4000 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [p.cast]) (by positivity)
  linarith only [h,z,w]
end Growth.ShiftBudget
end
@[expose] public noncomputable section
namespace Growth.ShiftBudget
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open BGT.Walks BGT.Spectral Matrix StrongModel ShiftedCell
variable {h' : ℝ} {r : ℕ} {P : Law G}
    {W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997)}
    (p : Ratio.ExtendedParameters D m k e L j H)
    (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹))
set_option exponentiation.threshold 2000000000
include p

theorem debit : ((e*4200*(2*j+4):ℕ):ℝ)*log 2 ≤ WideReturn.fee*H := by
  have c₁ := p.dimension
  rw [p.logeq] at c₁
  unfold WideReturn.fee
  push_cast at c₁ ⊢
  linarith only [p.hp,c₁]

theorem shifted_cost (le : u ≤ (L:ℝ)^100) :
    2*(2*u+((↑(2*L^1000003970+1:ℕ):ℝ))*((L:ℝ)^4000)⁻¹)*((L:ℝ)^999999980)⁻¹ < 1 := by
  have lp := p.posL
  have a : (L:ℝ)^4000 * (L:ℝ)^100 ≤ (L:ℝ)^1000003970 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ p.one (by omega)
  have m := (mul_le_mul_of_nonneg_left le (pow_nonneg lp.le 4000)).trans a
  have x := one_le_pow₀ p.one (n := 1000003970)
  have b : 20 ≤ (L:ℝ)^10 := le_trans (b:=(L:ℝ)) (by linarith only [p.cast])
    (le_self_pow₀ p.one (by decide))
  have y := mul_le_mul_of_nonneg_left b (pow_nonneg lp.le 1000003970)
  push_cast
  rw [← div_eq_mul_inv,div_lt_one (by positivity)]
  apply (mul_lt_mul_iff_left₀ (show 0 < (L:ℝ)^4000 by positivity)).mp
  rw [mul_assoc,add_mul,mul_assoc (2*(L:ℝ)^1000003970+1),
    inv_mul_cancel₀ (by positivity),mul_one,← pow_add,
    show 999999980+4000=1000003970+10 by omega,pow_add]
  linarith only [m,x,y]
end Growth.ShiftBudget
end
@[expose] public noncomputable section
namespace Growth.ShiftBudget
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open BGT.Walks BGT.Spectral Matrix StrongModel ShiftedCell
variable {h' : ℝ} {r : ℕ} {P : Law G}
    {W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997)}
    (p : Ratio.ExtendedParameters D m k e L j H)
    (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹))
set_option exponentiation.threshold 2000000000
include p

theorem grid (o : Ratio.Overlap S r P) (a : V.Z.space) (le : ‖a‖ ≤ (L:ℝ)^100) :
    ∃ F : Finset G, Alphabet F ∧ F ⊆ P.dom^2 ∧
      log S.card ≤ log F.card + WideReturn.fee*H ∧
      ∀ x ∈ F, len (W.jump (V.F.v + V.Z.out a) x) ≤ ((L:ℝ)^4000)⁻¹ := by
  have lp := p.posL
  obtain ⟨F,f,sub,amt,tiny⟩ := ShiftedCell.packing V a (by positivity :
    0 < ((L:ℝ)^4002)⁻¹) (net p le)
  refine ⟨F,f,sub,?_,fun _ hx => (tiny _ hx).trans (error p le)⟩
  have s := (card_le_card o.sub).trans amt
  have pos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,o.letters.unit⟩)
  have fp : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,f.unit⟩)
  have h := log_le_log pos (Nat.cast_le.mpr s)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow] at h
  linarith only [h,debit p]

theorem contain (o : Ratio.Overlap S r P) (short : r ≤ L) (a : V.Z.space)
    (le : ‖a‖ ≤ (L:ℝ)^100) (sub : Y ⊆ P.dom^(2*L^999999997))
    (tiny : ∀ x ∈ Y, len (W.jump (V.F.v + V.Z.out a) x) ≤ ((L:ℝ)^4000)⁻¹) :
    Y^(2*L^1000003970+1) ⊆ S^(D/2) := by
  have lp := p.posL
  refine (ShiftedCell.transfer V.F sub (by positivity) tiny ?_).trans
    (Ratio.power_sub o (p.base_room short))
  rw [V.Z.out_len]
  by_contra! bad
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bad (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ ((L:ℝ)^999999980)⁻¹ by positivity)
  exact (shifted_cost p le).not_ge (V.F.norm_lower.trans m)
end Growth.ShiftBudget
end
@[expose] public noncomputable section
namespace Growth.ShortConjugate
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open BGT.Walks BGT.Spectral Matrix StrongModel ShiftedCell
variable {h' : ℝ} {r : ℕ} {P : Law G}
    {W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997)}
    (p : Ratio.ExtendedParameters D m k e L j H)
    (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹))
set_option exponentiation.threshold 2000000000
def sym (x : G) : Finset G := {1,x,x⁻¹}

theorem alpha (x : G) : Alphabet (sym x) := by
  refine ⟨by simp [sym],?_⟩
  intro y hy
  simp only [sym,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl <;> simp [sym]

theorem letters (s : Alphabet S) {x : G} (hx : x ∈ S^L) :
    sym x ⊆ S^L := by
  intro y hy
  simp only [sym,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact one_mem_pow s.unit
  · exact hx
  exact inv_power s.inv hx

include p

theorem range : 2*e^10+L ≤ L^2 := by
  have b : e^10 ≤ L := by have := p.poly;omega
  nlinarith only [p.big,b]

theorem total : (2*e^10+L)*e^10+L ≤ D := by
  have b : e^10 ≤ L := by have := p.poly;omega
  have mul := Nat.mul_le_mul (range p) b
  rw [← pow_succ,show 2+1=3 by decide] at mul
  have q : L^4 ≤ D := le_trans (Nat.pow_le_pow_right p.lp (by omega)) p.within
  have le : L ≤ L^3 := Nat.le_self_pow (by decide) L
  have t : 2*L^3 ≤ L^4 := by
    rw [show L^4=L*L^3 by ring]
    exact Nat.mul_le_mul_right _ (by have := p.big;omega)
  omega

theorem normal (s : Alphabet S) (top : gen S = ⊤) (model : Model S L j)
    (bound : mass S D ≤ H) {x : G} (hx : x ∈ S^L) :
    (gen (spin S (sym x) (e^10))).Normal := by
  have n := InitialVolume.count p s model bound
  have c := (card_le_card (pow_subset_pow_right s.unit (total p))).trans_lt n
  have k := Ratio.thick_normal s (letters s hx) (Subset.rfl : sym x ⊆ sym x)
    (c.trans_le (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,(alpha x).unit⟩)))
  exact Subgroup.normalizer_eq_top_iff.mp (top_unique (top.ge.trans k))

theorem sphere : L^2 ≤ L^999999997 :=
  Nat.pow_le_pow_right p.lp (by omega)
end Growth.ShortConjugate
end
@[expose] public noncomputable section
namespace Growth.ShortConjugate
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open BGT.Walks BGT.Spectral Matrix StrongModel ShiftedCell
variable {h' : ℝ} {r : ℕ} {P : Law G}
    {W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997)}
    (p : Ratio.ExtendedParameters D m k e L j H)
    (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹))
set_option exponentiation.threshold 2000000000
theorem spin_inside (p : Ratio.ExtendedParameters D m k e L j H)
    (s : Alphabet S) (o : Ratio.Overlap S r P) {x : G} (hx : x ∈ S^L) :
    spin S (sym x) (e^10) ⊆ P.dom^(L^999999997) :=
  (spin_sub s (letters s hx) _).trans ((pow_subset_pow_left o.sub).trans
    (pow_subset_pow_right (o.sub s.unit) ((range p).trans (sphere p))))

theorem spin_cost (p : Ratio.ExtendedParameters D m k e L j H)
    (s : Alphabet S) (o : Ratio.Overlap S r P) {x : G} (hx : x ∈ S^L)
    (z : V.Z.space)
    (bound : ∀ g ∈ S^(e^10),
      len (W.jump (V.F.v + V.Z.out z) (g*x*g⁻¹)) ≤ ((L:ℝ)^4000)⁻¹)
    (y : G) (hy : y ∈ spin S (sym x) (e^10)) :
    len (W.jump (V.F.v + V.Z.out z) y) ≤ ((L:ℝ)^4000)⁻¹ := by
  obtain ⟨g,hg,t,ht,rfl⟩ := mem_spin.mp hy
  simp only [sym,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · rw [mul_one,mul_inv_cancel,shifted,actual,V.O.zero,
      (V.Z.valid_of_fixed (V.Z.out_fixed z)).1,zero_add,sub_self,len_zero]
    positivity
  · exact bound g hg
  have inP : g*x*g⁻¹ ∈ P.dom^(L^999999997) :=
    spin_inside p s o hx (mem_spin.mpr ⟨g,hg,x,by simp [sym],rfl⟩)
  rw [show g*x⁻¹*g⁻¹=(g*x*g⁻¹)⁻¹ by group,ShiftedCell.inverse V z inP]
  exact bound g hg
end Growth.ShortConjugate
end
@[expose] public noncomputable section
namespace Growth.ShortConjugate
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 840000
set_option exponentiation.threshold 25000000
open BudgetRate DoubleMove PackingIndex PackingDecrease RestrictionBudget StoppingTime TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ} {X : Finset J}
    {τ : G →* MulAut J} {A t w i D m k e L j n a b T : ℕ} {H M N h u c β : ℝ}
open SmallRate MinimalVolume OuterMove
variable {v α K : ℝ} {Y : Finset G}
open BGT.Walks BGT.Spectral Matrix StrongModel ShiftedCell
variable {h' : ℝ} {r : ℕ} {P : Law G}
    {W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997)}
    (p : Ratio.ExtendedParameters D m k e L j H)
    (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹))
set_option exponentiation.threshold 2000000000
theorem separates (h : Strong S D m k e L j a b T H α)
    (o : Ratio.Overlap S r P) (short : r ≤ L)
    (z : V.Z.space) (le : ‖z‖ ≤ (L:ℝ)^100)
    {x : G} (hx : x ∈ S^L) (ne : x ≠ 1) :
    ∃ g ∈ S^(e^10), ((L:ℝ)^4000)⁻¹ <
      len (W.jump (V.F.v + V.Z.out z) (g*x*g⁻¹)) := by
  by_contra! bad
  have p := h.params
  obtain ⟨F,f,sub,cost,cheap⟩ := ShiftBudget.grid p V o z le
  let Y := spin S (sym x) (e^10)
  have normalY : (gen Y).Normal := normal p h.mark h.full h.model h.mass_le hx
  have hxy : x ∈ Y := spin_base h.mark (by simp [sym])
  have smallY : Y ⊆ P.dom^(L^999999997) := spin_inside p h.mark o hx
  have enough : 2 ≤ L^999999997 := ((by decide : 2 ≤ 100).trans p.big).trans
    (Nat.le_self_pow (by omega) L)
  have u : (F ∪ Y) ⊆ P.dom^(2*L^999999997) :=
    union_subset (sub.trans (pow_subset_pow_right W.unit (by omega)))
      (smallY.trans (pow_subset_pow_right W.unit (by omega)))
  have ty := spin_cost V p h.mark o hx z bad
  have inside := ShiftBudget.contain p V o short z le u
    (fun g hg => (mem_union.mp hg).elim (cheap g) (ty g))
  have witness : ∃ x ∈ S^(L*L), x ∈ gen Y ∧ x ≠ 1 :=
    ⟨x,pow_subset_pow_right h.mark.unit (Nat.le_mul_of_pos_right _ p.lp) hx,
      BGT.Gap.letter hxy,ne⟩
  have low := obstruction h subset_union_right normalY witness
    (Ratio.join_alpha f (spin_alpha h.mark (alpha x) _)) inside
  have inc : log F.card ≤ log (F ∪ Y).card :=
    log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,f.unit⟩))
      (Nat.cast_le.mpr (card_le_card subset_union_left))
  linarith only [low,inc,cost]
end Growth.ShortConjugate
end

/- Growth project. Short normal closures cannot commute.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ActiveLabels
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
open RestrictInner ShortNormal DoubleMove TerminalModel
set_option maxHeartbeats 945000
set_option exponentiation.threshold 2000000000
variable {G Γ : Type} [Group G] [Group Γ] {S Y : Finset G} {X : Finset Γ}
    {π : Γ →* G} {x y : Γ} {n t b u D L m k e j a c T : ℕ} {H α : ℝ}
def balls (X : Finset Γ) (n : ℕ) : Set Γ := ↑(X^n)

theorem words (h : Alphabet X) : Words (balls X) where
  one _ := one_mem_pow h.unit
  inv := fun a => BGT.Walks.inv_power h.inv a
  mul := fun p q => BGT.Walks.mem_power p q

theorem label (eq : X.image π = Y) (h : x ∈ balls X n) : π x ∈ Y^n := by
  rw [← eq,← image_pow]
  exact mem_image_of_mem _ h

theorem lift (eq : X.image π = Y) {y : gen Y}
    (h : y ∈ (generators Y)^n) :
    ∃ g ∈ balls X n, π g = y.val := by
  have z : y.val ∈ ((generators Y)^n).image (gen Y).subtype := mem_image_of_mem _ h
  rw [image_pow,ActionMarking.back] at z
  have l : (X^n).image π = Y^n := by rw [image_pow,eq]
  rw [← l] at z
  exact mem_image.mp z

theorem reduced {z : G} (h : z ∈ Y^n) :
    ∃ y : gen Y, y ∈ (generators Y)^n ∧ y.val = z := by
  have z' : z ∈ ((generators Y)^n).image (gen Y).subtype := by
    rw [image_pow,ActionMarking.back]
    exact h
  exact mem_image.mp z'

theorem reach (s : Alphabet S) (sub : Y ⊆ S^b) (l : b*n ≤ L) :
    (generators Y)^n ⊆ KernelChoice.letters S (gen Y) L := by
  have z : generators Y ⊆ KernelChoice.letters S (gen Y) b :=
    fun _ h => KernelChoice.mem.mpr (sub (mem_preimage.mp h))
  exact fun _ h => KernelChoice.mem.mpr
    (pow_subset_pow_right s.unit l (KernelChoice.mem.mp (KernelChoice.grow z n h)))
end Growth.ActiveLabels
end
@[expose] public noncomputable section
namespace Growth.ActiveLabels
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
open RestrictInner ShortNormal DoubleMove TerminalModel
set_option maxHeartbeats 945000
set_option exponentiation.threshold 2000000000
variable {G Γ : Type} [Group G] [Group Γ] {S Y : Finset G} {X : Finset Γ}
    {π : Γ →* G} {x y : Γ} {n t b u D L m k e j a c T : ℕ} {H α : ℝ}
theorem in_span (eq : X.image π = Y) (y : gen Y) (e : y.val = π x) (t : ℕ) :
    ∀ g ∈ gen (spin (generators Y) {y} t),
      (g:gen Y).val ∈ ShortNormal.span (balls X) π t x := by
  have sub : gen (spin (generators Y) {y} t) ≤
      (ShortNormal.span (balls X) π t x).comap (gen Y).subtype := by
    refine gen_le.mpr ?_
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_spin.mp hz
    rw [mem_singleton] at hb
    obtain ⟨p,hp,u⟩ := lift eq ha
    apply Subgroup.mem_comap.mpr
    apply Subgroup.subset_closure
    refine ⟨p,hp,?_⟩
    rw [turn,map_mul π,map_mul π,map_inv π,u,hb,← e]
    rfl
  exact fun _ h => sub h

theorem focused (s : Alphabet S) (h : Alphabet X) (eq : X.image π = Y)
    (sub : Y ⊆ S^b) (l : b*(2*t+n) ≤ L)
    (bound : (Y^((2*t+n)*t+n)).card < 2^t)
    (hx : x ∈ balls X n) (ne : π x ≠ 1) :
    ∃ Q : Finset (gen Y), Q ⊆ KernelChoice.letters S (gen Y) L ∧
      (gen Q).Normal ∧ gen Q ≠ ⊥ ∧
      ∀ g ∈ gen Q, (g:gen Y).val ∈ ShortNormal.span (balls X) π t x := by
  obtain ⟨z,hz,pz⟩ := reduced (label eq hx)
  have r : Alphabet Y := eq ▸ alpha_image π h
  have p := ActionMarking.alphabet r
  have v : {z} ⊆ (generators Y)^n := singleton_subset_iff.mpr hz
  have c : ((generators Y)^((2*t+n)*t+n)).card < 2^t*({z} : Finset (gen Y)).card := by
    rw [ActionMarking.size,card_singleton,mul_one]
    exact bound
  have norm := Ratio.thick_normal p v (Subset.rfl : ({z} : Finset (gen Y)) ⊆ {z}) c
  rw [full_gen] at norm
  refine ⟨spin (generators Y) {z} t,(spin_sub p v _).trans (reach s sub l),
    Subgroup.normalizer_eq_top_iff.mp (top_unique norm),?_,in_span eq z pz t⟩
  intro bad
  have h' : z ∈ gen (spin (generators Y) {z} t) :=
    BGT.Gap.letter (spin_base p (mem_singleton_self _))
  rw [bad,Subgroup.mem_bot] at h'
  exact ne (pz.symm.trans (congrArg Subtype.val h'))
end Growth.ActiveLabels
end
@[expose] public noncomputable section
namespace Growth.ActiveLabels
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise
open RestrictInner ShortNormal DoubleMove TerminalModel
set_option maxHeartbeats 945000
set_option exponentiation.threshold 2000000000
variable {G Γ : Type} [Group G] [Group Γ] {S Y : Finset G} {X : Finset Γ}
    {π : Γ →* G} {x y : Γ} {n t b u D L m k e j a c T : ℕ} {H α : ℝ}
theorem active_of_count (s : Alphabet S) (rigid : ¬Split S L)
    (h : Alphabet X) (eq : X.image π = Y) (normal : (gen Y).Normal)
    (sub : Y ⊆ S^b) (lb : b ≤ L) (l : b*(2*t+n) ≤ L)
    (bound : (Y^((2*t+n)*t+n)).card < 2^t) :
    Active (balls X) π n t := by
  intro x hx nx y hy ny w
  obtain ⟨P,p,r,z,a⟩ := focused s h eq sub l bound hx nx
  obtain ⟨Q,q,r',z',a'⟩ := focused s h eq sub l bound hy ny
  have f : gen (KernelChoice.letters S (gen Y) L) = ⊤ := by
    apply top_unique
    rw [← full_gen Y]
    apply gen_mono
    exact fun _ hy => KernelChoice.mem.mpr
      (pow_subset_pow_right s.unit lb (sub (mem_preimage.mp hy)))
  refine rigid ⟨gen Y,normal,P,Q,f,p,q,r,r',z,z',?_⟩
  intro u hu v hv
  have c := Subgroup.mem_centralizer_iff.mp (w (a u hu)) _ (a' v hv)
  exact Subtype.ext c.symm

theorem active (h : Terminal S D m k e L j a c T H α)
    (s : Alphabet X) (normal : (gen (X.image π)).Normal)
    (sub : X.image π ⊆ S^b) (lb : b ≤ L) (l : b*(2*e^10+n) ≤ L) :
    Active (balls X) π n (e^10) := by
  refine active_of_count h.mark h.rigid s rfl normal sub lb l ?_
  have p := h.params
  have z : b*n ≤ L := (Nat.mul_le_mul_left _ (Nat.le_add_left n _)).trans l
  have q : b*((2*e^10+n)*e^10+n) ≤ D := by
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ l) z).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _).trans
        (ShortConjugate.total p))
  have inc : (X.image π)^((2*e^10+n)*e^10+n) ⊆ S^D := by
    apply (pow_subset_pow_left sub).trans
    rw [← pow_mul]
    exact pow_subset_pow_right h.mark.unit q
  exact (card_le_card inc).trans_lt (InitialVolume.count p h.mark h.model h.mass_le)
end Growth.ActiveLabels
end
