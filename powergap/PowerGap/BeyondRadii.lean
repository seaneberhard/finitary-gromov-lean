/- Growth project. The word supply hypothesis at the chosen scales.
   Apache-2.0. -/
module
public import PowerGap.BeyondChoices

@[expose] public noncomputable section
namespace Growth.FrameSupply
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
theorem tail (b : 1 ≤ x) (j : k+n ≤ m) :
    x^k * (x^m)⁻¹ ≤ (x^n)⁻¹ := by
  have := zero_lt_one.trans_le b
  rw [mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ b j

theorem unit (c : Window) : 1 ≤ (short c:ℝ) := fo ..
theorem huge (c : Window) : (10:ℝ)^12 ≤ (short c:ℝ) :=
  FrameScales.tall c (by norm_num)

theorem long (c : Window) :
    ↑(short c^3:ℕ) * WordReplacement.cost (short c) ≤ (1:ℝ)/1000 := by
  have y := huge c
  rw [Nat.cast_pow,WordReplacement.cost,one_div]
  exact (tail (unit c) (by decide : 3+1 ≤ 8)).trans
    (inv_anti₀ (by norm_num) (by rw [pow_one];linarith only [y]))

theorem reset (h : Sized c) :
    QuietBrackets.rate (NumericalWindow.depth c.t) ≤ (W c^9000)⁻¹ := by
  have e := (NumericalWindow.steps h.high).2
  rw [←h.base] at e
  refine e.trans (inv_anti₀ (pow_pos (fp ..) _) ?_)
  apply le_trans _ ((pow_one _).symm.le.trans (c.mono (by decide : 1 ≤ 100)))
  exact FrameScales.last h (by norm_num) (by norm_num) (by decide)

theorem initial (c : Window) :
    chk (short c) (WordReplacement.cost (short c))+
      2*(↑(short c^4:ℕ)*WordReplacement.cost (short c)) ≤ 15*(short c:ℝ)⁻¹ := by
  have a := tail (unit c) (by decide : 3+1 ≤ 8)
  have b := tail (unit c) (by decide : 4+1 ≤ 8)
  rw [pow_one] at a b
  rw [chk,WordReplacement.cost,Nat.cast_pow,Nat.cast_pow]
  linarith only [a,b]

theorem safe (c : Window) : chk (short c) (WordReplacement.cost (short c)) ≤ 1/16 := by
  have y := huge c
  have a : 0 ≤ 2*(↑(short c^4:ℕ)*WordReplacement.cost (short c)) := by unfold WordReplacement.cost;positivity
  apply le_trans ((le_add_of_nonneg_right a).trans (initial c))
  rw [mul_inv_le_iff₀ (by linarith only [y])]
  linarith only [y]
end Growth.FrameSupply
end
@[expose] public noncomputable section
namespace Growth.FrameSupply
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
theorem short_le (c : Window) : (short c:ℝ)^4 ≤ W c :=
  fixed c (by norm_num) (by norm_num) _ (by decide)

theorem light (h : Sized c) :
    chk (short c) (SplitMultiplicity.price (plan h) (stages c)) +
      2*(↑(short c^4:ℕ)*(SplitMultiplicity.price (plan h) (stages c))) ≤ (L₀ c^12)⁻¹ := by
  have p := (FrameScales.price h).trans (between c).1
  apply le_trans _ ((initial c).trans ?_)
  · rw [chk,chk]
    gcongr
  have m := fp c 500000
  have r := fp c 920000
  rw [mul_inv_le_iff₀ r,inv_mul_eq_div,le_div_iff₀ (pow_pos m _)]
  have w : 15 ≤ L₀ c := by linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 500000)]
  refine (mul_le_mul_of_nonneg_right w (pow_nonneg m.le _)).trans ?_
  rw [←pow_succ']
  exact fixed c (by norm_num) (by norm_num) _ (by decide)

theorem finish (h : Sized c) :
    QuietBrackets.rate (NumericalWindow.depth c.t) + 12*(↑(short c^3:ℕ)*(W c^9000)⁻¹) +
      2*(↑(short c^4:ℕ)*(W c^9000)⁻¹) ≤ (W c^1000)⁻¹ := by
  have w : 1 ≤ W c := fo ..
  have j : 15 ≤ W c := by linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 985000)]
  have p : 0 < W c := fp ..
  have v : ↑(short c^3:ℕ) ≤ W c := by
    rw [Nat.cast_pow]
    exact fixed c (by norm_num) (by norm_num) _ (by decide)
  have r : ↑(short c^4:ℕ) ≤ W c := by rw [Nat.cast_pow];exact short_le c
  have e : 0 ≤ (W c^9000)⁻¹ := by positivity
  have b : 15*W c*(W c^9000)⁻¹ ≤ (W c^1000)⁻¹ :=
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right j p.le).trans_eq
      (pow_two _).symm) e).trans (tail w (by decide))
  apply le_trans _ b
  linarith only [reset h,mul_le_mul_of_nonneg_right v e,mul_le_mul_of_nonneg_right r e,
    mul_le_mul_of_nonneg_right w e]
end Growth.FrameSupply
end
@[expose] public noncomputable section
namespace Growth.FrameSupply
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
theorem stay (c : Window) : (W c^9000)⁻¹ ≤ WordReplacement.cost (short c) := by
  have w : 1 ≤ W c := fo ..
  exact (inv_anti₀ (pow_pos (fp ..) _) (pow_le_pow_right₀ w
    (by decide : 999 ≤ 9000))).trans (between c).1

theorem count_rank (h : Sized c) :
    102*((plan h).r:ℝ) ≤ scale c.t 2750000 := by
  apply le_trans _ (NumericalWindow.more h.high (by norm_num : (102:ℝ) ≤ 10^90)
    (by norm_num : (2740001:ℝ)+1 ≤ 2750000))
  exact mul_le_mul_of_nonneg_left (ps h (by norm_num) (by norm_num)) (by norm_num)

theorem enough (h : Sized c) (d : Ground c S D L R σ U U) (s : Check c R σ U)
    (u : x₀ ∈ R^(c.z^80)) (v : σ x₀ ≠ 1)
    (t : i + moves c.t ≤ j) :
    Supply (plan h) (ball R x₀ j) (ball R x₀ (moves c.t)) (R^i) U σ
      (short c) (NumericalWindow.depth c.t) (moves c.t) (stages c) (count c) (L₀ c) (W c) := by
  have ls := local_set d u v le_rfl
    (c.moves_le.trans (c.small.trans (c.base.trans (c.pads (by decide : 0 < 80)))))
  have a := WordScales.pos c.t 920000
  have br := d.bracket ls (pow_pos a 3) ((Nat.pow_le_pow_left
    (below h (by norm_num : (920000:ℝ) ≤ 999600)) 3).trans (c.up (by decide)))
  have p : c.p ≤ short c := by
    rw [h.small]
    exact WordScales.order c.time (by norm_num)
  have q := (FrameScales.price h).trans (between c).1
  refine ⟨a,letters d.first,letters d.first,
    fun _ e _ b => shifted d.first e t b,?_,br,c.moves_le.trans
      (p.trans (Nat.le_self_pow (by decide) _)),repeated h,long c,safe c,?_,
    q.trans (between c).2,q,stay c,light h,finish h,FrameScales.rounds h⟩
  · obtain ⟨x,m,l,g⟩ := s _ ls 920000 2750000 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨x,m,l,fun _ y => g _ (y.trans (count_rank h))⟩
  refine (reset h).trans (inv_anti₀ (fp ..) ?_)
  exact ((le_self_pow₀ (unit c) (by decide : 4 ≠ 0)).trans (short_le c)).trans
    (le_self_pow₀ (fo ..) (by decide))
end Growth.FrameSupply
end


/- Growth project. Counting labels for repeated frame improvement.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FrameBank
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
abbrev space (c : Window) := scale c.t 20000000

theorem gap (h : Sized c) (p : a+1 ≤ b) : scale c.t a < scale c.t b := by
  have z := NumericalWindow.more h.high (by norm_num : (2:ℝ) ≤ 10^90) p
  linarith only [z,scale_pos c.t a]

theorem costs (h : Sized c) (u : (d:ℝ) ≤ scale c.t 3000001) :
    count c*(4*copies c*d) ≤ loss c*(plan h).r := by
  have w : (count c:ℝ) ≤ scale c.t 486001 := ps h (by norm_num) (by norm_num)
  have r : 4*(copies c:ℝ) ≤ scale c.t 1370002 :=
    (mul_le_mul_of_nonneg_left (ps h (by norm_num : (0:ℝ) ≤ 1370000)
      (by norm_num : (1370000:ℝ)+1 ≤ 1370001)) (by norm_num : (0:ℝ) ≤ 4)).trans
        (NumericalWindow.more h.high (by norm_num) (by norm_num))
  have z := mul_le_mul r u (Nat.cast_nonneg _)
    (scale_pos ..).le
  have i := mul_le_mul w z (by positivity) (scale_pos ..).le
  have k := mul_le_mul (low c 2200000) (low c 2740000)
    (scale_pos ..).le (Nat.cast_nonneg _)
  rw [←scale_add,←scale_add] at i
  rw [←scale_add] at k
  change count c*(4*copies c*d) ≤ loss c*part c
  exact_mod_cast i.trans ((gap h (by norm_num :
    (486001:ℝ)+(1370002+3000001)+1 ≤ 2200000+2740000)).le.trans k)

theorem low_rank (h : Sized c) (u : (d:ℝ) ≤ scale c.t 3000001) :
    d < (stages c+1)*(plan h).r := by
  have k := mul_le_mul (low c 270000) (low c 2740000)
    (scale_pos ..).le (Nat.cast_nonneg _)
  rw [←scale_add] at k
  have y := u.trans_lt ((gap h (by norm_num : (3000001:ℝ)+1 ≤ 270000+2740000)).trans_le k)
  exact (show d < stages c*part c by exact_mod_cast y).trans_le
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem high_rank (h : Sized c) (u : log n ≤ scale c.t 5080000) :
    log n < (1000*log (W c^100))*(((copies c+1)*(plan h).r:ℕ):ℝ) := by
  have e : scale c.t 985000 ≤ 1000*log (W c^100) := by
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith only [NumericalWindow.log_count c.t 985000,scale_pos c.t 985000]
  have k := mul_le_mul (low c 1370000) (low c 2740000)
    (scale_pos ..).le (Nat.cast_nonneg _)
  rw [←scale_add] at k
  have y := mul_le_mul e k (scale_pos ..).le ((scale_pos ..).le.trans e)
  rw [←scale_add] at y
  have r := u.trans_lt ((gap h (by norm_num : (5080000:ℝ)+1 ≤ 985000+(1370000+2740000))).trans_le y)
  refine r.trans_le (mul_le_mul_of_nonneg_left ?_ ((scale_pos ..).le.trans e))
  exact_mod_cast (Nat.mul_le_mul_right (part c) (Nat.le_succ (copies c)))
end Growth.FrameBank
end
@[expose] public noncomputable section
namespace Growth.FrameBank
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
theorem limits (h : Sized c) (d : Ground c S D L R σ U U) (y : 0 < finrank ℝ E) :
    Limits (plan h) (finrank ℝ E) (stages c) (copies c)
      (L₀ c) (W c) (S^D).card := by
  refine ⟨?_,Nat.cast_le.mpr (WordScales.order c.time (by norm_num)),
    rfl,?_,y,?_,low_rank h d.dim,high_rank h d.marking.volume,?_⟩
  · linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 500000)]
  · exact Nat.cast_pow ..
  · exact d.dim.trans (WordScales.bound c.time (by norm_num) (by norm_num))
  exact (ps h (by norm_num) le_rfl).trans (WordScales.bound c.time (by norm_num) (by norm_num))

theorem fee (h : Sized c) (u : (d:ℝ) ≤ scale c.t 3000001) :
    2*((d:ℝ)^4+(d:ℝ)^2+1) ≤ space c := by
  have y := pow_le_pow_left₀ (Nat.cast_nonneg _) u 4
  have z := pow_le_pow_left₀ (Nat.cast_nonneg _) u 2
  rw [scale_mul,Nat.cast_ofNat] at y z
  unfold space
  linarith only [y,z,NumericalWindow.more h.high (by norm_num : (6:ℝ) ≤ 10^90)
      (by norm_num : (3000001:ℝ)*4+1 ≤ 20000000),
    NumericalWindow.more h.high (by norm_num : (6:ℝ) ≤ 10^90)
      (by norm_num : (3000001:ℝ)*2+1 ≤ 20000000),
    NumericalWindow.large h.high (by norm_num : (1:ℝ) ≤ 20000000)]

theorem length (h : Sized c) : FramePrice.long (W c) ≤ c.z := by
  apply Nat.ceil_le.mpr
  rw [←pow_mul]
  exact FrameScales.last h (by norm_num) (by norm_num) (by decide)

theorem tiny (h : Sized c) (q : ((c.z:ℝ)^100)⁻¹ ≤ ρ) (v : c.z^400 ≤ L) :
    ((L:ℝ)^319997)⁻¹ ≤ precise (W c) ρ := by
  have w := fp c 985000
  have a := c.pos
  have k := FrameScales.last h (by norm_num : (0:ℝ) ≤ 985000)
    (by norm_num : (985000:ℝ)+1 ≤ 999600) (by decide : 10010000 ≤ 100000000000)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right q (inv_nonneg.mpr (pow_nonneg w.le _)))
  rw [←mul_inv]
  apply inv_anti₀ (by positivity)
  apply (mul_le_mul_of_nonneg_left k (pow_nonneg a.le 100)).trans
  rw [←pow_succ]
  have r : (c.z:ℝ)^400 ≤ L := by exact_mod_cast v
  exact ((c.mono (by decide)).trans r).trans (le_self_pow₀
    ((one_le_pow₀ (show (1:ℝ) ≤ c.z by linarith only [c.cast])).trans r) (by decide))
end Growth.FrameBank
end
@[expose] public noncomputable section
namespace Growth.FrameBank
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
theorem large (d : Ground c S D L R σ U U) :
    scale c.t 2999900 < (finrank ℝ E:ℝ) := by
  by_contra! e
  obtain ⟨x,t,z,k⟩ := d.test _ (whole d)
  have y : Stays U (⊤ : Submodule ℝ E).starProjection R ((c.m:ℝ)^8)⁻¹ := by
    intro g _
    rw [Submodule.starProjection_top,show ContinuousLinearMap.id ℝ E = 1 from rfl,commError,one_mul,mul_one,sub_self,norm_zero]
    positivity
  have v := k _ (by simpa only [finrank_top] using e) y
  rw [Submodule.starProjection_top,show ContinuousLinearMap.id ℝ E = 1 from rfl,mul_one] at v
  apply z
  refine d.detect x (d.first.pad t ((Nat.pow_le_pow_left c.middle 2).trans
    (c.up (by decide)))) (v.trans ?_)
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  exact_mod_cast (show 200 ≤ c.m by have := c.big;have := c.lower;omega)

theorem nonzero (d : Ground c S D L R σ U U) : 0 < finrank ℝ E :=
  Nat.cast_pos.mp ((scale_pos ..).trans (large d))

theorem bank (h : Sized c) (d : Ground c S D L R σ U U)
    (a : ProjectionPrices.Action c S L R σ U) (z : c.z^400 ≤ L)
    (b : Alphabet F) (s₀ : F ⊆ R^(c.z^100))
    (q : ((c.z:ℝ)^100)⁻¹ ≤ ρ) (p : ρ*W c^3002000 ≤ 1) :
    Bank F U σ (S^D) (space c) (W c) ρ := by
  have o := c.pos
  have t : F^(FramePrice.long (W c)) ⊆ R^L := by
    apply (pow_subset_pow_left s₀).trans
    rw [←pow_mul]
    apply pow_subset_pow_right a.alpha.unit
    apply le_trans _ z
    apply (Nat.mul_le_mul_left _ (length h)).trans
    rw [←pow_succ]
    exact c.up (by decide)
  refine ⟨b,?_,?_,one_scale (NumericalWindow.positive c.time).le (by norm_num),
    lt_of_lt_of_le (by positivity) q,p,fee h d.dim,?_,
    fun x hx y hy e => (a.same x (t hx) y (t hy) e).trans (tiny h q z)⟩
  · linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 985000)]
  · rw [space,scale_mul]
    exact WordScales.bound c.time (by norm_num) (by norm_num)
  intro x hx
  apply pow_subset_pow_right d.marking.alphabet.unit d.marking.inside
  rw [←a.image,←image_pow]
  exact Finset.mem_image_of_mem _ (t hx)
end Growth.FrameBank
end

/- Growth project. Realizing every layer of the frame trial.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MarkedLayer
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
abbrev lengthCost (c : Window) := (short c^4)^(turns c)
abbrev radiusCost (c : Window) := turns c * moves c.t
abbrev stop (c : Window) := ((c.z:ℝ)^100)⁻¹
abbrev precision (c : Window) := (f c 988000)⁻¹
abbrev toll (c : Window) := (f c 987000)⁻¹
abbrev factor (c : Window) := (W c^180)⁻¹

theorem rp (h : Sized c) :
    radiusCost c ≤ fast c 1000 := by
  have p : (turns c:ℝ) ≤ scale c.t 15101 := ps h (by norm_num) (by norm_num)
  have v := mul_le_mul p (moves_size c.time) (Nat.cast_nonneg _) (scale_pos ..).le
  rw [←scale_add] at v
  exact_mod_cast v.trans (WordScales.bound c.time (by norm_num : (2:ℝ) ≤ 1000)
    (by norm_num))

theorem lp (h : Sized c) : lengthCost c ≤ fast c 936000 := by
  have u : ((4*turns c:ℕ):ℝ) ≤ scale c.t 15102 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (ps h (by norm_num) le_rfl)
      (by norm_num : (0:ℝ) ≤ 4)).trans (NumericalWindow.more h.high (by norm_num) (by norm_num))
  rw [lengthCost,←pow_mul]
  exact_mod_cast run h (by norm_num : (0:ℝ) ≤ 920000) u
    (by norm_num : (920000:ℝ)+15102+1 ≤ 936000)

theorem fast_enough (h : Sized c) : factor c^turns c ≤ stop c := by
  have g := c.pos
  have w := fp c 985000
  rw [factor,stop,inv_pow,←pow_mul]
  apply inv_anti₀ (by positivity)
  rw [←Real.log_le_log_iff (pow_pos g _) (pow_pos w _),Real.log_pow,Real.log_pow,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,mul_assoc]
  have b := mul_le_mul (low c 15100) (NumericalWindow.log_count c.t 985000)
    (scale_pos ..).le (Nat.cast_nonneg _)
  rw [←scale_add] at b
  have t := (FrameBank.gap h (by norm_num : (1000000:ℝ)+1 ≤ 15100+985000)).le.trans b
  linarith only [t,h.log_z.2,scale_pos c.t 1000000]

theorem budget (h : Sized c) : turns c * toll c ≤ 1/4 := by
  have p := fp c 987000
  rw [toll,mul_inv_le_iff₀ p,one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num),mul_comm]
  have t : (turns c:ℝ) ≤ scale c.t 15101 := ps h (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 4)).trans
    ((NumericalWindow.more h.high (by norm_num) le_rfl).trans
      (WordScales.bound c.time (by norm_num) (by norm_num)))
end Growth.MarkedLayer
end
@[expose] public noncomputable section
namespace Growth.MarkedLayer
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
theorem start (c : Window) {y : ℝ} (p : y ≤ precision c) :
    y*W c^3002000 ≤ toll c := by
  have w := fp c 985000
  have l := fp c 987000
  have z := fp c 988000
  apply (mul_le_mul_of_nonneg_right p (pow_nonneg w.le _)).trans
  rw [precision,toll,inv_mul_le_iff₀ z,←div_eq_mul_inv,le_div_iff₀ l]
  have t : W c^3002000 ≤ f c 987000 := fixed c (by norm_num) (by norm_num) _ (by decide)
  exact (mul_le_mul_of_nonneg_right t l.le).trans
    (by rw [←pow_two]; exact fixed c (by norm_num) (by norm_num) _ (by decide))

theorem inside (h : Sized c) (l : Alphabet R) (u : y₀ ∈ R^(c.z^20))
    (q : x₀ ∈ FrameIteration.Depth R y₀ (moves c.t) (short c^4) i)
    (p : i ≤ turns c) : x₀ ∈ R^(c.z^80) := by
  have a : i*moves c.t ≤ c.z := (Nat.mul_le_mul_right _ p).trans
    ((rp h).trans (below h (by norm_num)))
  have b : (short c^4)^i ≤ c.z := (Nat.pow_le_pow_right
    (pow_pos (WordScales.pos ..) _) p).trans ((lp h).trans (below h (by norm_num)))
  have y : c.z^20+2*(i*moves c.t) ≤ c.z^21 := by
    have g := c.top
    have t := (c.pads (by decide : 0 < 20))
    have m := c.add (j:=20) (by omega : 3 ≤ c.z)
    change 3*c.z^20 ≤ c.z^21 at m
    omega
  have t := pow_subset_pow_left (QuietBrackets.inside l u y) q
  rw [←pow_mul] at t
  apply l.pad t
  apply (Nat.mul_le_mul_left _ b).trans
  rw [←pow_succ]
  exact c.up (by decide)

theorem range (h : Sized c) (p : T ≤ c.z^20) :
    T+(turns c-i)*moves c.t ≤ c.z^80 := by
  have b : (turns c-i)*moves c.t ≤ c.z := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
    ((rp h).trans (below h (by norm_num)))
  have g := c.top
  have t := (c.pads (by decide : 0 < 20))
  have m := (c.add (j:=20) (by omega : 2 ≤ c.z)).trans (c.up (by decide : 21 ≤ 80))
  omega
end Growth.MarkedLayer
end
@[expose] public noncomputable section
namespace Growth.MarkedLayer
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
structure Source (c : Window) (S : Finset G) (D L : ℕ)
    (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E) : Prop where
  sized : Sized c
  ground : Ground c S D L R σ U U
  action : ProjectionPrices.Action c S L R σ U
  room : c.z^400 ≤ L
  tests : Check c R σ U

theorem layer (s : Source c S D L R σ U)
    (u : y₀ ∈ R^(c.z^20)) (e : σ y₀ ≠ 1) (v : T ≤ c.z^20)
    (p : 0 ≤ η) (r : η ≤ precision c) :
    FrameIteration.Plan R σ U y₀ (moves c.t) (short c^4) (turns c) (loss c) T
      η (stop c) (toll c) (factor c) := by
  have h := s.sized
  have d := s.ground
  have p₀ : 0 < W c := fp ..
  have q₀ : 1 ≤ W c := fo ..
  have z₀ : 0 < stop c := inv_pos.mpr (pow_pos c.pos _)
  have u₀ : toll c ≤ 1 := inv_le_one_of_one_le₀ (fo ..)
  refine ⟨d.first,e,pow_pos (WordScales.pos ..) _,⟨inv_nonneg.mpr (pow_nonneg p₀.le _),
    inv_le_one_of_one_le₀ (one_le_pow₀ q₀)⟩,(inv_pos.mpr (fp ..)).le,p,z₀.le,?_,budget h,?_⟩
  · exact (mul_le_of_le_one_left (by unfold factor;positivity)
      (r.trans (inv_le_one_of_one_le₀ (fo ..)))).trans (fast_enough h)
  intro i b x m g B A ε ρ a q t w
  have y := inside h d.first u m b.le
  have z := start c (t.trans r)
  have k : T+(turns c-(i+1))*moves c.t + moves c.t ≤
      T+(turns c-i)*moves c.t := by
    rw [show turns c-i=turns c-(i+1)+1 by omega,add_mul,one_mul,add_assoc]
  have j := FrameSupply.enough h d s.tests y g k
  have l := local_set d y g (le_trans (Nat.le_add_left ..) k)
    (range h v)
  have x := bank h d s.action s.room l.alpha l.size q.le (z.trans u₀)
  exact FrameIteration.turn x (limits h d (nonzero d)) j
    ((by decide : 8 ≤ 1000000000000).trans
      (WordScales.huge c.time (by norm_num))) (FrameSupply.short_le c) w a
        (costs h d.dim) z
end Growth.MarkedLayer
end

/- Growth project. Intermediate pieces in the marked representation.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MarkedTrial
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
abbrev scans (c : Window) := poly c 540000
abbrev increase (c : Window) := poly c 2470000
abbrev moved (c : Window) := (f c 988200)⁻¹
abbrev accuracy (c : Window) (i : ℕ) := precision c * ((16:ℝ)^i)⁻¹
abbrev radius (Q i : ℕ) := Q*8^i
abbrev minR (c : Window) := fast c 999940
abbrev maxR (c : Window) := fast c 999960

theorem within (h : Sized c) (p : a ≤ 999980) : fast c a ≤ c.z :=
  (WordScales.order c.time p).trans (h.wide ▸ c.middle)

theorem four (h : Sized c) (p : T ≤ maxR c) : 4*T ≤ c.z^20 := by
  have t := c.top
  have j := within h (by norm_num : (999960:ℝ) ≤ 999980)
  have a := (c.add (j:=1) (by omega : 4 ≤ c.z)).trans (c.up (by decide : 2 ≤ 20))
  rw [pow_one] at a
  exact (Nat.mul_le_mul_left 4 (p.trans j)).trans a

theorem pressure (h : Sized c) :
    scale c.t 3000001 < (((scans c)*(increase c):ℕ):ℝ) := by
  rw [Nat.cast_mul]
  have v := gap h (by norm_num : (3000001:ℝ)+1 ≤ 540000+2470000)
  rw [scale_add] at v
  exact v.trans_le (mul_le_mul (low c _) (low c _) (scale_pos ..).le (Nat.cast_nonneg _))

theorem charge (h : Sized c) :
    (((turns c*loss c+increase c):ℕ):ℝ) ≤ scale c.t 2500000 := by
  rw [Nat.cast_add,Nat.cast_mul]
  have p : (turns c:ℝ) ≤ scale c.t 15101 := ps h (by norm_num) (by norm_num)
  have q : (loss c:ℝ) ≤ scale c.t 2200001 := ps h (by norm_num) (by norm_num)
  have r : (increase c:ℝ) ≤ scale c.t 2470001 := ps h (by norm_num) (by norm_num)
  have y := mul_le_mul p q (Nat.cast_nonneg _) (scale_pos ..).le
  rw [←scale_add] at y
  linarith only [r,y,NumericalWindow.more h.high (by norm_num : (2:ℝ) ≤ 10^90)
    (by norm_num : (15101:ℝ)+2200001+1 ≤ 2500000),
    NumericalWindow.more h.high (by norm_num : (2:ℝ) ≤ 10^90)
    (by norm_num : (2470001:ℝ)+1 ≤ 2500000)]
end Growth.MarkedTrial
end
@[expose] public noncomputable section
namespace Growth.MarkedTrial
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
theorem errors (c : Window) (i : ℕ) :
    0 ≤ accuracy c i ∧ accuracy c i ≤ precision c := by
  have p := fp c 988000
  have v : 0 ≤ precision c := (inv_pos.mpr p).le
  exact ⟨mul_nonneg v (by positivity),
    mul_le_of_le_one_right v (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))⟩

theorem margin (h : Sized c) (e : i < scans c) :
    2*accuracy c (i+1) + 3*moved c ≤ accuracy c i := by
  have z : (i:ℝ) ≤ scale c.t 540001 :=
    (Nat.cast_le.mpr e.le).trans (ps h (by norm_num) (by norm_num))
  have t : 16 ≤ f c 1000 := by linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 1000)]
  have y : (16:ℝ)^i ≤ f c 988000 := (pow_le_pow_left₀ (by norm_num) t i).trans
    (run h (by norm_num) z (by norm_num))
  have u := fp c 988000
  have v := fp c 988200
  have a : 4*moved c ≤ accuracy c i := by
    rw [moved,accuracy,MarkedLayer.precision,←mul_inv,mul_inv_le_iff₀ v,inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    have q : 4 ≤ f c 988000 := by linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 988000)]
    apply (mul_le_mul q (mul_le_mul_of_nonneg_left y u.le) (by positivity) u.le).trans
    rw [←pow_two,←pow_succ']
    exact fixed c (by norm_num) (by norm_num) _ (by decide)
  have b : accuracy c (i+1) = accuracy c i/16 := by
    rw [accuracy,accuracy,pow_succ,mul_inv]
    ring
  linarith only [a,b,(errors c i).1]

theorem le_radius (u : minR c ≤ Q) : minR c ≤ radius Q i :=
  u.trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem spaced (h : Sized c) (u : minR c ≤ Q) :
    4*radius Q i+turns c*moves c.t ≤ radius Q (i+1) := by
  have e := (rp h).trans ((WordScales.order c.time
    (by norm_num : (1000:ℝ) ≤ 999940)).trans (le_radius (i:=i) u))
  change turns c*moves c.t ≤ radius Q i at e
  rw [show radius Q (i+1) = radius Q i*8 by rw [radius,radius,pow_succ,mul_assoc]]
  omega
end Growth.MarkedTrial
end
@[expose] public noncomputable section
namespace Growth.MarkedTrial
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
abbrev slack (c : Window) := (f c 999800)⁻¹
abbrev small (c : Window) := scale c.t 2500000
abbrev big (c : Window) := scale c.t 2980000

structure Middle (c : Window) (R : Finset Γ) (U : Γ →* Rot E) (x : Γ)
    (T : ℕ) (H : Submodule ℝ E) : Prop where
  low : small c ≤ finrank ℝ H
  high : (finrank ℝ H:ℝ) ≤ big c
  stays : Stays U H.starProjection (ball R x T) (slack c)

structure Ready (c : Window) (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E) (x : Γ)
    (T : ℕ) (H : Submodule ℝ E) : Prop where
  short : x ∈ R^(c.z^80)
  live : σ x ≠ 1
  lower : minR c ≤ T
  upper : T ≤ maxR c
  fixes : FrameSpace.Quiet (ball R x (4*T)) U H (2*stop c)
  avoids : ∀ J ≤ Hᗮ, ¬Middle c R U x (2*T) J

theorem choose (s : Source c S D L R σ U)
    (u : y₀ ∈ R^(c.z^20)) (e : σ y₀ ≠ 1)
    (l : minR c ≤ Q) (r : radius Q (scans c) ≤ maxR c) :
    ∃ T, Q ≤ T ∧ T ≤ radius Q (scans c) ∧
      ∃ x ∈ FrameIteration.Depth R y₀ (moves c.t) (short c^4) (turns c), σ x ≠ 1 ∧
        ((∃ H, Ready c R σ U x T H) ∨
        (∃ J : Submodule ℝ E, Middle c R U x (2*T) J ∧
          Obstruction R U y₀ T J (moved c))) := by
  have h := s.sized
  let Bad (x : Γ) (i : ℕ) (J : Submodule ℝ E) := Middle c R U x (i/2) J
  have mon (i) (p : i ≤ scans c) : radius Q i ≤ radius Q (scans c) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) p)
  have t : Trial R σ U y₀ (moves c.t) (short c^4) (turns c) (loss c) (scans c)
      (increase c) (radius Q) (accuracy c) (stop c) (toll c) (factor c) (moved c) Bad := by
    refine ⟨?_,(inv_pos.mpr (fp ..)).le,fun _ => margin h,fun _ _ => spaced h l,?_,?_⟩
    · exact_mod_cast s.ground.dim.trans_lt (pressure h)
    · intro x i J j
      exact_mod_cast (charge h).trans j.low
    intro i p
    exact layer s u e (four h ((mon i p.le).trans r)) (errors c _).1 (errors c _).2
  obtain ⟨i,p,x,m,n,H,a,b⟩ := t.run (errors c _).1
  refine ⟨radius Q i,Nat.le_mul_of_pos_right _ (by positivity),mon i p.le,x,m,n,?_⟩
  by_cases j : ∀ J ≤ Hᗮ, ¬Middle c R U x (2*radius Q i) J
  · exact .inl ⟨H,MarkedLayer.inside h s.ground.first u m le_rfl,n,le_radius l,
      (mon i p.le).trans r,a,j⟩
  push Not at j
  obtain ⟨J,y,o⟩ := j
  exact .inr ⟨J,o,b J y (by unfold Bad;rw [show 4*radius Q i/2=2*radius Q i by omega];exact o)⟩
end Growth.MarkedTrial
end

/- Growth project. Costs of the dimension increase.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TrialPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
abbrev yard (c : Window) := f c 989000
abbrev prob (c : Window) := (f c 999900)⁻¹
abbrev cut (c : Window) := (yard c^8)⁻¹
abbrev delta (c : Window) := (f c 999860)⁻¹
abbrev side (c : Window) := (yard c)⁻¹
abbrev steps (c : Window) := fast c 999920
abbrev test (c : Window) := (f c 999550)⁻¹
abbrev keeps (c : Window) := (f c 999450)⁻¹
abbrev minimum (c : Window) := (f c 999740)⁻¹
abbrev maximum (c : Window) := (f c 999620)⁻¹
abbrev near (c : Window) := (f c 999770)⁻¹

theorem one (c : Window) : 1 ≤ yard c := fo ..
theorem positive (c : Window) : 0 < yard c := fp ..
theorem wide (c : Window) : 100 ≤ yard c := by
  linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 989000)]

theorem order (c : Window) (p : a ≤ b) : f c a ≤ f c b :=
  Nat.cast_le.mpr (WordScales.order c.time p)

theorem err (c : Window) (p : a ≤ b) : (f c b)⁻¹ ≤ (f c a)⁻¹ :=
  inv_anti₀ (fp ..) (order c p)

theorem save (c : Window) (p : 0 ≤ a) (q : a ≤ r) (u : r+1 ≤ b)
    (k n : ℕ) (v : k+n ≤ 100000000000) :
    (f c a)^k*(f c b)⁻¹ ≤ ((f c r)^n)⁻¹ := by
  rw [mul_inv_le_iff₀ (fp ..),inv_mul_eq_div,le_div_iff₀ (pow_pos (fp ..) _)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fp ..).le
    (order c q) _) (pow_nonneg (fp ..).le _)).trans ?_
  rw [←pow_add]
  exact fixed c (p.trans q) u _ v

theorem saving (c : Window) (p : 0 ≤ a) (q : a ≤ r) (u : r+1 ≤ b)
    (k : ℕ) (v : k+1 ≤ 100000000000) :
    (f c a)^k*(f c b)⁻¹ ≤ (f c r)⁻¹ := by
  simpa only [pow_one] using save c p q u k 1 v

theorem fits (h : Sized c) (u : x ≤ scale c.t 3000001) (y : 0 ≤ x) :
    2*(x^2+x+1) ≤ yard c := by
  have z := pow_le_pow_left₀ y u 2
  rw [scale_mul,Nat.cast_ofNat] at z
  have e := NumericalWindow.positive c.time
  have o := one_scale e.le (by norm_num : (0:ℝ) ≤ 3000001)
  apply le_trans _ (WordScales.bound c.time (by norm_num)
    (by norm_num : (10000000:ℝ) ≤ 1000000000))
  have a := NumericalWindow.more h.high (by norm_num : (6:ℝ) ≤ 10^90)
    (by norm_num : (3000001:ℝ)*2+1 ≤ 10000000)
  have b := scale_mono e.le (by norm_num : (3000001:ℝ) ≤ 3000001*2)
  linarith only [z,u,o,a,b]
end Growth.TrialPrices
end
@[expose] public noncomputable section
namespace Growth.TrialPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
theorem basic (h : Sized c) (u : x ≤ scale c.t 3000001) (v : 0 ≤ x) :
    Price x (yard c) (prob c) (cut c) (delta c) (side c) := by
  have o := one c
  have w := wide c
  have p := positive c
  have r := fp c 999900
  have j := fp c 999860
  have n := fits h u v
  have t : x ≤ yard c := by linarith only [n,v,sq_nonneg x]
  have k : 4 ≤ yard c := by linarith only [w]
  have l : 0 < prob c := inv_pos.mpr r
  have f : 0 < cut c := inv_pos.mpr (pow_pos p _)
  refine ⟨n,l,inv_le_one_of_one_le₀ (fo ..),f,
    inv_le_one_of_one_le₀ (one_le_pow₀ o),(inv_pos.mpr j).le,(inv_pos.mpr p).le,?_,?_⟩
  · rw [cut,inv_inv]
    apply le_trans (b := (yard c^2*yard c^8)^2*(yard c*(yard c*yard c*prob c)))
    · gcongr
    rw [show (yard c^2*yard c^8)^2*(yard c*(yard c*yard c*prob c)) =
      yard c^23*prob c by ring,delta,inv_pow]
    exact save c (by norm_num) (by norm_num) (by norm_num) _ _ (by decide)
  · apply le_trans (b := yard c*(yard c^2*cut c))
    · gcongr
    rw [←mul_assoc,←pow_succ',side,inv_pow]
    exact FrameSupply.tail o (by decide)

theorem failure (h : Sized c) : (1-prob c)^steps c ≤ stop c := by
  have w := fp c 999900
  have y : 1-prob c ≤ exp (-(prob c)) := by
    linarith only [Real.add_one_le_exp (-(prob c))]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀
    (fo c 999900))) y (steps c)).trans
  have v := c.pos
  have z : exp (-(100 * log c.z)) = stop c := by
    rw [Real.exp_neg,MarkedLayer.stop]
    congr 1
    rw [←Real.exp_log (pow_pos v 100),Real.log_pow,Nat.cast_ofNat]
  rw [←Real.exp_nat_mul,←z,exp_le_exp]
  rw [mul_neg,neg_le_neg_iff,prob,←div_eq_mul_inv,le_div_iff₀ w]
  have t : log c.z ≤ f c 999900 := by
    have a : scale c.t 1000000 ≤ f c 999900 :=
      WordScales.bound c.time (by norm_num) (by norm_num)
    linarith only [h.log_z.2,a,scale_pos c.t 1000000]
  have r : 100 ≤ f c 999900 := by
    linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 999900)]
  apply le_trans (b := f c 999900*f c 999900*f c 999900)
  · have := Real.log_natCast_nonneg c.z
    gcongr
  rw [←pow_two,←pow_succ]
  exact fixed c (by norm_num) (by norm_num) _ (by decide)
end Growth.TrialPrices
end
@[expose] public noncomputable section
namespace Growth.TrialPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
theorem late (h : Sized c) (t : b ≤ 999980) : stop c ≤ (f c b)⁻¹ := by
  exact inv_anti₀ (fp ..) ((Nat.cast_le.mpr (within h t)).trans
    (le_self_pow₀ (by have t := c.top; exact_mod_cast (by omega : 1 ≤ c.z)) (by decide)))

theorem raised (v : 0 ≤ x) (p : 3 ≤ x)
    (w : 0 ≤ ε) (q : a ≤ x*ε) (e : b ≤ x*ε) :
    x^2 * (x^8 * (ε+(a+b))) ≤ x^12 * ε := by
  have f : ε ≤ x*ε := le_mul_of_one_le_left w (by linarith only [p])
  rw [show x^12 * ε = x^2*(x^8*(x*(x*ε))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have z := mul_le_mul_of_nonneg_right p (mul_nonneg v w)
  linarith only [z,f,q,e]

theorem sweep (h : Sized c) :
    (near c+(1-prob c)^steps c*2)*(cut c)⁻¹*(cut c)⁻¹ ≤ minimum c := by
  have b := positive c
  have e := (failure h).trans (late h (by norm_num : (999770:ℝ) ≤ 999980))
  have g : 0 < near c := inv_pos.mpr (fp ..)
  have k : near c+(1-prob c)^steps c*2 ≤ yard c*near c := by
    have y := mul_le_mul_of_nonneg_right (wide c) g.le
    linarith only [e,y,g]
  rw [cut,inv_inv]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right k (by positivity)) (by positivity))
  rw [show yard c*near c*yard c^8*yard c^8 = yard c^17*near c by ring]
  exact saving c (by norm_num) (by norm_num) (by norm_num) _ (by decide)

theorem residual (c : Window) (u : 0 ≤ x) (q : x ≤ yard c) (w : minimum c ≤ ε) :
    x^2*((cut c)⁻¹*(ε+(yard c*delta c+ε))) ≤ yard c^12*ε := by
  have a : yard c*delta c ≤ minimum c := by
    simpa only [pow_one] using saving c (by norm_num : (0:ℝ) ≤ 989000)
      (by norm_num : (989000:ℝ) ≤ 999740) (by norm_num : (999740:ℝ)+1 ≤ 999860) 1 (by decide)
  have e := (inv_pos.mpr (fp c 999740)).trans_le w
  have b := positive c
  have t : 0 < delta c := inv_pos.mpr (fp ..)
  rw [cut,inv_inv]
  have d := le_mul_of_one_le_left e.le (one c)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u q _) (by positivity)).trans
    (raised b.le (by linarith only [wide c]) e.le ((a.trans w).trans d) d)
end Growth.TrialPrices
end
@[expose] public noncomputable section
namespace Growth.TrialPrices
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
theorem costs (h : Sized c) (u : x ≤ scale c.t 3000001) (v : 0 ≤ x)
    (w : minimum c ≤ ε) (z : ε ≤ maximum c) :
    Costs x (yard c) (prob c) (cut c) (delta c) (side c) (side c) (near c) (moved c)
      (test c) (keeps c) ε (f c 994100*ε) (f c 994200*ε) (steps c) := by
  have p := basic h u v
  have b := positive c
  have o := one c
  have q : x ≤ yard c := by linarith only [p.number,v,sq_nonneg x]
  have e := (inv_pos.mpr (fp c 999740)).trans_le w
  have a := residual c v q w
  have g := fp c 994100
  have r := wide c
  refine ⟨p,?_,p.fit,?_,(sweep h).trans w,?_,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right q p.floor.le)
    rw [side,inv_pow]
    simpa only [pow_one] using FrameSupply.tail o (by decide : 1+2 ≤ 8)
  · have s : ε ≤ side c := z.trans (err c (by norm_num))
    have i : keeps c ≤ side c := err c (by norm_num)
    have j : 6*side c ≤ moved c := by
      rw [side,moved,mul_inv_le_iff₀ b,inv_mul_eq_div,le_div_iff₀ (fp ..)]
      have k : 6 ≤ f c 988200 := by
        linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 988200)]
      apply le_trans (mul_le_mul_of_nonneg_right k (fp ..).le)
      rw [←pow_two]
      exact fixed c (by norm_num) (by norm_num) _ (by decide)
    linarith only [s,i,j]
  · exact a.trans ((mul_le_mul_of_nonneg_left z (by positivity)).trans
      (saving c (by norm_num) (by norm_num) (by norm_num) _ (by decide)))
  · have i := mul_le_mul_of_nonneg_right (fixed c (by norm_num : (0:ℝ) ≤ 989000)
      (by norm_num : (989000:ℝ)+1 ≤ 994200) 13 (by decide)) e.le
    have j := mul_le_mul_of_nonneg_right r (mul_nonneg (pow_nonneg b.le 12) e.le)
    have k := le_mul_of_one_le_left e.le (one_le_pow₀ (n:=12) o)
    rw [pow_succ',mul_assoc] at i
    change yard c*(yard c^12*ε) ≤ _ at i
    linarith only [i,j,k,a,e]
  · rw [cut,inv_inv]
    have t := order c (by norm_num : (989000:ℝ) ≤ 994100)
    apply le_trans (b := f c 994100*ε+(ε+f c 994100*ε)*(f c 994100)^8*(f c 994100)^8)
    · gcongr
    have j := mul_le_mul_of_nonneg_right (fixed c (by norm_num : (0:ℝ) ≤ 994100)
      (by norm_num : (994100:ℝ)+1 ≤ 994200) 18 (by decide)) e.le
    have y := le_mul_of_one_le_left e.le (fo c 994100)
    have i := mul_le_mul_of_nonneg_right (r.trans t) (mul_nonneg (pow_nonneg g.le 17) e.le)
    have k := mul_le_mul_of_nonneg_right (add_le_add y (le_refl (f c 994100*ε))) (pow_nonneg g.le 16)
    have l := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (fo c 994100)
      (by decide : 1 ≤ 17)) e.le
    linarith only [j,i,k,l,mul_pos g e]
end Growth.TrialPrices
end

/- Growth project. A good frame or another large gain of dimension.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TrialDecision
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
abbrev retryLen (c : Window) := fast c 994000
abbrev added (c : Window) := moves c.t + radiusCost c
abbrev repeatWord (c : Window) := lengthCost c*(retryLen c)^3
abbrev goodWord (c : Window) := lengthCost c*c.p^4
abbrev credit (c : Window) := scale c.t 2997000

theorem base_bound (h : Sized c) : c.p ≤ fast c 936000 := by
  rw [h.small]
  exact WordScales.order c.time (by norm_num)

theorem radius_bound (h : Sized c) : added c ≤ fast c 1001 := by
  have g : moves c.t ≤ fast c 1000 := by
    exact_mod_cast (moves_size c.time).trans (show scale c.t 10000000 ≤ f c 1000 from
      WordScales.bound c.time (by norm_num) (by norm_num))
  have t : 2 ≤ fast c 1000 :=
    (by decide : 2 ≤ 1000000000000).trans (WordScales.huge c.time (by norm_num))
  apply (Nat.add_le_add g (rp h)).trans
  rw [←two_mul]
  apply (Nat.mul_le_mul_right _ t).trans
  rw [←pow_two]
  exact WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)

theorem repeat_bound (h : Sized c) : repeatWord c ≤ fast c 994001 := by
  have v := (lp h).trans (WordScales.order c.time (by norm_num : (936000:ℝ) ≤ 994000))
  apply (Nat.mul_le_mul_right _ v).trans
  rw [←pow_succ']
  exact WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)

theorem good_bound (h : Sized c) : goodWord c ≤ fast c 936001 := by
  apply (Nat.mul_le_mul (lp h) (Nat.pow_le_pow_left (base_bound h) 4)).trans
  rw [←pow_succ']
  exact WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)

theorem cost (c : Window) (r : 2 ≤ a) (s : a+1 ≤ b)
    (u : i ≤ fast c a) (v : k ≤ fast c a) (w : 0 ≤ ε) (z : η ≤ ε) :
    TrialGain.fee i k ε η ≤ f c b*ε := by
  have p := fp c a
  have t : 3 ≤ f c a := by linarith only [FrameScales.tall c r]
  have y : ε ≤ f c a*ε := le_mul_of_one_le_left w (fo ..)
  have h : ε + 2*(i*η) ≤ f c a*(f c a*ε) := by
    have j := mul_le_mul_of_nonneg_right t (mul_nonneg p.le w)
    have x := (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg i)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) w)
    change i*η ≤ f c a*ε at x
    linarith only [j,y,x]
  calc
    _ ≤ k*(f c a*(f c a*ε)) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)
    _ ≤ f c a*(f c a*(f c a*ε)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) (by positivity)
    _ = f c a^3*ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (fixed c (by linarith only [r]) s _ (by decide)) w
end Growth.TrialDecision
end
@[expose] public noncomputable section
namespace Growth.TrialDecision
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
theorem amount (h : Sized c) :
    QuietBrackets.rate c.q + 12*(↑(retryLen c^3:ℕ)*slack c) ≤ near c := by
  have t := c.squeeze.trans (late h (by norm_num : (999780:ℝ) ≤ 999980))
  have v : ↑(retryLen c^3:ℕ)*slack c ≤ (f c 999780)⁻¹ := by
    rw [Nat.cast_pow]
    exact saving c (by norm_num) (by norm_num) (by norm_num) _ (by decide)
  have w : 13*(f c 999780)⁻¹ ≤ near c := by
    rw [near,mul_inv_le_iff₀ (fp ..),inv_mul_eq_div,le_div_iff₀ (fp ..)]
    have q : 13 ≤ f c 999770 := by
      linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 999770)]
    apply le_trans (mul_le_mul_of_nonneg_right q (fp ..).le)
    rw [←pow_two]
    exact fixed c (by norm_num) (by norm_num) _ (by decide)
  linarith only [t,v,w]

theorem local_word (s : Source c S D L R σ U) (a : x₀ ∈ R^(c.z^80)) (e : σ x₀ ≠ 1) :
    ∃ z ∈ (ball R x₀ (moves c.t))^(retryLen c^3), σ z ≠ 1 ∧
      Handles U (ball R x₀ (moves c.t)) z (big c) (slack c)
        (QuietBrackets.rate c.q) (retryLen c^3) := by
  have h := s.sized
  have l := local_set s.ground a e le_rfl (c.active.trans (c.pads (by decide)))
  have v : c.p ≤ retryLen c := by rw [h.small];exact WordScales.order c.time (by norm_num)
  have z := within h (by norm_num : (994000:ℝ) ≤ 999980)
  have p := WordScales.pos c.t 994000
  have br := s.ground.bracket l (pow_pos p 3)
    ((Nat.pow_le_pow_left z _).trans (c.up (by decide)))
  refine QuietBrackets.small l.alpha br
    ((c.moves_le.trans v).trans (Nat.le_self_pow (by decide) _)) (c.spin.trans v)
    (c.start.trans v) (inv_anti₀ (pow_pos (fp ..) _)
      (fixed c (by norm_num) (by norm_num) _ (by decide))) ?_
      (s.tests _ l 994000 2980000 (by norm_num) (by norm_num) (by norm_num))
  rw [Nat.cast_pow,one_div]
  apply le_trans (saving c (by norm_num : (0:ℝ) ≤ 994000)
    (by norm_num : (994000:ℝ) ≤ 999780) (by norm_num : (999780:ℝ)+1 ≤ 999800) 3 (by decide))
  apply inv_anti₀ (by norm_num)
  linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 999780)]

theorem room (h : Sized c) (l : minR c ≤ T) :
    moves c.t+(steps c+T) ≤ 2*T := by
  have a : 2 ≤ steps c :=
    (by decide : 2 ≤ 1000000000000).trans (WordScales.huge c.time (by norm_num))
  have b := c.moves_le.trans ((base_bound h).trans
    (WordScales.order c.time (by norm_num : (936000:ℝ) ≤ 999920)))
  have v : 2*steps c ≤ T := by
    apply le_trans (Nat.mul_le_mul_right _ a)
    rw [←pow_two]
    exact (WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)).trans l
  change moves c.t ≤ steps c at b
  omega
end Growth.TrialDecision
end
@[expose] public noncomputable section
namespace Growth.TrialDecision
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
theorem decision (s : Source c S D L R σ U)
    (u : y₀ ∈ R^(c.z^20)) (e : σ y₀ ≠ 1)
    (l : minR c ≤ Q) (r : MarkedTrial.radius Q (scans c) ≤ maxR c)
    (w : minimum c ≤ ε) (z : ε ≤ maximum c)
    (p : Tracks R U P (op (U y₀)-1) ε)
    (y : Detects R U (op (U y₀)-1) (credit c) (test c) (keeps c)) :
    (∃ T, Q ≤ T ∧ T ≤ MarkedTrial.radius Q (scans c) ∧
      ∃ x ∈ (ball R y₀ (radiusCost c))^(lengthCost c), ∃ H, Ready c R σ U x T H) ∨
    (∃ g ∈ (ball R y₀ (added c))^(repeatWord c), σ g ≠ 1 ∧
      ∃ P' : Submodule ℝ E, (finrank ℝ P:ℝ)+credit c < finrank ℝ P' ∧
        Tracks R U P' (op (U g)-1) (f c 994200*ε)) := by
  have h := s.sized
  have a := s.ground.first
  have : Nontrivial E := finrank_pos_iff.mp (FrameBank.nonzero s.ground)
  obtain ⟨T,b,d,x,m,n,k|⟨J,j,g,t,v,i,o,q⟩⟩ := MarkedTrial.choose s u e l r
  · exact .inl ⟨T,b,d,x,m,k⟩
  have v₀ := MarkedLayer.inside h a u m le_rfl
  obtain ⟨g₀,m₀,r₀,k⟩ := local_word s v₀ n
  have u₀ : g₀ ∈ (ball R y₀ (added c))^(repeatWord c) :=
    FrameIteration.compose a m le_rfl m₀
  have z₀ := cost c (by norm_num : (2:ℝ) ≤ 994001)
    (by norm_num : (994001:ℝ)+1 ≤ 994100)
    ((radius_bound h).trans (WordScales.order c.time (by norm_num))) (repeat_bound h)
    ((inv_pos.mpr (fp ..)).le.trans w) le_rfl
  exact .inr ⟨g₀,u₀,r₀,TrialGain.grow a (TrialPrices.costs h s.ground.dim (Nat.cast_nonneg _) w z)
    p y (CornerBounds.crude _) o q (CornerBounds.crude _)
    ((transfer a p.1 p.2 u₀).trans z₀) (inv_pos.mpr (fp ..)).le
    (orbit_test a t (room h (l.trans b)) j.stays j.high i o k
      (inv_pos.mpr (fp ..)).le (amount h))⟩

theorem preserve (h : Sized c) (a : Alphabet R)
    (p : Tracks R U P (op (U y₀)-1) ε)
    (u : x₀ ∈ (ball R y₀ (radiusCost c))^(lengthCost c))
    (v : z₀ ∈ (ball R x₀ (moves c.t))^(c.p^4)) :
    z₀ ∈ (ball R y₀ (added c))^(goodWord c) ∧
      Tracks R U P (op (U z₀)-1) (f c 936100*ε) := by
  have w := (norm_nonneg _).trans p.2
  have y : z₀ ∈ (ball R y₀ (added c))^(goodWord c) := FrameIteration.compose a u le_rfl v
  exact ⟨y,remain a p y (le_mul_of_one_le_left w (fo ..))
    (cost c (by norm_num : (2:ℝ) ≤ 936001) (by norm_num)
      ((radius_bound h).trans (WordScales.order c.time (by norm_num))) (good_bound h) w le_rfl)⟩
end Growth.TrialDecision
end

/- Growth project. Budgets and radii for successive choices.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TrialSchedule
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
abbrev successes (c : Window) := poly c 46000
abbrev retries (c : Window) := poly c 4500
abbrev scaleUp (c : Window) (i j : ℕ) : ℕ := fast c 936100^i * fast c 994200^j
abbrev limit (c : Window) (i j : ℕ) : ℕ := fast c 999500^2 * scaleUp c i j
abbrev tickets (c : Window) (i j : ℕ) := successes c+retries c-(i+j)
abbrev choice (c : Window) (l : ℕ) := minR c * (8^(scans c+3))^l
abbrev outer (c : Window) (l : ℕ) := MarkedTrial.radius (choice c l) (scans c+1)

theorem grow_left (c : Window) (i j : ℕ) :
    scaleUp c (i+1) j = scaleUp c i j * fast c 936100 := by
  rw [scaleUp,scaleUp,pow_succ];ac_rfl

theorem grow_right (c : Window) (i j : ℕ) :
    scaleUp c i (j+1) = scaleUp c i j * fast c 994200 := by
  rw [scaleUp,scaleUp,pow_succ,mul_assoc]

theorem enough (c : Window) : 2*added c ≤ fast c 999500^2 → fast c 999500^2 ≤ limit c i j →
    limit c i j + 2*added c ≤ 2*limit c i j := by omega

theorem left_count (h : Sized c) (u : i ≤ successes c) :
    fast c 936200^i ≤ fast c 983000 := by
  have p : (i:ℝ) ≤ scale c.t 46001 :=
    (Nat.cast_le.mpr u).trans (ps h (by norm_num) (by norm_num))
  exact_mod_cast run h (by norm_num : (0:ℝ) ≤ 936200) p
    (by norm_num : (936200:ℝ)+46001+1 ≤ 983000)

theorem right_count (h : Sized c) (v : j ≤ retries c) :
    fast c 994300^j ≤ fast c 998810 := by
  have p : (j:ℝ) ≤ scale c.t 4501 :=
    (Nat.cast_le.mpr v).trans (ps h (by norm_num) (by norm_num))
  exact_mod_cast run h (by norm_num : (0:ℝ) ≤ 994300) p
    (by norm_num : (994300:ℝ)+4501+1 ≤ 998810)

theorem total (h : Sized c) (u : i ≤ successes c) (v : j ≤ retries c) :
    scaleUp c i j ≤ fast c 998820 := by
  have l := (Nat.pow_le_pow_left (WordScales.order c.time
    (by norm_num : (936100:ℝ) ≤ 936200)) i).trans ((left_count h u).trans
      (WordScales.order c.time (by norm_num : (983000:ℝ) ≤ 998810)))
  have r := (Nat.pow_le_pow_left (WordScales.order c.time
    (by norm_num : (994200:ℝ) ≤ 994300)) j).trans (right_count h v)
  apply (Nat.mul_le_mul l r).trans
  rw [←pow_two]
  exact WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)

theorem words (h : Sized c) (u : i ≤ successes c) (v : j ≤ retries c) :
    limit c i j ≤ c.z := by
  apply (Nat.mul_le_mul_left _ ((total h u v).trans (WordScales.order c.time
    (by norm_num : (998820:ℝ) ≤ 999500)))).trans
  rw [←pow_succ]
  exact (WordScales.power c.time (by norm_num)
    (by norm_num : (999500:ℝ)+1 ≤ 999510) _ (by decide)).trans (below h (by norm_num))

theorem buffers (h : Sized c) (i j : ℕ) :
    limit c i j + 2*added c ≤ 2*limit c i j := by
  apply enough
  · rw [pow_two]
    exact Nat.mul_le_mul ((by decide : 2 ≤ 1000000000000).trans
      (WordScales.huge c.time (by norm_num))) ((radius_bound h).trans
        (WordScales.order c.time (by norm_num)))
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (WordScales.pos ..) _)
    (pow_pos (WordScales.pos ..) _))
end Growth.TrialSchedule
end
@[expose] public noncomputable section
namespace Growth.TrialSchedule
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
theorem natural (c : Window) (i j : ℕ) :
    1 ≤ (scaleUp c i j:ℝ) := by
  rw [scaleUp,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (fo ..)) (one_le_pow₀ (fo ..))

theorem tolerance (h : Sized c) (u : i ≤ successes c) (v : j ≤ retries c) :
    minimum c ≤ scaleUp c i j * minimum c ∧ scaleUp c i j * minimum c ≤ maximum c := by
  have g := (inv_pos.mpr (fp c 999740)).le
  refine ⟨le_mul_of_one_le_left g (natural ..),?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (total h u v)) g)
  simpa only [pow_one] using saving c (by norm_num : (0:ℝ) ≤ 998820)
    (by norm_num : (998820:ℝ) ≤ 999620) (by norm_num : (999620:ℝ)+1 ≤ 999740) 1 (by decide)

theorem detects (h : Sized c) (u : i ≤ successes c) (v : j ≤ retries c) :
    test c ≤ scaleUp c i j * (f c 999500)⁻¹ ∧ scaleUp c i j * (f c 999500)⁻¹ ≤ keeps c := by
  have g := (inv_pos.mpr (fp c 999500)).le
  refine ⟨(err c (by norm_num)).trans (le_mul_of_one_le_left g (natural ..)),?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (total h u v)) g)
  simpa only [pow_one] using saving c (by norm_num : (0:ℝ) ≤ 998820)
    (by norm_num : (998820:ℝ) ≤ 999450) (by norm_num : (999450:ℝ)+1 ≤ 999500) 1 (by decide)

theorem count (h : Sized c) (s : (j:ℝ)*credit c ≤ scale c.t 3000001) :
    j < retries c := by
  by_contra! v
  have p := mul_le_mul_of_nonneg_right ((low c 4500).trans
    (Nat.cast_le.mpr v)) (scale_pos c.t 2997000).le
  rw [←scale_add] at p
  exact (gap h (by norm_num : (3000001:ℝ)+1 ≤ 4500+2997000)).not_ge (p.trans s)

theorem advance (c : Window) (v : k ≤ fast c a) (w : a+1 ≤ b) (t : 2 ≤ a) :
    2*k ≤ fast c b := by
  apply (Nat.mul_le_mul ((by decide : 2 ≤ 1000000000000).trans (WordScales.huge c.time t)) v).trans
  rw [←pow_two]
  exact WordScales.power c.time (by linarith only [t]) w _ (by decide)

theorem repay (h : Sized c) (l : Alphabet R) (u : y₀ ∈ R^(limit c i j))
    (q : z₀ ∈ (ball R y₀ (added c))^k) (e : 2*k ≤ n) :
    z₀ ∈ R^(limit c i j*n) := by
  have t := pow_subset_pow_left (QuietBrackets.inside l u (buffers h i j)) q
  rw [←pow_mul,mul_comm 2,mul_assoc] at t
  exact l.pad t (Nat.mul_le_mul_left _ e)
end Growth.TrialSchedule
end
@[expose] public noncomputable section
namespace Growth.TrialSchedule
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
theorem next (c : Window) (l : ℕ) :
    choice c (l+1) = outer c l *64 := by
  rw [choice,outer,MarkedTrial.radius,choice,pow_succ,←mul_assoc]
  rw [show 8^(scans c+3) = 8^(scans c+1)*64 from pow_add 8 (scans c+1) 2]
  ac_rfl

theorem inner (c : Window) (l : ℕ) : minR c ≤ choice c l :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem top (c : Window) (l : ℕ) :
    MarkedTrial.radius (choice c l) (scans c) * 8 = outer c l := by
  rw [outer,MarkedTrial.radius,MarkedTrial.radius,pow_succ,mul_assoc]

theorem enough_radius (h : Sized c) :
    8^(scans c+3) ≤ fast c 550000 := by
  have v : ((scans c+3:ℕ):ℝ) ≤ scale c.t 540002 := by
    rw [Nat.cast_add,Nat.cast_ofNat]
    have l : (scans c:ℝ) ≤ scale c.t 540001 := ps h (by norm_num) (by norm_num)
    have p := NumericalWindow.more h.high (by norm_num : (4:ℝ) ≤ 10^90)
      (by norm_num : (540001:ℝ)+1 ≤ 540002)
    linarith only [l,p,one_scale (NumericalWindow.positive c.time).le
      (by norm_num : (0:ℝ) ≤ 540001)]
  have e : (8:ℝ) ≤ f c 1000 := by
    linarith only [FrameScales.tall c (by norm_num : (2:ℝ) ≤ 1000)]
  exact_mod_cast (pow_le_pow_left₀ (by norm_num) e _).trans (run h
    (by norm_num) v (by norm_num : (1000:ℝ)+540002+1 ≤ 550000))

theorem lasts (h : Sized c) (u : l ≤ successes c+retries c) :
    outer c l ≤ maxR c := by
  have t : ((l+1:ℕ):ℝ) ≤ scale c.t 46002 := by
    have b := Nat.cast_le (α:=ℝ) |>.mpr u
    rw [Nat.cast_add] at b
    rw [Nat.cast_add,Nat.cast_one]
    have j : (successes c:ℝ) ≤ scale c.t 46001 := ps h (by norm_num) (by norm_num)
    have k : (retries c:ℝ) ≤ scale c.t 46001 := ps h (by norm_num) (by norm_num)
    have p := NumericalWindow.more h.high (by norm_num : (3:ℝ) ≤ 10^90)
      (by norm_num : (46001:ℝ)+1 ≤ 46002)
    linarith only [b,j,k,p,one_scale (NumericalWindow.positive c.time).le
      (by norm_num : (0:ℝ) ≤ 46001)]
  have y : fast c 550000^(l+1) ≤ minR c := by
    exact_mod_cast run h (by norm_num : (0:ℝ) ≤ 550000) t
      (by norm_num : (550000:ℝ)+46002+1 ≤ 999940)
  apply le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 64))
  rw [←next,choice]
  apply le_trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (enough_radius h) _).trans y))
  rw [←pow_two]
  exact WordScales.power c.time (by norm_num) (by norm_num) _ (by decide)
end Growth.TrialSchedule
end

/- Growth project. Iterating the alternatives with an arbitrary prescription.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.GeneratorGame
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
abbrev totalError (c : Window) (i j : ℕ) : ℝ := scaleUp c i j * minimum c
abbrev probeError (c : Window) (i j : ℕ) : ℝ := scaleUp c i j * (f c 999500)⁻¹
abbrev extent (c : Window) (i j : ℕ) := outer c (tickets c i j)

structure State (c : Window) (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E)
    (i j : ℕ) (y : Γ) : Prop where
  word : y ∈ R^(limit c i j)
  live : σ y ≠ 1
  detects : Detects R U (op (U y)-1) (credit c) (test c) (probeError c i j)
  extra : ∃ P : Submodule ℝ E, j*credit c ≤ finrank ℝ P ∧
    Tracks R U P (op (U y)-1) (totalError c i j)

theorem tries (s : Source c S D L R σ U) (p : State c R σ U i j y₀) :
    j < retries c := by
  obtain ⟨P,a,_⟩ := p.extra
  exact TrialSchedule.count s.sized
    (a.trans ((Nat.cast_le.mpr (Submodule.finrank_le P)).trans s.ground.dim))

theorem first (s : Source c S D L R σ U) : ∃ y, State c R σ U 0 0 y := by
  obtain ⟨y,u,v,b⟩ := MarkedTests.start s.ground s.tests
  refine ⟨y,?_,v,?_,⊥,by simp,?_⟩
  · simpa only [limit,scaleUp,pow_zero,mul_one] using u
  · intro P d t
    simp only [probeError,scaleUp,pow_zero,mul_one,Nat.cast_one,one_mul]
    exact b P d (QuietBrackets.Stays.up t
      (inv_anti₀ (pow_pos (fp ..) _) (fixed c (by norm_num) (by norm_num) _ (by decide))))
  have q : 0 ≤ totalError c 0 0 := mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr (fp ..)).le
  refine ⟨fun _ _ => ?_,?_⟩ <;> simp [commError,q]

theorem progress (h : Sized c) (l : Alphabet R)
    (u : i ≤ successes c) (v : j ≤ retries c)
    (p : State c R σ U i j y₀) (q : z₀ ∈ (ball R y₀ (added c))^k) (e : σ z₀ ≠ 1)
    (g : k ≤ fast c a) (r : 2 ≤ a) (t : 1001 ≤ a) (w : a+1 ≤ b)
    (f₀ : scaleUp c I J' = scaleUp c i j * fast c b)
    (z : ∃ P : Submodule ℝ E, J'*credit c ≤ finrank ℝ P ∧
      Tracks R U P (op (U z₀)-1) (f c b*totalError c i j)) :
    State c R σ U I J' z₀ := by
  refine ⟨?_,e,?_,?_⟩
  · rw [limit,f₀,←mul_assoc]
    exact repay h l p.word q (advance c g w r)
  · intro A d m
    have y := inherited l p.detects q A d m
    have k := TrialDecision.cost c r w ((radius_bound h).trans
      (WordScales.order c.time t)) g
      (show 0 ≤ probeError c i j from mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr (fp ..)).le)
      (TrialSchedule.detects h u v).1
    apply (y.trans k).trans
    rw [probeError,probeError,f₀,Nat.cast_mul (scaleUp c i j) (fast c b)]
    exact le_of_eq (by unfold f;ring)
  rw [show totalError c I J' = f c b * totalError c i j by
    rw [totalError,totalError,f₀,Nat.cast_mul (scaleUp c i j) (fast c b)];unfold f;ring]
  exact z
end Growth.GeneratorGame
end
@[expose] public noncomputable section
namespace Growth.GeneratorGame
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
theorem offset (h : Sized c) : added c ≤ minR c :=
  (radius_bound h).trans (WordScales.order c.time (by norm_num))

theorem position (h : Sized c) (u : choice c l ≤ T)
    (v : T ≤ MarkedTrial.radius (choice c l) (scans c)) :
    4*T+radiusCost c ≤ outer c l := by
  have y := (offset h).trans ((inner c _).trans u)
  have x := TrialSchedule.top c l
  unfold added at y
  omega

theorem shifts (h : Sized c) (u : i ≤ successes c) (v : j < retries c) :
    extent c i (j+1)+added c ≤ extent c i j ∧
      extent c (i+1) j + moves c.t ≤ choice c (tickets c i j) := by
  have p : tickets c i j = tickets c i (j+1)+1 := by unfold tickets;omega
  have q : tickets c (i+1) j = tickets c i (j+1) := by unfold tickets;omega
  have g : choice c (tickets c i j) = outer c (tickets c i (j+1))*64 := by
    rw [p,TrialSchedule.next]
  have t : choice c (tickets c i j) ≤ outer c (tickets c i j) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have z := (offset h).trans (inner c (tickets c i (j+1)))
  have b : choice c (tickets c i (j+1)) ≤ outer c (tickets c i (j+1)) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  unfold extent
  rw [q]
  unfold added at *
  omega

def Found (c : Window) (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E)
    (i j : ℕ) (y : Γ) :=
  ∃ (T : ℕ) (x : Γ) (H : Submodule ℝ E), Ready c R σ U x T H ∧
    ball R x (4*T) ⊆ (ball R y (extent c i j))^(lengthCost c) ∧
    extent c (i+1) j + moves c.t ≤ T ∧
    ∀ z ∈ (ball R x (moves c.t))^(c.p^4), σ z ≠ 1 → State c R σ U (i+1) j z

def Again (c : Window) (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E)
    (i j : ℕ) (y : Γ) :=
  ∃ g, State c R σ U i (j+1) g ∧
    ball R g (extent c i (j+1)) ⊆ (ball R y (extent c i j))^(repeatWord c)
end Growth.GeneratorGame
end
@[expose] public noncomputable section
namespace Growth.GeneratorGame
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts
open NumericalWindow (Sized)
open Finset Module FrameScales MarkedTests WordReplacement CornerBounds QuietBrackets
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
variable {X Y : Finset Γ} {x₀ : Γ} {ρ : ℝ}
open FramePrice FrameMultiplicity
variable {d : ℕ} {η ε : ℝ}
open FrameBank
variable {T : ℕ} {y₀ : Γ}
open MarkedLayer FrameTrial
variable {Q : ℕ} {H J P : Submodule ℝ E}
open MarkedTrial AveragedLine TrialGain
variable {g v₀ w₀ : ℝ}
open TrialPrices FrameIteration
variable {z₀ : Γ}
open TrialDecision
variable {I J' : ℕ}
open TrialSchedule
theorem play (s : Source c S D L R σ U) (p : State c R σ U i j y₀)
    (u : i ≤ successes c) :
    Found c R σ U i j y₀ ∨ Again c R σ U i j y₀ := by
  have h := s.sized
  have a := s.ground.first
  have v := tries s p
  have r := shifts h u v
  have b := tolerance h u v.le
  have d : Detects R U (op (U y₀)-1) (credit c) (test c) (keeps c) :=
    fun _ e m => (p.detects _ e m).trans (TrialSchedule.detects h u v.le).2
  have q := a.pad p.word ((words h u v.le).trans (c.pads (by decide : 0 < 20)))
  have t : MarkedTrial.radius (choice c (tickets c i j)) (scans c) ≤ maxR c := by
    refine le_trans ?_ (lasts h (show tickets c i j ≤ successes c+retries c from Nat.sub_le ..))
    rw [←TrialSchedule.top]
    exact Nat.le_mul_of_pos_right _ (by decide)
  obtain ⟨P,k,w⟩ := p.extra
  rcases decision s q p.live (inner ..) t b.1 b.2 w d with
    ⟨T,l,f,x,m,H,e⟩|⟨g,m,n,P',k',w'⟩
  · refine .inl ⟨T,x,H,e,FrameIteration.inside a m (position h l f),r.2.trans l,?_⟩
    intro z g o
    have z' := preserve h a w m g
    exact progress h a u v.le p z'.1 o (good_bound h)
      (by norm_num) (by norm_num) (by norm_num) (grow_left ..) ⟨P,k,z'.2⟩
  refine .inr ⟨g,progress h a u v.le p m n (repeat_bound h)
      (by norm_num) (by norm_num) (by norm_num) (grow_right ..) ⟨P',?_,w'⟩,
      FrameIteration.inside a m r.1⟩
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact (add_le_add_left k _).trans k'.le
end Growth.GeneratorGame
end
