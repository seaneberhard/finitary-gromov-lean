/- Growth project. Local models for the two restrictions.
   Apache-2.0. -/
module
public import PowerGap.BeyondTransfer
public import PowerGap.BeyondQuotients
public import PowerGap.UniformWeight

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise commutatorElement
set_option maxHeartbeats 910000
open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

open scoped commutatorElement
variable {T P U V : Finset G} {a j z : ℕ} {H : Subgroup G}
def Rigid {S : Finset G} (U : Finset G) : Prop :=
  ∀ Y : Finset G, Y ⊆ U → gen S ≤ Subgroup.normalizer (gen Y) →
    ⁅gen Y,gen Y⁆ ≤ ⊥ → gen Y = ⊥

namespace Padded
variable (h : Padded S X P k r a n)
include h

theorem persistent (sub : S^a ⊆ E)
    (stiff : Rigid (S := S) E) (ne : gen X ≠ ⊥) :
    gen (tier S X k n ∪ spin S P k) ≠ ⊥ := by
  have v (j : ℕ) (hj : j ≤ n) : gen (tier S X k j ∪ spin S P k) ≠ ⊥ := by
    induction j with
    | zero => rw [tier,Finset.union_eq_left.mpr h.keep];exact ne
    | succ j ih =>
      intro e
      apply ih (by omega)
      have u := h.derived hj
      rw [e] at u
      exact stiff _ ((union_subset (h.level (by omega)) (h.keep.trans h.initial)).trans sub)
        (h.full (by omega)) u
  exact v n le_rfl

end Padded
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise commutatorElement
set_option maxHeartbeats 910000
open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

variable {d j q z J e : ℕ}
open Wave
set_option exponentiation.threshold 25000000

namespace Frame
variable (V : Frame W L d C δ)

variable {H X Y : Finset G}

theorem terminal_kernel (h : TowerRoom L w z n) (zp : 2 ≤ z)
    (alphabet : Alphabet T) (sub : T ⊆ P.dom^2)
    (disp : ∀ x ∈ T, len (V.O.b x) ≤ 3*((L:ℝ)^24)⁻¹)
    (rot : ∀ x ∈ T, V.Z.Near x (3*((L:ℝ)^40)⁻¹))
    (bound : (P.dom^((2*w+L)*w+L)).card < 2^w*T.card)
    (bad : ¬V.Detect z) :
    ∃ X Y, V.Return T X Y z ∧
      gen P.dom ≤ Subgroup.normalizer (gen Y) ∧
      (∀ H, P.dom^L ⊆ H → Rigid (S := P.dom) H → gen X ≠ ⊥ → gen Y ≠ ⊥) := by
  classical
  let B := (P.dom^z).filter (fun g => V.Z.Near g (1/100))
  have inc : B ⊆ P.dom^z := filter_subset _ _
  have near : ∀ x ∈ B, V.Z.Near x (1/100) := fun _ hx => (mem_filter.mp hx).2
  have room := V.room
  have seed := h.seed_len
  have a : Alphabet B := by
    refine ⟨mem_filter.mpr ⟨one_mem_pow W.unit,V.Z.near_mono V.Z.near_one (by norm_num)⟩,?_⟩
    intro x hx
    exact mem_filter.mpr ⟨inv_power W.inv (inc hx),
      V.Z.near_inv (V.O.pad (inc hx) (by omega)) (near _ hx)⟩
  have small : 3*((L:ℝ)^40)⁻¹ ≤ 1/100 := by
    have b := h.big_cast
    have p : 0 < (L:ℝ) := by linarith
    field_simp
    have r := pow_le_pow_right₀ (by linarith : 1 ≤ (L:ℝ)) (by decide : 2 ≤ 40)
    nlinarith only [b,r]
  have keep : T ⊆ B := fun x hx =>
    mem_filter.mpr ⟨V.O.pad (sub hx) zp,V.Z.near_mono (rot _ hx) small⟩
  let X := spin P.dom B w
  have pad : spin P.dom T w ⊆ X := by
    intro x hx
    obtain ⟨y,hy,t,ht,rfl⟩ := mem_spin.mp hx
    exact mem_spin.mpr ⟨y,hy,t,keep ht,rfl⟩
  have u := V.alpha
  have tower : Padded P.dom X T w (2*w+z) L (n+1) :=
    ⟨u,spin_alpha u a w,thick_normal u
      (inc.trans (pow_subset_pow_right W.unit (by omega))) keep bound,
      spin_sub u inc w,pad,by omega,h.length,bound⟩
  let Y := tier P.dom X w (n+1) ∪ spin P.dom T w
  refine ⟨X,Y,?_,tower.full le_rfl,?_⟩
  · refine ⟨tower.norm,(spin_base u).trans pad,?_,tower.initial,
      join_alpha (tier_alpha u tower.x _ _) (spin_alpha u alphabet _),
      union_subset (tower.level le_rfl) (pad.trans tower.initial),?_,fun t => tower.lift t⟩
    · unfold Detect at bad
      push Not at bad
      obtain ⟨x,hx,m,ne⟩ := bad
      exact ⟨x,hx,spin_base u (show x ∈ B from mem_filter.mpr ⟨hx,m⟩),ne⟩
    intro y hy
    exact (mem_union.mp hy).elim (all_small h V u inc near y)
      (V.fine_conjugate sub disp rot (by omega) y)
  exact fun H incl stiff ne => tower.persistent incl stiff ne

end Frame
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise commutatorElement
set_option maxHeartbeats 910000
variable {G : Type} [Group G] [DecidableEq G]

def Descent (S : Finset G) (D b w D' : ℕ) (H η : ℝ) : Prop :=
  ∃ X F : Finset G, (gen X).Normal ∧ X ⊆ S^(D/2) ∧
    (∃ x ∈ S^b, x ∈ gen X ∧ x ≠ 1) ∧
    (∀ (Q : Type) (_ : Group Q) (_ : DecidableEq Q) (q : G →* Q), gen X ≤ q.ker →
      log (S.image q).card ≤ w*log 2) ∧
    Alphabet F ∧ (gen F).Normal ∧ F^D' ⊆ S^(D/2) ∧ mass F D' ≤ (1+η)*H ∧
    (Rigid (S := S) (S^D) → gen F ≠ ⊥) ∧
    (ShortChain (S^(D/2)) (gen F) → ShortChain (S^(D/2)) (gen X))
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise commutatorElement
set_option maxHeartbeats 910000
open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

variable {d j q z J e : ℕ}
open Wave
set_option exponentiation.threshold 25000000

namespace Frame
variable (V : Frame W L d C δ)

variable {X Y E : Finset G} {R R' : ℕ} {budget α η μ : ℝ}

theorem as_return (h : Overlap S r P) (top : gen S = ⊤)
    (base : V.Return T X Y z) (fine : Alphabet T)
    (normalY : gen P.dom ≤ Subgroup.normalizer (gen Y))
    (live : ∀ H, P.dom^L ⊆ H → Rigid (S := P.dom) H → gen X ≠ ⊥ → gen Y ≠ ⊥)
    (zp : 0 < z) (zl : z ≤ L)
    (cap : (S^R).card < 2^w*T.card)
    (wide : Alphabet E) (sub : E ⊆ P.dom^2)
    (dense : log S.card ≤ log E.card + η*budget)
    (tiny : ∀ g ∈ E, len (V.O.b g) ≤ μ)
    (small : ((L:ℝ)^22)⁻¹ ≤ μ)
    (room : r*(2*N) ≤ R/2) (volume : mass S R ≤ budget)
    (cost : 2*((2*R'+1:ℕ):ℝ)*μ*δ < 1) :
    Descent S R (r*z) w R' budget η := by
  classical
  have norm := (gen_mono h.sub).trans base.norm
  have normal : (gen X).Normal := Subgroup.normalizer_eq_top_iff.mp (top_unique (top.ge.trans norm))
  let A := E ∪ Y
  have u := V.room
  have rp := h.pos
  have big := V.big
  have rz : r*z ≤ R/2 := (Nat.mul_le_mul_left r (by omega : z ≤ 2*N)).trans room
  have guard : P.dom^L ⊆ S^(R/2) :=
    power_sub h ((Nat.mul_le_mul_left _ (by omega : L ≤ 2*N)).trans room)
  have xi := base.sub.trans guard
  have inside : S*T ⊆ S^R := by
    intro g hg
    obtain ⟨s,hs,x,hx,rfl⟩ := mem_mul.mp hg
    exact mem_power_le h.letters.unit (in_power h.letters.unit hs (le_refl 1))
      (xi (base.keep hx)) (by have : 0 < r*z := Nat.mul_pos rp zp; omega)
  have denseA : log S.card ≤ log A.card + η*budget :=
    dense.trans (add_le_add_left (log_le_log (pos_size wide)
      (Nat.cast_le.mpr (card_le_card subset_union_left))) _)
  have ep := V.O.dp
  have pos : 0 ≤ μ := (by positivity : 0 ≤ ((L:ℝ)^22)⁻¹).trans small
  have enough : ((2*R'+1:ℕ):ℝ)*μ < len V.F.v := by
    by_contra! b
    linarith only [V.F.norm_lower,cost,mul_le_mul_of_nonneg_right b ep]
  have within : A ⊆ P.dom^(2*N) := union_subset
    (sub.trans (pow_subset_pow_right W.unit (by omega)))
    (base.last.trans (pow_subset_pow_right W.unit (by omega)))
  have back : A^(2*R'+1) ⊆ S^(R/2) :=
    (V.F.return_ball within pos (fun g hg =>
      (mem_union.mp hg).elim (tiny g) (fun m => (base.tiny g m).trans small)) enough).trans
      (power_sub h room)
  obtain ⟨x,hx,bx,ne⟩ := base.ne
  have ny : (gen Y).Normal := Subgroup.normalizer_eq_top_iff.mp
    (top_unique (top.ge.trans ((gen_mono h.sub).trans normalY)))
  have withinR : P.dom^L ⊆ S^R := guard.trans (pow_subset_pow_right h.letters.unit (by omega))
  obtain ⟨F,f,fe,bf,fc⟩ := restart_section h.letters (join_alpha wide base.sym)
    (show Y ⊆ A from subset_union_right) back (by omega : R/2 ≤ R) denseA
  refine ⟨X,F,normal,xi,⟨x,power_sub h le_rfl hx,BGT.Gap.letter bx,ne⟩,?_,f,?_,bf,?_,?_,?_⟩
  · intro Q g dec q ker
    exact log_image h.letters fine q ((gen_mono base.keep).trans ker) inside cap
  · rw [fe];exact ny
  · linarith only [fc,volume]
  · intro stiff
    rw [fe]
    apply live _ withinR
    · intro Z sz n
      exact stiff Z sz ((gen_mono h.sub).trans n)
    intro e
    exact ne (Subgroup.mem_bot.mp (e ▸ (show x ∈ gen X from BGT.Gap.letter bx)))
  intro chain
  rw [fe] at chain
  exact base.lift guard chain

end Frame
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise commutatorElement
set_option maxHeartbeats 910000
open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

variable {d j q z J e : ℕ}
open Wave
set_option exponentiation.threshold 25000000

namespace Frame
variable (V : Frame W L d C δ)

variable {R R' i f g : ℕ} {budget α η μ : ℝ}

include V in
theorem separate_or_return (h : Overlap S r P) (top : gen S = ⊤)
    (tower : TowerRoom L w z n) (zp : 2 ≤ z)
    (cap : (S^R).card < 2^i*S.card) (volume : mass S R ≤ budget)
    (ctrl : 1 ≤ C)
    (fine : 4*C+((L:ℝ)^40)⁻¹ ≤ 2^f*((L:ℝ)^40)⁻¹)
    (pc : i+(f*d+f*d^2) ≤ w)
    (spin : r*((2*w+L)*w+L) ≤ R)
    (tp : 0 < t) (coarse : 4*C+t ≤ 2^g*t)
    (dense : ((g*d:ℕ):ℝ)*log 2 ≤ η*budget)
    (tiny : t+2*((L:ℝ)^24)⁻¹ ≤ μ) (small : ((L:ℝ)^22)⁻¹ ≤ μ)
    (room : r*(2*N) ≤ R/2)
    (cost : 2*((2*R'+1:ℕ):ℝ)*μ*δ < 1) :
    V.Detect z ∨ Descent S R (r*z) w R' budget η := by
  have seed := tower.seed_len
  by_cases test : V.Detect z
  · exact Or.inl test
  right
  have lp : 0 < L := by omega
  obtain ⟨T,letter,sub,sz,disp,rot⟩ := V.fine (by positivity) fine
    (by linarith only [fine,ctrl])
  have bound := log_dense_power h sz cap pc
  have one : 1 ≤ (L:ℝ) := by exact_mod_cast lp
  have comp {i j : ℕ} (l : i ≤ j) : ((L:ℝ)^j)⁻¹ ≤ ((L:ℝ)^i)⁻¹ := by
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one l)
  obtain ⟨X,Y,v,norm,live⟩ := V.terminal_kernel tower zp letter sub
    (fun x hx => (disp x hx).trans (by linarith only [comp (by decide : 24 ≤ 40)]))
    (fun x hx => V.Z.near_mono (rot x hx)
      (by linarith only [comp (by decide : 40 ≤ 1600)]))
    ((card_le_card (power_sub h spin)).trans_lt bound) test
  obtain ⟨E,e,u,jump,close⟩ := V.wide tp coarse
  have price := (log_dense h.letters e ((card_le_card h.sub).trans jump)).trans
    (add_le_add_right dense _)
  exact V.as_return h top v letter norm live (by omega) (by omega) bound e u price
    (fun x hx => (close x hx).trans tiny) small room volume cost

end Frame
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise commutatorElement
set_option maxHeartbeats 910000
variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

open BGT.Walks BGT.Spectral BGT.Gap.Power.Test Wave
variable {G : Type} [Group G] [DecidableEq G]
  {S : Finset G} {P : Law G} {N : ℕ}

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)

include h in
theorem make_model (s : Alphabet S) (top : gen S = ⊤)
    (b : mass S R ≤ H) (esc : ∃ x ∈ S^(R/2+1), x ∉ S^(R/2)) :
    ∃ r, r ≤ L ∧ 0 < r ∧ ∃ P : Law G, Overlap S r P ∧
      ∃ (W : Window P ↥(Space P (L^999999997)) (L^999999997))
        (V : Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹)),
        V.Detect L ∨ Descent S R (r*L) L (L^1000003970) H allowance := by
  obtain ⟨r,rp,P,o⟩ := h.overlap s b
  obtain ⟨W,⟨V⟩⟩ := h.estimate o rp b esc
  have pl : r ≤ L := by have := h.init_size; omega
  have lp := h.posL
  refine ⟨r,pl,o.pos,P,o,W,V,?_⟩
  exact V.separate_or_return o top h.tower (by have := h.big; omega) (h.cap_bit s b) b h.one
    h.fine h.fine_size (h.spin_room pl) (by positivity) (h.net 4003 4001 (by decide)) h.dense
    h.tiny h.tiny_last (h.base_room pl) h.return_cost

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise commutatorElement
set_option maxHeartbeats 910000
variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

open Fractional

theorem choose_scale (dp : 0 < R) (big : startAt 100 (10^10) ≤ log R)
    (lo : 10^7*log R ≤ H) (hi : H ≤ price 100 5 (10^10)*(log R)^(5:ℝ)) :
    ∃ m k e L j, ExtendedParameters R m k e L j H := by
  have p := log_nonneg (by exact_mod_cast dp : (1:ℝ) ≤ R)
  obtain ⟨i,l,u⟩ := select_scale (M := 100) le_rfl (by norm_num : (1:ℝ) ≤ 10^10)
    (by norm_num : (0:ℝ) ≤ 4) p big le_rfl
  rw [show (1:ℝ)+4 = 5 by norm_num] at u
  have vp : (0:ℝ) ≤ 4 := by norm_num
  exact ⟨level 100 i,weight 4 i,extended_parameters dp (level_high i le_rfl)
    (Fractional.positive vp i) (weight_count_four le_rfl le_rfl) l lo (hi.trans_lt u)⟩

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
include h

theorem far_return : (4:ℝ)^100*exp (increase*log R) ≤ ((L^1000003970:ℕ):ℝ) := by
  have p := h.lp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_exp,Nat.cast_pow,log_pow,log_pow]
  have a : 100*log 4 ≤ log L := by
    have a : 200 ≤ (e:ℝ) := by
      exact_mod_cast (show 200 ≤ e by have := h.init;have := h.far;omega)
    rw [h.logeq,show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right a two_pos.le]
  unfold increase
  push_cast
  linarith only [a,h.high,h.logp]

theorem far_half (short : r ≤ L) : r*L ≤ R/2 :=
  by
    refine le_trans ?_ (h.base_room short)
    apply Nat.mul_le_mul_left
    have := Nat.le_self_pow (by decide : 999999997 ≠ 0) L
    omega

end ExtendedParameters
end BGT.Gap.Power.Ratio
end
@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise commutatorElement
set_option maxHeartbeats 910000
variable {R m k e L j r : ℕ} {H : ℝ}
set_option exponentiation.threshold 25000000

namespace ExtendedParameters
variable (h : ExtendedParameters R m k e L j H)
open Growth.SmallReserve
include h

theorem ten_root : (L:ℝ)^10 ≤ root R := by
  apply le_of_pow_le_pow_left₀ (show (100:ℕ) ≠ 0 by decide) (nonneg R)
  rw [hundred,← pow_mul]
  have a : L^(10*100) ≤ R := by
    refine le_trans ?_ h.within
    apply Nat.pow_le_pow_right h.lp
    omega
  exact_mod_cast a

theorem large_root : 2 ≤ root R := by
  have z := (le_self_pow₀ h.one (by decide : 10 ≠ 0)).trans h.ten_root
  linarith only [z,h.cast]

theorem small_charge : H+L*log 2 ≤ root R/4 := by
  have a := (pow_le_pow_right₀ h.one (by decide : 2 ≤ 10)).trans h.ten_root
  nlinarith only [h.hle,h.cast,a,
    mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) L) two_high]

theorem far_budget (short : r ≤ L) : ((r*L:ℕ):ℝ) ≤ (R:ℝ)^(98/100:ℝ) := by
  have b : r*L ≤ L^2 := by rw [sq];exact Nat.mul_le_mul_right _ short
  rw [← Growth.SmallReserve.loss]
  refine le_trans (show ((r*L:ℕ):ℝ) ≤ (L:ℝ)^2 by exact_mod_cast b) ?_
  exact ((pow_le_pow_right₀ h.one (by decide : 2 ≤ 10)).trans h.ten_root).trans
    (le_self_pow₀ (by linarith only [h.large_root]) (by decide))

end ExtendedParameters
end BGT.Gap.Power.Ratio
end


/- Growth project. The first example must detect, and a subsequent action must detect or restrict.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.InitialDetection
open BGT.Gap BGT.Gap.Power BGT.Walks Finset Subgroup Real Filter
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 950000
set_option exponentiation.threshold 25000000
open LiftSeries SmallReserve MinimalVolume RestrictInner ActionMarking
variable {G : Type} [Group G] {S E : Finset G}
  {R D b w m k e L j r D' : ℕ} {u v α H : ℝ}
theorem subgroup (h : First S D v α u) (s : Alphabet E) (p : 0 ≤ u) (l : v ≤ u)
    {a : ℝ} (g : 1 ≤ a) (cost : mass E D' ≤ (a*u)^α)
    (room : (4:ℝ)^100*exp (a*u) ≤ D') (sub : E^D' ⊆ S^(D/2)) :
    ShortChain (S^(D/2)) (gen E) := by
  let : DecidableEq (gen E) := Classical.typeDecidableEq _
  have e : Eligible (generators E) D' v α (a*u) :=
    ⟨alphabet s,full_gen _,l.trans (le_mul_of_one_le_left p g),
      by rwa [mass_exact],fresh (mul_nonneg (by linarith) p) room⟩
  have less : ((generators E)^D').card < (S^D).card := by
    rw [ActionMarking.size]
    exact (card_le_card sub).trans_lt h.less
  have f : SeriesAt ((generators E)^(D'/2)) ⊤ := h.applies e less
  have z := f.map (gen E).subtype
  rw [image_pow,back,← MonoidHom.range_eq_map,Subgroup.range_subtype] at z
  exact short_of_series (z.mono ((pow_subset_pow_right s.unit (by omega : D'/2 ≤ D')).trans sub))
    (one_mem_pow h.mark.unit)
end Growth.InitialDetection
end
@[expose] public noncomputable section
namespace Growth.InitialDetection
open BGT.Gap BGT.Gap.Power BGT.Walks Finset Subgroup Real Filter
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 950000
set_option exponentiation.threshold 25000000
open LiftSeries SmallReserve MinimalVolume RestrictInner ActionMarking
variable {G : Type} [Group G] {S E : Finset G}
  {R D b w m k e L j r D' : ℕ} {u v α H : ℝ}
theorem exclude (h : First S D v α u) (lo : 51/25 ≤ α)
    (p : Ratio.ExtendedParameters D m k e L j (u^α)) (short : r ≤ L) (pos : 0 < r)
    (z : Ratio.Descent S D (r*L) L (L^1000003970) (u^α) Ratio.allowance) : False := by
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
    have bound := Ratio.pay up (by norm_num : (0:ℝ) ≤ 1) a (Ratio.pay_return lo)
    simp only [one_mul] at bound
    exact cost.trans bound
  have room : (4:ℝ)^100*exp (Ratio.increase*u) ≤ ((L^1000003970:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.log (by linarith))) (by positivity)).trans
      p.far_return
  have series := series_of_short (back (subgroup h s up h.lower a price room sub))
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
end Growth.InitialDetection
end
@[expose] public noncomputable section
namespace Growth.InitialDetection
open BGT.Gap BGT.Gap.Power BGT.Walks Finset Subgroup Real Filter
open scoped Classical Pointwise commutatorElement
set_option maxHeartbeats 950000
set_option exponentiation.threshold 25000000
open LiftSeries SmallReserve MinimalVolume RestrictInner ActionMarking
variable {G : Type} [Group G] {S E : Finset G}
  {R D b w m k e L j r D' : ℕ} {u v α H : ℝ}
open BGT.Spectral BGT.Gap.Power.Test

theorem detect (h : First S D v α u) (lo : 51/25 ≤ α)
    (p : Ratio.ExtendedParameters D m k e L j (u^α)) :
    ∃ r, r ≤ L ∧ 0 < r ∧ ∃ P : Law G, Ratio.Overlap S r P ∧
      ∃ (W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997))
        (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹)), V.Detect L := by
  have esc : ∃ x ∈ S^(D/2+1), x ∉ S^(D/2) :=
    Finset.not_subset.mp fun s => h.miss (Squared.stable_ball h.mark s)
  obtain ⟨r,pl,rp,P,o,W,V,out⟩ := p.make_model h.mark h.full h.cost esc
  exact ⟨r,pl,rp,P,o,W,V,out.resolve_right (exclude h lo p pl rp)⟩
end Growth.InitialDetection
end
@[expose] public noncomputable section
namespace Growth.ActionDetection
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
theorem rigid (f : Frame l X T τ R A t w U)
    (d : Budget R A t U U') (s : Alphabet S) (b : gen S = ⊤) (i : S ⊆ T) :
    Ratio.Rigid (S := S) T := by
  intro Y sub norm nil
  by_contra ne
  let : (gen Y).Normal := Subgroup.normalizer_eq_top_iff.mp (top_unique (b.ge.trans norm))
  obtain ⟨V,a⟩ := f.section (K := gen Y) d s b i
  obtain ⟨g,hg,h,n⟩ := ActionMarking.point sub ne
  apply f.not_abelian d a hg h n
  intro x hx y hy
  exact commutatorElement_eq_one_iff_commute.mp
    (Subgroup.mem_bot.mp (nil (Subgroup.commutator_mem_commutator hx hy)))
end Growth.ActionDetection
end
@[expose] public noncomputable section
namespace Growth.ActionDetection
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
theorem restrict (f : Frame l X (S^D) τ R A t w U)
    (d : Budget R A t U U') (s : Alphabet S) (b : gen S = ⊤)
    (p : Ratio.ExtendedParameters D m k e L j H)
    (a : Ratio.Descent S D (r*L) L (L^1000003970) H Ratio.allowance) :
    Ready (maxLength R A t) A t w U' (L^1000003970-1) ((1+Ratio.allowance)*H) := by
  obtain ⟨_,F,_,_,_,_,z,n,sub,cost,live,_⟩ := a
  have i : S ⊆ S^D := fun _ hx => in_power s.unit hx p.rad
  have h := live (rigid f d s b i)
  have eq : L^1000003970-1+1 = L^1000003970 := Nat.sub_add_cancel
    (show 0 < L^1000003970 from pow_pos p.lp _)
  apply ActionMarking.reduce f d s b i z h n
  · rw [eq]
    exact sub.trans (pow_subset_pow_right s.unit (by omega))
  rwa [eq]
end Growth.ActionDetection
end
@[expose] public noncomputable section
namespace Growth.ActionDetection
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
open BGT.Spectral BGT.Gap.Power.Test

theorem alternatives [Nontrivial J] (f : Frame l X (S^D) τ R A t w U)
    (d : Budget R A t U U') (a : FiniteExclusion.cost R A t ≤ U)
    (s : Alphabet S) (b : gen S = ⊤)
    (p : Ratio.ExtendedParameters D m k e L j H) (massS : mass S D ≤ H) :
    (∃ r, r ≤ L ∧ 0 < r ∧ ∃ P : Law G, Ratio.Overlap S r P ∧
      ∃ (W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997))
        (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹)), V.Detect L) ∨
    Ready (maxLength R A t) A t w U' (L^1000003970-1) ((1+Ratio.allowance)*H) := by
  obtain ⟨x,hx⟩ := f.open_ball a
  have esc : ∃ x ∈ S^(D/2+1), x ∉ S^(D/2) := by
    apply Finset.not_subset.mp
    intro e
    exact hx (pow_subset_pow_right s.unit (by omega : D/2 ≤ D)
      (Squared.stable_ball s e _ (by rw [b];exact mem_top _)))
  obtain ⟨r,pl,rp,P,o,W,V,z⟩ := p.make_model s b massS esc
  exact z.imp (fun y => ⟨r,pl,rp,P,o,W,V,y⟩) (restrict f d s b p)
end Growth.ActionDetection
end

/- Growth project. The iteration and its length allowance.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BudgetRate
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 640000
set_option exponentiation.threshold 25000000
variable {N M N' H H' u v w a b α β c δ : ℝ}
def rate (β N H : ℝ) : ℝ := H/N^β

def cut : ℝ := 1-1/10^6

theorem cut_pos : 0 < cut := by unfold cut; norm_num
theorem cut_lt : cut < 1 := by unfold cut; norm_num

structure Stage (N H : ℝ) : Prop where
  pos : 0 < N
  base : 10^7*N ≤ H

structure Step (N H N' H' : ℝ) : Prop where
  src : Stage N H
  dst : Stage N' H'
  decrease : rate 3 N' H' ≤ cut*rate 3 N H
  restrict : ∀ β : ℝ, 3 ≤ β → β ≤ 8 → rate β N' H' ≤ rate β N H

theorem Stage.hp (h : Stage N H) : 0 < H :=
  lt_of_lt_of_le (by have := h.pos;positivity) h.base

theorem Stage.cost (h : Stage N H) (β : ℝ) :
    rate β N H ≤ c ↔ H ≤ c*N^β :=
  div_le_iff₀ (rpow_pos_of_pos h.pos _)

theorem Stage.positive (h : Stage N H) (β : ℝ) : 0 < rate β N H :=
  div_pos h.hp (rpow_pos_of_pos h.pos _)

theorem pay (s : Stage N H) (d : Stage N' H')
    (p : 0 < a) (u : 0 ≤ b) (bp : 0 ≤ β)
    (z : a*N ≤ N') (t : H' ≤ b*a^β*H) :
    rate β N' H' ≤ b*rate β N H := by
  have pos := s.pos
  apply (d.cost β).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) z bp)
    (mul_nonneg u (s.positive β).le))
  rw [mul_rpow p.le pos.le,rate]
  convert t using 1
  have c := rpow_pos_of_pos pos β
  field_simp
end Growth.BudgetRate
end
@[expose] public noncomputable section
namespace Growth.BudgetRate
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 640000
set_option exponentiation.threshold 25000000
variable {N M N' H H' u v w a b α β c δ : ℝ}
theorem rising (s : Stage N H) (p : 1 ≤ a)
    (z : a*N ≤ N') (t : H' ≤ cut*a^(3:ℝ)*H)
    (base : 10^7*N' ≤ H') : Step N H N' H' := by
  have pp : 0 < a := by linarith
  have d := Stage.mk ((mul_pos pp s.pos).trans_le z) base
  refine ⟨s,d,pay s d pp cut_pos.le (by norm_num) z t,?_⟩
  intro β b _
  have u := rpow_le_rpow_of_exponent_le p b
  have f : H' ≤ 1*a^β*H := t.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul cut_lt.le u (by positivity) (by norm_num)) s.hp.le)
  simpa only [one_mul] using pay s d pp (by norm_num : (0:ℝ) ≤ 1) (by linarith) z f

theorem falling (s : Stage N H) (pp : 0 < a) (p : a ≤ 1)
    (z : a*N ≤ N') (t : H' ≤ cut*a^(8:ℝ)*H)
    (base : 10^7*N' ≤ H') : Step N H N' H' := by
  have d := Stage.mk ((mul_pos pp s.pos).trans_le z) base
  have est (β : ℝ) (l : 3 ≤ β) (h : β ≤ 8) : rate β N' H' ≤ cut*rate β N H := by
    have u := rpow_le_rpow_of_exponent_ge pp p h
    exact pay s d pp cut_pos.le (by linarith) z
      (t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u cut_pos.le) s.hp.le))
  refine ⟨s,d,est _ le_rfl (by norm_num),?_⟩
  exact fun β lo hi => (est _ lo hi).trans (mul_le_of_le_one_left (s.positive _).le cut_lt.le)
end Growth.BudgetRate
end
@[expose] public noncomputable section
namespace Growth.BudgetRate
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 640000
set_option exponentiation.threshold 25000000
variable {N M N' H H' u v w a b α β c δ : ℝ}
def improve : ℝ := 1+3964/10^9

theorem returning (s : Stage N H) (z : improve*N ≤ N')
    (upper : N' ≤ (1+3970/10^9)*N) (cost : H' ≤ (1+Ratio.allowance)*H) :
    Step N H N' (max (10^7*N') H') := by
  have h : (1+Ratio.allowance) ≤ cut*improve^(3:ℝ) := by
    unfold Ratio.allowance cut improve
    norm_num
  refine rising s (by unfold improve; norm_num : 1 ≤ improve) z
    (max_le ?_ (cost.trans (mul_le_mul_of_nonneg_right h s.hp.le))) (le_max_left _ _)
  have p := s.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h s.hp.le)
  unfold Ratio.allowance
  linarith only [upper,p,s.base]

theorem halves (s : Stage N H) (z : 93/100*N ≤ N') (upper : N' ≤ N)
    (cost : H' ≤ H/2+50) (large : 10^9 ≤ N) (square : N^2 ≤ H) :
    Step N H N' (max (10^7*N') H') := by
  have h : (51:ℝ)/100 ≤ cut*(93/100:ℝ)^(8:ℝ) := by
    unfold cut
    norm_num
  refine falling s (by norm_num : (0:ℝ) < 93/100) (by norm_num) z ?_ (le_max_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h s.hp.le)
  apply max_le
  · nlinarith only [square,upper,large]
  linarith only [cost,s.base,large]

theorem tiny (s : Stage N H) (z : 10^11*N' ≥ N)
    (upper : N' ≤ N) (budget : 10^100*N ≤ H) (cost : 10^90*H' ≤ H) :
    Step N H N' (max (10^7*N') H') := by
  have h : (1:ℝ)/10^90 ≤ cut*(1/10^11:ℝ)^(8:ℝ) := by
    unfold cut
    norm_num
  refine falling s (by norm_num : (0:ℝ) < 1/10^11) (by norm_num)
    (by linarith only [z]) ?_ (le_max_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h s.hp.le)
  apply max_le
  · linarith only [budget,upper,s.pos]
  linarith only [cost]
end Growth.BudgetRate
end
@[expose] public noncomputable section
namespace Growth.StoppingTime
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 640000
set_option exponentiation.threshold 25000000
variable {N M N' H H' u v w a b α β c δ : ℝ}
open BudgetRate
variable {B : ℝ} {i j : ℕ}
def limit (B : ℝ) := ⌈4000000*log B⌉₊

theorem price (p : 0 < B) (h : limit B ≤ i) : cut^i*B^2 ≤ 1/B^2 := by
  have a : 4000000*log B ≤ (i:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h)
  have z : cut ≤ exp (-1/10^6) := by
    unfold cut
    linarith only [add_one_le_exp (-1/10^6)]
  have b := pow_le_pow_left₀ cut_pos.le z i
  rw [← exp_nat_mul] at b
  apply (le_div_iff₀ (by positivity : 0 < B^2)).mpr
  rw [mul_assoc,← pow_add,show 2+2 = 4 by decide]
  refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ B^4)).trans ?_
  rw [← exp_log p,← exp_nat_mul,← exp_add]
  apply exp_le_one_iff.mpr
  push_cast
  linarith only [a]

theorem bottom (s : Stage N H) (a : N ≤ B) : 1/B^2 < rate 3 N H := by
  have p := s.pos
  have q := p.trans_le a
  have k := pow_le_pow_left₀ p.le a 2
  refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) k) ?_
  unfold BudgetRate.rate
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast,div_lt_div_iff₀ (by positivity)
    (by positivity),one_mul,pow_succ']
  exact mul_lt_mul_of_pos_right (by linarith only [s.base,p]) (by positivity)

theorem top (s : Stage N H) (a : N ≤ B) (h : H ≤ N^5) : rate 3 N H ≤ B^2 := by
  apply le_trans _ (pow_le_pow_left₀ s.pos.le a 2)
  rw [s.cost,show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast,← pow_add]
  exact h
end Growth.StoppingTime
end
@[expose] public noncomputable section
namespace Growth.StoppingTime
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 640000
set_option exponentiation.threshold 25000000
variable {N M N' H H' u v w a b α β c δ : ℝ}
open BudgetRate
variable {B : ℝ} {i j : ℕ}
structure Track (B M u iN iH : ℝ) (i : ℕ) : Prop where
  stage : Stage iN iH
  bounded : iN ≤ B
  controlled : ∀ β : ℝ, 3 ≤ β → β ≤ 8 → rate β iN iH ≤ rate β M u
  spent : rate 3 iN iH ≤ cut^i*B^2

theorem start (s : Stage N H) (a : N ≤ B) (h : H ≤ N^5) :
    Track B N H N H 0 :=
  ⟨s,a,fun _ _ _ => le_rfl,by simpa only [pow_zero,one_mul] using top s a h⟩

theorem Track.advance (s : Track B M u N H i)
    (t : Step N H N' H') (a : N' ≤ B) : Track B M u N' H' (i+1) := by
  refine ⟨t.dst,a,fun β l h => (t.restrict β l h).trans (s.controlled β l h),?_⟩
  rw [pow_succ',mul_assoc]
  exact t.decrease.trans (mul_le_mul_of_nonneg_left s.spent cut_pos.le)

theorem Track.finite (s : Track B M u N H i) : i < limit B := by
  by_contra! e
  exact (bottom s.stage s.bounded).not_ge
    (s.spent.trans (price (s.stage.pos.trans_le s.bounded) e))

theorem Track.applies (s : Track B M u N H i) (p : Stage M u)
    (l : 3 ≤ β) (h : β ≤ 8) (t : u ≤ c*M^β) : H ≤ c*N^β :=
  (s.stage.cost β).mp ((s.controlled β l h).trans ((p.cost β).mpr t))
end Growth.StoppingTime
end
@[expose] public noncomputable section
namespace Growth.StoppingTime
open BGT.Gap BGT.Gap.Power Finset Real Filter
open scoped Classical Pointwise
set_option maxHeartbeats 640000
set_option exponentiation.threshold 25000000
variable {N M N' H H' u v w a b α β c δ : ℝ}
open BudgetRate
variable {B : ℝ} {i j : ℕ}
theorem Track.floor (s : Track B M u N H i) (p : Stage M u)
    (l : 0 < a) (t : a^7*u ≤ M^8) : a ≤ N := by
  have r : rate 8 M u ≤ 1/a^7 := by
    rw [p.cost,show (8:ℝ) = ↑(8:ℕ) by norm_num,rpow_natCast,one_div,
      ← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact t
  have v := (s.stage.cost 8).mp ((s.controlled 8 (by norm_num) le_rfl).trans r)
  have n := s.stage.pos
  rw [show (8:ℝ) = ↑(8:ℕ) by norm_num,rpow_natCast,one_div,
    ← div_eq_inv_mul,le_div_iff₀ (by positivity)] at v
  have z : N*a^7 ≤ N*N^7 := by
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (by linarith only [s.stage.base,n] : N ≤ H)
      (by positivity)).trans v
  exact le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) n.le ((mul_le_mul_iff_right₀ n).mp z)

theorem finish {P : Prop} {F : ℕ → ℝ → ℝ → Prop}
    (s : Stage M u) (a : M ≤ B) (h : u ≤ M^5)
    (startF : F 0 M u)
    (step : ∀ i N H, Track B M u N H i → F i N H →
        P ∨ ∃ N' H', Step N H N' H' ∧ N' ≤ B ∧ F (i+1) N' H') : P := by
  by_contra ne
  have adv (i : ℕ) : ∃ N H, Track B M u N H i ∧ F i N H := by
    induction i with
    | zero => exact ⟨M,u,start s a h,startF⟩
    | succ i ih =>
      obtain ⟨N,H,t,f⟩ := ih
      obtain ⟨N',H',k,b,g⟩ := (step i N H t f).resolve_left ne
      exact ⟨N',H',t.advance k b,g⟩
  obtain ⟨N,H,t,_⟩ := adv (limit B)
  exact (lt_irrefl _ t.finite)
end Growth.StoppingTime
end
@[expose] public noncomputable section
namespace Growth.RestrictionBudget
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LengthSections TransferData ActionMarking StoppingTime
variable {A t w K i j N r s : ℕ} {u : ℝ}
def depth (t : ℕ) := 4*limit t+8
def length (A t : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => maxLength (length A t j) A t

def cap (A t : ℕ) := (4*(t+1))^(depth t)*A
def charge (A t : ℕ) := 2*(cap A t*t)
def cost (A t : ℕ) := FiniteExclusion.cost (cap A t) A t
def left (A t w i : ℕ) := w-i*charge A t
def total (A t : ℕ) := cost A t+depth t*charge A t

structure Fits (A t w : ℕ) : Prop where
  pos : 0 < A
  bound : total A t ≤ w

theorem length_le (ap : 0 < A) (i : ℕ) :
    length A t i ≤ (4*(t+1))^i*A := by
  induction i with
  | zero => simp [length];omega
  | succ i ih =>
    have m : A ≤ (4*(t+1))^i*A := Nat.le_mul_of_pos_left _ (by positivity)
    rw [length,maxLength,pow_succ',mul_assoc]
    nlinarith only [ih,m,Nat.mul_le_mul_left t m,Nat.zero_le (t*A)]

theorem short (f : Fits A t w) (p : i ≤ depth t) : length A t i ≤ cap A t :=
  (length_le f.pos i).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega) p))

theorem room (f : Fits A t w) (p : i ≤ depth t) :
    cost A t+i*charge A t ≤ w :=
  (Nat.add_le_add_left (Nat.mul_le_mul_right _ p) _).trans f.bound

theorem remaining (f : Fits A t w) (p : i ≤ depth t) :
    cost A t ≤ left A t w i := Nat.le_sub_of_add_le (room f p)
end Growth.RestrictionBudget
end
@[expose] public noncomputable section
namespace Growth.RestrictionBudget
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LengthSections TransferData ActionMarking StoppingTime
variable {A t w K i j N r s : ℕ} {u : ℝ}
theorem inner (f : Fits A t w) (p : i ≤ depth t) :
    FiniteExclusion.cost (length A t i) A t ≤ left A t w i := by
  refine le_trans ?_ (remaining f p)
  unfold cost FiniteExclusion.cost
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (short f p) _))

theorem unit (f : Fits A t w) : A ≤ w := by
  have v := remaining f (Nat.zero_le _)
  simp only [left,zero_mul,Nat.sub_zero,cost,FiniteExclusion.cost] at v
  have p := Nat.le_mul_of_pos_left (cap A t + 2*A)
    (by omega : 0 < 16*t*(t+1)+1)
  omega

theorem enough (f : Fits A t w) (p : i+1 ≤ depth t) :
    Budget (length A t i) A t (left A t w i) (left A t w (i+1)) := by
  have b := room f p
  rw [Nat.succ_mul] at b
  have m : 2*(length A t i*t) ≤ charge A t :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (short f (by omega)))
  constructor
  · unfold left
    rw [Nat.succ_mul]
    omega
  have c := inner f p
  rw [length] at c
  unfold FiniteExclusion.cost at c
  have v := Nat.le_mul_of_pos_left (maxLength (length A t i) A t+2*A)
    (by omega : 0 < 16*t*(t+1)+1)
  omega

def Valid (A t w i N : ℕ) (u : ℝ) :=
  Ready (length A t i) A t w (left A t w i) N u
end Growth.RestrictionBudget
end
@[expose] public noncomputable section
namespace Growth.RestrictionBudget
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
set_option maxHeartbeats 750000
open LengthSections TransferData ActionMarking StoppingTime
variable {A t w K i j N r s : ℕ} {u : ℝ}
theorem strict (f : Fits A t w) (p : i ≤ depth t) (v : Valid A t w i N u) :
    N < 2^t := by
  obtain ⟨J,gj,G,gg,l,X,τ,S,j,s,b,h,_⟩ := v
  let := j
  obtain ⟨x,out⟩ := h.open_ball (inner f p)
  have a (n : ℕ) (k : n ≤ N) : n ≤ (S^n).card := by
    induction n with
    | zero => omega
    | succ n ih =>
      have m : ¬∀ y ∈ gen S, y ∈ S^n := by
        intro z
        exact out (pow_subset_pow_right s.unit (by omega : n ≤ N)
          (z x (by rw [b];exact Subgroup.mem_top _)))
      exact lt_of_le_of_lt (ih (by omega)) (strict_card s (by omega : n < n+1) m)
  exact (a N le_rfl).trans_lt h.size

theorem bounded (f : Fits A t w) (p : i ≤ depth t) (v : Valid A t w i N u)
    (pos : 0 < N) : log N ≤ t := by
  have a : (N:ℝ) ≤ 2^t := by exact_mod_cast (strict f p v).le
  have b := log_le_log (Nat.cast_pos.mpr pos) a
  rw [log_pow] at b
  exact b.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]))
end Growth.RestrictionBudget
end

/- Growth project. Returning or splitting the marked ball.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.ChangeRadius
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
open BudgetRate RestrictionBudget LengthSections
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
variable {D m k e L j i A t w : ℕ} {H : ℝ}
variable (p : Ratio.ExtendedParameters D m k e L j H)
include p

theorem pos : 0 < log D := by linarith only [p.logp,p.low]

theorem before : Stage (log D) H := ⟨pos p,p.lower⟩

theorem plus : 0 < L^1000003970 - 1 := by
  have a := Nat.le_self_pow (by decide : 1000003970 ≠ 0) L
  have b := p.big
  omega

theorem increase :
    improve*log D ≤ log (↑(L^1000003970-1:ℕ):ℝ) := by
  have n := pos p
  have h : improve ≤ Ratio.increase := by unfold improve Ratio.increase;norm_num
  have le := p.far_return
  have l := plus p
  apply (le_log_iff_exp_le (Nat.cast_pos.mpr l)).mpr
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h n.le)).trans ?_
  rw [Nat.cast_sub (by omega : 1 ≤ L^1000003970),Nat.cast_one]
  have q := exp_nonneg (Ratio.increase*log D)
  have r := Real.add_one_le_exp (Ratio.increase*log D)
  have m := mul_nonneg (show 0 ≤ Ratio.increase by unfold Ratio.increase;norm_num) n.le
  linarith only [le,q,r,m]

theorem ceiling :
    log (↑(L^1000003970-1:ℕ):ℝ) ≤ (1+3970/10^9)*log D := by
  have b := log_le_log (Nat.cast_pos.mpr (plus p))
    (Nat.cast_le.mpr (Nat.sub_le (L^1000003970) 1))
  rw [Nat.cast_pow,log_pow] at b
  push_cast at b
  linarith only [p.low,b]

theorem returned :
    Step (log D) H (log (↑(L^1000003970-1:ℕ):ℝ))
      (max (10^7*log (↑(L^1000003970-1:ℕ):ℝ)) ((1+Ratio.allowance)*H)) :=
  returning (before p) (increase p) (ceiling p) le_rfl
end Growth.ChangeRadius
end
@[expose] public noncomputable section
namespace Growth.ChangeRadius
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
open BudgetRate RestrictionBudget LengthSections
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
variable {D m k e L j i A t w : ℕ} {H : ℝ}
variable (p : Ratio.ExtendedParameters D m k e L j H)
include p

theorem log_middle :
    93/100*log D ≤ log (↑(L^940000000:ℕ):ℝ) ∧ log (↑(L^940000000:ℕ):ℝ) ≤ log D := by
  rw [Nat.cast_pow,log_pow]
  push_cast
  constructor <;> linarith only [p.low,p.high,p.logp]

theorem middle : 0 < L^940000000 := pow_pos p.lp _

theorem shorter (large : 10^9 ≤ log D) (square : (log D)^2 ≤ H) :
    Step (log D) H (log (↑(L^940000000:ℕ):ℝ))
      (max (10^7*log (↑(L^940000000:ℕ):ℝ)) (H/2+50)) :=
  halves (before p) (log_middle p).1 (log_middle p).2 le_rfl large square

theorem time : 2*L*L^940000000 ≤ L^945000000 := by
  have h : 2 ≤ L := by have := p.big;omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans ?_
  rw [← sq,← pow_add]
  apply Nat.pow_le_pow_right p.lp
  omega

theorem room : L*(3*(L^940000000+1))+1 ≤ D := by
  have q := Nat.le_mul_of_pos_right L (middle p)
  have a : L*(3*(L^940000000+1))+1 ≤ 7*(L*L^940000000) := by
    have := p.lp
    nlinarith only [this,q]
  refine a.trans ?_
  refine (Nat.mul_le_mul_right _ (by have := p.big;omega : 7 ≤ L)).trans ?_
  rw [← pow_succ',← pow_succ']
  refine le_trans ?_ p.within
  apply Nat.pow_le_pow_right p.lp
  omega

omit p in
theorem reach (L : ℕ) : L ≤ L^945000000 := by apply Nat.le_self_pow;omega

theorem enough : L^945000000 ≤ D :=
  by
    refine le_trans ?_ p.within
    apply Nat.pow_le_pow_right p.lp
    omega
end Growth.ChangeRadius
end
@[expose] public noncomputable section
namespace Growth.DoubleMove
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
open BudgetRate RestrictionBudget LengthSections
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
variable {D m k e L j i A t w : ℕ} {H : ℝ}

open ActionMarking TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ}
  {X : Finset J} {τ : G →* MulAut J}
def Split (S : Finset G) (L : ℕ) : Prop :=
  ∃ (M : Subgroup G) (_n : M.Normal) (P Q : Finset M),
    gen (KernelChoice.letters S M L) = ⊤ ∧ P ⊆ KernelChoice.letters S M L ∧
    Q ⊆ KernelChoice.letters S M L ∧ (gen P).Normal ∧ (gen Q).Normal ∧
    gen P ≠ ⊥ ∧ gen Q ≠ ⊥ ∧ (∀ x ∈ gen P, ∀ y ∈ gen Q, Commute x y)

def Move (A t w i D : ℕ) (H : ℝ) :=
  ∃ (j n : ℕ) (h : ℝ), i ≤ j ∧ j ≤ i+2 ∧ 0 < n ∧
    Step (log D) H (log n) h ∧ Valid A t w j n h

theorem adjusted {H' : ℝ} (v : Valid A t w i D H) (le : H ≤ H') :
    Valid A t w i D H' := by
  obtain ⟨J,g,G,b,l,X,τ,S,u,a,e,f,k⟩ := v
  exact ⟨J,g,G,b,l,X,τ,S,u,a,e,f,k.trans le⟩

theorem reduced (p : Ratio.ExtendedParameters D m k e L j H)
    (v : Valid A t w (i+1) (L^1000003970-1) ((1+Ratio.allowance)*H)) :
    Move A t w i D H :=
  ⟨i+1,_,_,by omega,by omega,ChangeRadius.plus p,ChangeRadius.returned p,
    adjusted v (le_max_right _ _)⟩
end Growth.DoubleMove
end
@[expose] public noncomputable section
namespace Growth.DoubleMove
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
open BudgetRate RestrictionBudget LengthSections
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
variable {D m k e L j i A t w : ℕ} {H : ℝ}

open ActionMarking TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ}
  {X : Finset J} {τ : G →* MulAut J}
theorem double (p : Ratio.ExtendedParameters D m k e L j H)
    (s : Alphabet S) (top : gen S = ⊤)
    (f : Frame l X (S^D) τ (length A t i) A t w (left A t w i))
    (fit : Fits A t w) (dep : i+2 ≤ depth t) (pair : Split S L)
    (cost : mass S D ≤ H) (large : 10^9 ≤ log D) (square : (log D)^2 ≤ H) :
    Move A t w i D H := by
  obtain ⟨K,n,P,Q,full,u,v,a,b,c,d,comm⟩ := pair
  let := n
  have x := enough fit (by omega : i+1 ≤ depth t)
  have y := enough fit (i := i+1) dep
  rw [length] at y
  have z := TwoRestrictions.halve (m := D) f x y s top full u v a b c d comm
    (pow_subset_pow_right s.unit ((ChangeRadius.time p).trans (ChangeRadius.enough p)))
    (pow_subset_pow_right s.unit ((ChangeRadius.reach L).trans (ChangeRadius.enough p)))
    (by have := p.big;omega) (ChangeRadius.room p)
  refine ⟨i+2,_,_,by omega,le_rfl,ChangeRadius.middle p,ChangeRadius.shorter p large square,?_⟩
  apply adjusted (H := mass S D/2+50) _ ((show mass S D/2+50 ≤ H/2+50 by
    linarith only [cost]).trans (le_max_right _ _))
  exact z
end Growth.DoubleMove
end
@[expose] public noncomputable section
namespace Growth.DoubleMove
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
open BudgetRate RestrictionBudget LengthSections
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
variable {D m k e L j i A t w : ℕ} {H : ℝ}

open ActionMarking TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ}
  {X : Finset J} {τ : G →* MulAut J}
open BGT.Spectral BGT.Gap.Power.Test BGT.Walks

def Model (S : Finset G) (L j : ℕ) :=
  ∃ r, r ≤ L ∧ 0 < r ∧ ∃ P : Law G, Ratio.Overlap S r P ∧
    ∃ (W : Window P ↥(Ratio.Space P (L^999999997)) (L^999999997))
      (V : Ratio.Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹)), V.Detect L

theorem choose [Nontrivial J] (p : Ratio.ExtendedParameters D m k e L j H)
    (s : Alphabet S) (top : gen S = ⊤)
    (f : Frame l X (S^D) τ (length A t i) A t w (left A t w i))
    (fit : Fits A t w) (dep : i+1 ≤ depth t) (cost : mass S D ≤ H) :
    Model S L j ∨ Move A t w i D H := by
  have d := enough fit dep
  rcases ActionDetection.alternatives f d (inner fit (by omega)) s top p cost with a|z
  · exact Or.inl a
  exact Or.inr (reduced p z)

theorem bounded (fit : Fits A t w) (dep : i+2 ≤ depth t)
    (h : Move A t w i D H) :
    ∃ (j n : ℕ) (h : ℝ), i ≤ j ∧ j ≤ i+2 ∧ 0 < n ∧
      Step (log D) H (log n) h ∧ log n ≤ (t:ℝ) ∧ Valid A t w j n h := by
  obtain ⟨j,n,h,b,c,d,z,v⟩ := h
  exact ⟨j,n,h,b,c,d,z,RestrictionBudget.bounded fit (by omega) v d,v⟩
end Growth.DoubleMove
end
@[expose] public noncomputable section
namespace Growth.OuterMove
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
open BudgetRate RestrictionBudget LengthSections
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
variable {D m k e L j i A t w : ℕ} {H : ℝ}

open ActionMarking TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ}
  {X : Finset J} {τ : G →* MulAut J}
open DoubleMove MinimalVolume SmallReserve
variable {u v α : ℝ} {Y : Finset G} {n : ℕ}
structure Initial (S : Finset G) (D : ℕ) (u v α : ℝ) (A t w : ℕ) : Prop where
  original : First S D v α u
  big : 100 ≤ v
  small : volume S D ≤ root D/4
  half : w ≤ D/2
  budget : (w:ℝ) ≤ (D:ℝ)^(98/100:ℝ)
  pos : 0 < t
  count : (S^D).card < 2^t
  room : w*t ≤ D
  fit : Fits A t w

theorem Initial.frame (h : Initial S D u v α A t w) :
    Frame (OriginalAction.length h.original.mark h.original.full)
      S (S^A) MulAut.conj (length A t 0) A t w (left A t w 0) := by
  have a := h.original
  have le := unit h.fit
  have bp := h.fit.pos
  have blocked := OuterObstruction.blocked a (OuterObstruction.size a h.big) h.small
    (by omega : 1 ≤ w) h.half h.budget
  simpa only [length,left,zero_mul,Nat.sub_zero] using
    OriginalAction.start a.mark a.full blocked h.pos h.count h.room le
end Growth.OuterMove
end
@[expose] public noncomputable section
namespace Growth.OuterMove
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
open BudgetRate RestrictionBudget LengthSections
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
variable {D m k e L j i A t w : ℕ} {H : ℝ}

open ActionMarking TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ}
  {X : Finset J} {τ : G →* MulAut J}
open DoubleMove MinimalVolume SmallReserve
variable {u v α : ℝ} {Y : Finset G} {n : ℕ}
theorem double (p : Ratio.ExtendedParameters D m k e L j (u^α))
    (h : Initial S D u v α (L^945000000) t w) (pair : Split S L)
    (large : 10^9 ≤ log D) (square : (log D)^2 ≤ u^α) :
    Move (L^945000000) t w 0 D (u^α) := by
  obtain ⟨K,n,P,Q,full,a,b,c,d,n₁,n₂,comm⟩ := pair
  let := n
  have x := enough h.fit (i := 0) (by unfold depth;omega)
  have y := enough h.fit (i := 1) (by unfold depth;omega)
  rw [length] at y
  have s := h.original.mark
  have z := TwoRestrictions.halve (m := D) h.frame x y s h.original.full
    full a b c d n₁ n₂ comm
    (pow_subset_pow_right s.unit (ChangeRadius.time p))
    (pow_subset_pow_right s.unit (ChangeRadius.reach L))
    (by have := p.big;omega) (ChangeRadius.room p)
  refine ⟨2,_,_,by decide,le_rfl,ChangeRadius.middle p,ChangeRadius.shorter p large square,?_⟩
  apply adjusted (H := mass S D/2+50) _ ((show mass S D/2+50 ≤ u^α/2+50 by
    linarith only [h.original.cost]).trans (le_max_right _ _))
  exact z
end Growth.OuterMove
end
@[expose] public noncomputable section
namespace Growth.OuterMove
open BGT.Gap BGT.Gap.Power Finset Real
open scoped Classical Pointwise
open BudgetRate RestrictionBudget LengthSections
set_option maxHeartbeats 900000
set_option exponentiation.threshold 25000000
variable {D m k e L j i A t w : ℕ} {H : ℝ}

open ActionMarking TransferData
variable {G J : Type} [Group G] [Group J] {S : Finset G} {l : J → ℕ}
  {X : Finset J} {τ : G →* MulAut J}
open DoubleMove MinimalVolume SmallReserve
variable {u v α : ℝ} {Y : Finset G} {n : ℕ}
theorem reduce {T : Finset G} (s : Alphabet S) (top : gen S = ⊤)
    (f : Frame l X T τ (length A t i) A t w (left A t w i))
    (incl : S ⊆ T) (fit : Fits A t w) (dep : i+1 ≤ depth t)
    (y : Alphabet Y) (ny : gen Y ≠ ⊥) (norm : (gen Y).Normal)
    (sub : Y^n ⊆ T) (np : 0 < n) :
    Valid A t w (i+1) (n-1) (mass Y n) := by
  have p : n-1+1 = n := Nat.sub_add_cancel np
  apply ActionMarking.reduce f (enough fit dep) s top incl y ny norm
  · rwa [p]
  rw [p]

theorem initial (h : Initial S D u v α A t w)
    (y : Alphabet Y) (ny : gen Y ≠ ⊥) (norm : (gen Y).Normal)
    (sub : Y^n ⊆ S^A) (np : 0 < n) :
    Valid A t w 1 (n-1) (mass Y n) :=
  reduce h.original.mark h.original.full h.frame
    (fun _ hx => BGT.Walks.in_power h.original.mark.unit hx h.fit.pos)
    h.fit (by unfold depth;omega) y ny norm sub np
end Growth.OuterMove
end

/- Growth project. Short generating lists and normal subgroups in the ambient metric.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.NormalLists
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
open KernelCover LengthSections SeriesTransfer
set_option maxHeartbeats 960000
set_option maxRecDepth 2700
variable {G : Type} [Group G] {K H N : Subgroup G} {S X V Z P Q B : Finset G}
  {L : G → ℕ} {x y z v : G} {w n k R r t D i : ℕ}
theorem small (m : Room L B w t) (h : SeriesTransfer.Short L w S) :
    ∃ U ⊆ S, U.card < t ∧ gen U = gen S := by
  by_contra! bad
  have aux (i : ℕ) (hi : i ≤ t) : ∃ U ⊆ S, U.card ≤ i ∧
      ∃ F : Finset G, (∀ x ∈ F, x ∈ gen U) ∧ (∀ x ∈ F, L x ≤ w*i) ∧ F.card = 2^i := by
    induction i with
    | zero =>
      exact ⟨∅,empty_subset _,by simp,{1},by simp,by simp [m.metric.one],by simp⟩
    | succ i ih =>
      obtain ⟨T,a,b,F,u,q,c⟩ := ih (by omega)
      obtain ⟨x,hx,out⟩ : ∃ x ∈ S, x ∉ gen T := by
        by_contra! no
        exact bad T a (by omega) (le_antisymm (gen_mono a) (gen_le.mpr no))
      have l := gen_mono (subset_insert x T)
      refine ⟨insert x T,insert_subset hx a,(card_insert_le ..).trans (by omega),
        F ∪ F.image (fun y => x*y),?_,?_,?_⟩
      · intro z hz
        rcases mem_union.mp hz with s|s
        · exact l (u _ s)
        obtain ⟨y,hy,rfl⟩ := mem_image.mp s
        exact (gen _).mul_mem (BGT.Gap.letter (mem_insert_self ..)) (l (u _ hy))
      · intro z hz
        rw [Nat.mul_succ]
        rcases mem_union.mp hz with s|s
        · exact (q _ s).trans (Nat.le_add_right _ _)
        obtain ⟨y,hy,rfl⟩ := mem_image.mp s
        linarith only [h _ hx,q _ hy,m.metric.mul x y]
      rw [extend_code out u,c,pow_succ']
  obtain ⟨_,_,_,F,_,b,c⟩ := aux t le_rfl
  have sub : F ⊆ B := fun x hx => m.ball _ (b _ hx)
  exact (not_le.mpr m.count) (c ▸ card_le_card sub)

theorem generated (room : Room L B w t)
    (a : Alphabet X) (h : SeriesTransfer.Short L R X) (v : SeriesTransfer.Short L r V)
    (bound : r+2*(R*t) ≤ w) :
    gen X ≤ normalizer (gen (spin X V t)) := by
  have m (i : ℕ) (hi : i ≤ t) (x : G) (hx : x ∈ spin X V i) : L x ≤ w := by
    obtain ⟨g,hg,y,hy,rfl⟩ := mem_spin.mp hx
    exact (spin_bound room.metric h v hi g hg y hy).trans bound
  obtain ⟨i,p,q⟩ := stabilizes room (spin X V) (fun i _ => spin_mono a (Nat.le_succ i)) m
  have b := spin_normalizes a q
  have u : gen (spin X V t) ≤ gen (spin X V i) := by
    apply gen_le.mpr
    intro x hx
    obtain ⟨g,hg,y,hy,rfl⟩ := mem_spin.mp hx
    exact conjugate_mem (b (BGT.Gap.word hg)) (BGT.Gap.letter (spin_base a hy))
  rw [le_antisymm u (gen_mono (spin_mono a p.le))]
  exact b
end Growth.NormalLists
end
@[expose] public noncomputable section
namespace Growth.NormalLists
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
open KernelCover LengthSections SeriesTransfer
set_option maxHeartbeats 960000
set_option maxRecDepth 2700
variable {G : Type} [Group G] {K H N : Subgroup G} {S X V Z P Q B : Finset G}
  {L : G → ℕ} {x y z v : G} {w n k R r t D i : ℕ}
def lift (H : Subgroup G) (S : Finset G) :=
  S.preimage H.subtype (fun _ _ _ _ e => Subtype.ext e)

theorem lifted (h : gen S ≤ H) : (gen (lift H S)).map H.subtype = gen S := by
  rw [←gen_image]
  congr 1
  ext x
  constructor
  · intro m
    obtain ⟨u,b,rfl⟩ := mem_image.mp m
    exact mem_preimage.mp b
  intro m
  exact mem_image.mpr ⟨⟨x,h (BGT.Gap.letter m)⟩,mem_preimage.mpr m,rfl⟩

theorem lift_mem (h : gen S ≤ H) (x : H) : x ∈ gen (lift H S) ↔ x.val ∈ gen S := by
  rw [←lifted h]
  constructor
  · exact fun p => ⟨_,p,rfl⟩
  rintro ⟨y,p,e⟩
  exact Subtype.ext e ▸ p

theorem lift_normal (h : gen S ≤ H) (n : H ≤ normalizer (gen S)) :
    (gen (lift H S)).Normal := by
  constructor
  intro x hx y
  exact (lift_mem h _).mpr (conjugate_mem (n y.prop) ((lift_mem h _).mp hx))

theorem lift_ne (h : gen S ≤ H) (ne : gen S ≠ ⊥) : gen (lift H S) ≠ ⊥ := by
  intro e
  have p := lifted h
  rw [e,Subgroup.map_bot] at p
  exact ne p.symm

theorem lift_sub (p : P ⊆ S^n) : lift H P ⊆ KernelChoice.letters S H n :=
  fun _ x => KernelChoice.mem.mpr (p (mem_preimage.mp x))

theorem full (p : X ⊆ S^n) : gen (KernelChoice.letters S (gen X) n) = ⊤ := by
  apply top_unique
  intro x _
  exact gen_mono (lift_sub p) ((lift_mem le_rfl x).mpr x.prop)
end Growth.NormalLists
end
@[expose] public noncomputable section
namespace Growth.NormalLists
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
open KernelCover LengthSections SeriesTransfer
set_option maxHeartbeats 960000
set_option maxRecDepth 2700
variable {G : Type} [Group G] {K H N : Subgroup G} {S X V Z P Q B : Finset G}
  {L : G → ℕ} {x y z v : G} {w n k R r t D i : ℕ}
theorem conflict (rigid : ¬DoubleMove.Split S n) (sx : X ⊆ S^n) (d : (gen X).Normal)
    (p : P ⊆ S^n) (q : Q ⊆ S^n) (a : gen P ≤ gen X) (b : gen Q ≤ gen X)
    (np : gen X ≤ normalizer (gen P)) (nq : gen X ≤ normalizer (gen Q))
    (u : gen P ≠ ⊥) (v : gen Q ≠ ⊥)
    (c : ∀ x ∈ P, ∀ y ∈ Q, Commute x y) : False := by
  have h : gen P ≤ centralizer (Q : Set G) :=
    gen_le.mpr fun _ i => mem_centralizer_iff.mpr fun _ j => (c _ i _ j).symm.eq
  have l : gen Q ≤ centralizer (gen P : Set G) :=
    gen_le.mpr fun _ i => mem_centralizer_iff.mpr fun _ j =>
      (mem_centralizer_iff.mp (h j) _ i).symm
  refine rigid ⟨gen X,d,_,_,full sx,lift_sub p,lift_sub q,
    lift_normal a np,lift_normal b nq,lift_ne a u,lift_ne b v,?_⟩
  intro x hx y hy
  exact Subtype.ext (mem_centralizer_iff.mp (l ((lift_mem b _).mp hy)) _ ((lift_mem a _).mp hx))

theorem not_trivial (h : z ∈ P) (e : z ≠ 1) : gen P ≠ ⊥ := by
  intro k
  have b := BGT.Gap.letter h
  rw [k,mem_bot] at b
  exact e b

theorem spin_in (h : z ∈ gen X) : gen (spin X {z} t) ≤ gen X := by
  apply gen_le.mpr
  intro x hx
  obtain ⟨g,hg,y,hy,rfl⟩ := mem_spin.mp hx
  rw [mem_singleton.mp hy]
  exact (gen X).mul_mem ((gen X).mul_mem (BGT.Gap.word hg) h) ((gen X).inv_mem (BGT.Gap.word hg))

theorem conjugates (h : gen X ≤ normalizer (gen Q)) (e : ∀ q ∈ Q, Commute z q)
    (t : ℕ) : ∀ x ∈ spin X {z} t, ∀ q ∈ Q, Commute x q := by
  have a : gen Q ≤ centralizer ({z} : Set G) := gen_le.mpr fun x hx =>
    mem_centralizer_iff.mpr (by intro y hy;rw [Set.mem_singleton_iff.mp hy];exact (e x hx).eq)
  intro x hx y hy
  obtain ⟨g,hg,u,hu,rfl⟩ := mem_spin.mp hx
  rw [mem_singleton.mp hu]
  have k := conjugate_mem (h ((gen X).inv_mem (BGT.Gap.word hg))) (BGT.Gap.letter hy)
  have l := mem_centralizer_iff.mp (a k) z (by simp)
  have v := congrArg (fun p => g*p*g⁻¹) l
  rw [Commute,SemiconjBy]
  simpa only [mul_assoc,mul_inv_cancel_left,inv_inv,inv_mul_cancel_left,mul_inv_cancel,
    mul_one] using v
end Growth.NormalLists
end
@[expose] public noncomputable section
namespace Growth.NormalLists
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
open KernelCover LengthSections SeriesTransfer
set_option maxHeartbeats 960000
set_option maxRecDepth 2700
variable {G : Type} [Group G] {K H N : Subgroup G} {S X V Z P Q B : Finset G}
  {L : G → ℕ} {x y z v : G} {w n k R r t D i : ℕ}
theorem force (rigid : ¬DoubleMove.Split S n) (sx : X ⊆ S^n) (d : (gen X).Normal)
    (x : z ∈ gen X) (e : z ≠ 1) (a : Alphabet X)
    (p : spin X {z} t ⊆ S^n) (np : gen X ≤ normalizer (gen (spin X {z} t)))
    (q : Q ⊆ S^n) (b : gen Q ≤ gen X) (nq : gen X ≤ normalizer (gen Q)) (v : gen Q ≠ ⊥) :
    ∃ y ∈ Q, ⁅z,y⁆ ≠ 1 := by
  by_contra! bad
  exact conflict rigid sx d p q (spin_in x) b np nq
    (not_trivial (spin_base a (mem_singleton_self _)) e) v
    (conjugates nq (fun y hy => commutatorElement_eq_one_iff_commute.mp (bad y hy)) t)
end Growth.NormalLists
end
@[expose] public noncomputable section
namespace Growth.NormalLists
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
open KernelCover LengthSections SeriesTransfer
set_option maxHeartbeats 960000
set_option maxRecDepth 2700
variable {G : Type} [Group G] {K H N : Subgroup G} {S X V Z P Q B : Finset G}
  {L : G → ℕ} {x y z v : G} {w n k R r t D i : ℕ}
theorem sized (room : Room L B w t) (a : Alphabet X)
    (h : SeriesTransfer.Short L R X) (u : L z ≤ r) (bound : r+2*(R*t) ≤ w) :
    SeriesTransfer.Short L (r+2*(R*t)) (spin X {z} t) ∧
    gen X ≤ normalizer (gen (spin X {z} t)) := by
  have b : SeriesTransfer.Short L r {z} := by
    intro y hy
    rwa [mem_singleton.mp hy]
  refine ⟨?_,generated room a h b bound⟩
  intro x hx
  obtain ⟨g,hg,y,hy,rfl⟩ := mem_spin.mp hx
  exact spin_bound room.metric h b le_rfl _ hg _ hy

theorem conjugate (v : G) :
    gen (P.image (fun y => v*y*v⁻¹)) = SeriesProduct.conjugate v (gen P) := by
  change gen (P.image (MulAut.conj v).toMonoidHom) = _
  exact gen_image _

theorem choices (p : P ⊆ spin X {z} t) :
    ∃ U ⊆ X^t, U.card ≤ P.card ∧ ∀ x ∈ P, ∃ h ∈ U, x = h*z*h⁻¹ := by
  have q : ∀ x : ↥P, ∃ h ∈ X^t, (x:G) = h*z*h⁻¹ := by
    intro x
    obtain ⟨g,hg,y,hy,e⟩ := mem_spin.mp (p x.prop)
    rw [mem_singleton.mp hy] at e
    exact ⟨g,hg,e.symm⟩
  choose f u v using q
  refine ⟨univ.image f,?_,card_image_le.trans (by rw [card_univ,Fintype.card_coe]),?_⟩
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact u _
  intro x e
  let i : ↥P := ⟨x,e⟩
  exact ⟨_,mem_image_of_mem f (mem_univ i),v i⟩
end Growth.NormalLists
end
@[expose] public noncomputable section
namespace Growth.NormalLists
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
open KernelCover LengthSections SeriesTransfer
set_option maxHeartbeats 960000
set_option maxRecDepth 2700
variable {G : Type} [Group G] {K H N : Subgroup G} {S X V Z P Q B : Finset G}
  {L : G → ℕ} {x y z v : G} {w n k R r t D i : ℕ}
theorem many (room : Room L B w t) (rigid : ¬DoubleMove.Split S n)
    (inside : ∀ x, L x ≤ n → x ∈ S^n)
    (a : Alphabet X) (u : SeriesTransfer.Short L R X) (d : (gen X).Normal)
    (x : z ∈ gen X) (e : z ≠ 1) (p : L z ≤ r)
    (bound : r+2*(R*t) ≤ w) (slack : 3*w ≤ n) :
    ∃ U ⊆ X^t, U.card < t ∧ ∀ v, L v ≤ w →
      ∃ h ∈ U, ⁅z,v*h*z*(v*h)⁻¹⁆ ≠ 1 := by
  obtain ⟨j,g⟩ := sized room a u p bound
  obtain ⟨P,k,l,m⟩ := small room (fun _ hy => (j _ hy).trans bound)
  obtain ⟨U,v,b,o⟩ := choices k
  have sub : gen P ≤ gen X := m.le.trans (spin_in x)
  have non : z ∈ gen P := m.ge (BGT.Gap.letter (spin_base a (mem_singleton_self _)))
  have size : X ⊆ S^n := fun y hy => inside _ ((u _ hy).trans
    (by have := Nat.le_mul_of_pos_right R room.steps;omega))
  refine ⟨U,v,b.trans_lt l,?_⟩
  intro v hv
  let Q := P.image (fun y => v*y*v⁻¹)
  have c : Q ⊆ S^n := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    apply inside
    linarith only [room.metric.mul (v*i) v⁻¹,room.metric.mul v i,room.metric.inv v,
      hv,(j _ (k hi)).trans bound,slack]
  have q : gen Q = SeriesProduct.conjugate v (gen P) := conjugate _
  have h : gen Q ≠ ⊥ := by
    intro eq
    have m : v*z*v⁻¹ ∈ gen Q := q.ge ⟨z,non,rfl⟩
    rw [eq,mem_bot,mul_inv_eq_one] at m
    exact e (mul_left_cancel (m.trans (mul_one v).symm))
  obtain ⟨y,hy,r⟩ := force rigid size d x e a (fun i hi => inside _ ((j _ hi).trans
      (by omega))) g c (q.le.trans (SeriesProduct.conjugate_sub d sub v))
    (by rw [q];exact SeriesProduct.conjugate_norm d (by rw [m];exact g) v) h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨g₀,hg,rfl⟩ := o i hi
  exact ⟨_,hg,by simpa only [mul_inv_rev,mul_assoc] using r⟩
end Growth.NormalLists
end
@[expose] public noncomputable section
namespace Growth.NormalLists
open BGT.Gap BGT.Gap.Power Finset Subgroup
open scoped Classical Pointwise commutatorElement
open KernelCover LengthSections SeriesTransfer
set_option maxHeartbeats 960000
set_option maxRecDepth 2700
variable {G : Type} [Group G] {K H N : Subgroup G} {S X V Z P Q B : Finset G}
  {L : G → ℕ} {x y z v : G} {w n k R r t D i : ℕ}
theorem first (room : Room L B w t) (rigid : ¬DoubleMove.Split S n)
    (inside : ∀ x, L x ≤ n → x ∈ S^n)
    (a : Alphabet S) (s : gen S = ⊤) (u : SeriesTransfer.Short L 1 S)
    (e : z ≠ 1) (p : L z ≤ r)
    (bound : r+2*t ≤ w) (slack : w ≤ n)
    (q : Q ⊆ S^n) (j : (gen Q).Normal) (v : gen Q ≠ ⊥) :
    ∃ y ∈ Q, ⁅z,y⁆ ≠ 1 := by
  obtain ⟨h,g⟩ := sized room a u p (by simpa using bound)
  have le : S ⊆ S^n := fun y hy => inside _ ((u _ hy).trans (by have := room.steps;omega))
  exact force rigid le (by rw [s];infer_instance) (by rw [s];exact mem_top z) e a
    (fun y hy => inside _ ((h _ hy).trans (by simpa using bound.trans slack))) g q
    (by rw [s];exact le_top) (by rw [normalizer_eq_top];exact le_top) v

theorem orbit_normal (room : Room L B w t) (a : Alphabet S)
    (s : gen S = ⊤) (u : SeriesTransfer.Short L 1 S)
    (p : L z ≤ r) (bound : r+2*t ≤ w) :
    (gen (spin S {z} t)).Normal := by
  obtain ⟨_,g⟩ := sized room a u p (by simpa using bound)
  constructor
  intro x hx y
  exact conjugate_mem (g (s.ge (mem_top y))) hx

theorem ambient (a : Alphabet S) (s : gen S = ⊤)
    (p : 0 < t) (r : w*t ≤ D) (b : (S^D).card < 2^t) :
    Room (OriginalAction.length a s) (S^D) w t :=
  ⟨OriginalAction.metric a s,p,fun _ h => (OriginalAction.ball a s).mp (h.trans r),b⟩
end Growth.NormalLists
end

/- Growth project. Smaller thresholds in the thin image estimate of UniformWeight.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TightImages
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset Module Real
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {C₁ C₂ : Finset E}
structure FineMesh (M : E →L[ℝ] E) (F : Finset E) : Prop where
  unit : ∀ x ∈ F, ‖x‖ ≤ 1
  near : ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ F, ‖M x-M y‖ ≤ 1/100000000
  size : (F.card:ℝ) ≤ exp (dR E / 10^17)

theorem fine_mesh (p : ‖M‖ ≤ 1) (q : ‖vec M‖^2 ≤ dR E / 10^44) :
    ∃ F, FineMesh M F := by
  classical
  obtain ⟨F,_,m⟩ := maximum_net (fun x : E => ‖x‖ ≤ 1) (fun x => M x)
    ⟨0,by simp⟩ (fun x hx => (M.le_opNorm x).trans ((mul_le_mul p hx (norm_nonneg _)
      zero_le_one).trans_eq (mul_one _))) (by norm_num : (0:ℝ) < 1/100000000)
  refine ⟨F,m.good,m.cover (by norm_num),?_⟩
  obtain ⟨P,d,b⟩ := singular_cut M (by norm_num : (0:ℝ) ≤ 1/400000000)
  rw [← vec_square] at d
  have apart (x : E) (u : x ∈ F) (y : E) (v : y ∈ F) (ne : x ≠ y) :
      1/400000000+1/400000000 ≤ ‖P.orthogonalProjectionOnto x-P.orthogonalProjectionOnto y‖ := by
    have a : 1/100000000 < ‖M x-M y‖ := m.apart x u y v ne
    linarith only [a,mesh_distance p b (by norm_num) (m.good x u) (m.good y v)]
  have h := ball_count F (fun x => P.orthogonalProjectionOnto x) (a:=1/400000000) (R:=1)
    (l:=30) (by norm_num) (by norm_num)
    (fun x hx => (P.norm_starProjection_apply_le x).trans (m.good x hx)) apart
  calc
    _ ≤ (2:ℝ)^(30*finrank ℝ P) := by exact_mod_cast h
    _ ≤ (exp 1)^(30*finrank ℝ P) := by
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      unfold dR at *
      linarith only [d,q]

theorem fine_witness (p : ‖M‖ ≤ 1) (u : FineMesh (adjoint M) C₁)
    (v : FineMesh M C₂) (h : 1/10000000 < ‖M*op X*M‖) :
    ∃ i ∈ C₁, ∃ j ∈ C₂, 1/20000000 < ⟪adjoint M i,X (M j)⟫ := by
  obtain ⟨y,q,d⟩ := unit_witness (by norm_num) h
  by_contra! m
  refine d.not_ge (norm_from_tests _ ?_)
  intro x r
  obtain ⟨i,hi,a⟩ := u.near x r
  obtain ⟨j,hj,b⟩ := v.near y q
  have s := ((real_inner_le_norm (adjoint M x-adjoint M i) (X (M y))).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((X.norm_map _).le.trans (mesh_contract p q)))).trans a
  have t := ((real_inner_le_norm (adjoint M i) (X (M y-M j))).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      (mesh_contract ((adjoint.norm_map _).le.trans p) (u.unit i hi)))).trans ((X.norm_map _).le.trans b)
  rw [inner_sub_left] at s
  rw [map_sub,inner_sub_right] at t
  change ⟪M (X (M y)),x⟫ ≤ _
  rw [real_inner_comm,← adjoint_inner_left]
  linarith only [s,t,m i hi j hj]
end Growth.TightImages
end
@[expose] public noncomputable section
namespace Growth.TightImages
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset Module Real
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {C₁ C₂ : Finset E}
omit [FiniteDimensional ℝ E] in
theorem fine_rate (p : 0 < dR E) (d : dR E ≤ 2*dR Qᗮ) (c : ‖P₀ x‖ ≤ 1/1000000000)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) (e : (n:ℝ)*ρ ≤ 1/1000000000) :
    (n:ℝ)*(dR E/100000000*ρ)+dR E/100000000*⟪P₀ x,y⟫+
      (dR E/100000000)^2/(finrank ℝ Qᗮ:ℝ)*(‖x‖^2-‖P₀ x‖^2) ≤ 22*dR E/10^17 := by
  have b : 0 < dR Qᗮ := by linarith only [d,p]
  have h : (dR E/100000000)^2/dR Qᗮ ≤ 20*dR E/10^17 := by
    rw [div_le_iff₀ b]
    linarith only [mul_le_mul_of_nonneg_left d p.le]
  have q := ((real_inner_le_norm (P₀ x) y).trans
    (mul_le_of_le_one_right (norm_nonneg _) v)).trans c
  have w := mul_le_of_le_one_right (by positivity : 0 ≤ (dR E/100000000)^2/dR Qᗮ)
    (show ‖x‖^2-‖P₀ x‖^2 ≤ 1 by
      nlinarith only [u,norm_nonneg x,sq_nonneg ‖P₀ x‖])
  change _ + (dR E/100000000)^2/dR Qᗮ*_ ≤ _
  linarith only [w,h,mul_le_mul_of_nonneg_left e p.le,mul_le_mul_of_nonneg_left q p.le]

theorem fine_moment (u : ProjectionPath D Q n P₀) (h : SphereAverage Q J K (dR E/100000000) ρ T)
    (p : 0 < dR E) (d : dR E ≤ 2*dR Qᗮ) (e : (n:ℝ)*ρ ≤ 1/1000000000)
    (a : ∀ i ∈ s, ‖f i‖ ≤ 1) (b : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (c : ∀ i ∈ s, ‖P₀ (f i)‖ ≤ 1/1000000000) (w : ∀ i ∈ s, 0 ≤ w₀ i) :
    ∃ U, RotationPath D Q J K n U ∧
      (∑ i ∈ s, w₀ i * exp (dR E/100000000*⟪f i,U (g i)⟫)) ≤
      (∑ i ∈ s, w₀ i)*exp (22*dR E/10^17) := by
  obtain ⟨U,r,v⟩ := u.average h a b w
  refine ⟨U,r,v.trans ?_⟩
  rw [Finset.sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (fine_rate p d (c i hi) (a i hi) (b i hi) e)) (w i hi)

def fine_test (M : E →L[ℝ] E) (B : I → Rot E) (U : Rot E) (w₀ : I → ℝ)
    (j : I × (E × E)) : ℝ :=
  w₀ j.1 * exp (dR E/100000000*⟪adjoint M j.2.1,U (B j.1 (M j.2.2))⟫)

theorem fine_lower (p : ‖M‖ ≤ 1) (u : FineMesh (adjoint M) C₁) (v : FineMesh M C₂)
    (w : ∀ i ∈ s, 0 ≤ w₀ i) (B : I → Rot E) (X : Rot E) :
    (∑ i ∈ s with 1/10000000 < ‖M * op (X*B i) * M‖, w₀ i) * exp (50*dR E/10^17) ≤
      ∑ j ∈ s ×ˢ (C₁ ×ˢ C₂), fine_test M B X w₀ j := by
  have nn (i : I) (h : i ∈ s) (j : E × E) : 0 ≤ fine_test M B X w₀ (i,j) :=
    mul_nonneg (w _ h) (exp_pos _).le
  rw [Finset.sum_product,Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => 1/10000000 < ‖M * op (X*B i) * M‖) s)
    fun i hi _ => sum_nonneg fun j _ => nn i hi j)
  apply sum_le_sum
  intro i hi
  obtain ⟨a,h⟩ := mem_filter.mp hi
  obtain ⟨x,hx,y,hy,d⟩ := fine_witness p u v h
  refine le_trans ?_ (single_le_sum (f:=fun j => fine_test M B X w₀ (i,j))
    (fun j _ => nn i a j) (show (x,y) ∈ C₁ ×ˢ C₂ from mem_product.mpr ⟨hx,hy⟩))
  apply mul_le_mul_of_nonneg_left _ (w _ a)
  apply exp_le_exp.mpr
  change _ ≤ dR E/100000000 * ⟪adjoint M x,(X*B i) (M y)⟫
  have e : 0 ≤ dR E := by unfold dR; positivity
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left d.le
    (by positivity : 0 ≤ dR E/100000000))

theorem fine_sum (u : FineMesh (adjoint M) C₁) (v : FineMesh M C₂)
    (w : ∑ i ∈ s, w₀ i = 1) :
    (∑ j ∈ s ×ˢ (C₁ ×ˢ C₂), w₀ j.1) * exp (22*dR E/10^17) ≤ exp (24*dR E/10^17) := by
  rw [Finset.sum_product]
  simp only [sum_const,nsmul_eq_mul,← Finset.mul_sum,w,mul_one,card_product,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul u.size v.size (by positivity)
    (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring
end Growth.TightImages
end
@[expose] public noncomputable section
namespace Growth.TightImages
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset Module Real
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {C₁ C₂ : Finset E}
theorem tail (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^44) (c : ‖P₀*adjoint M‖ ≤ 1/1000000000)
    (B : I → Rot E) (w : ∀ i ∈ s, 0 ≤ w₀ i) (tot : ∑ i ∈ s, w₀ i = 1) :
    ∃ X, RotationPath D Q J K n X ∧
      (∑ i ∈ s with 1/10000000 < ‖M * op (X*B i) * M‖, w₀ i) ≤ exp (-(dR E/10^16)) := by
  have d : 0 < dR E := by unfold dR; exact_mod_cast (by omega : 0 < finrank ℝ E)
  let ρ := (1/1000000000:ℝ)/((n:ℝ)+1)
  have e : (n:ℝ)*ρ ≤ 1/1000000000 := by
    unfold ρ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨T,k⟩ := sphere_average sc f dim (by positivity : 0 ≤ dR E/100000000)
    (by unfold ρ; positivity : 0 < ρ)
  have q := (adjoint.norm_map _).le.trans p
  obtain ⟨C₁,u⟩ := fine_mesh q (by rw [vec_adjoint];exact h)
  obtain ⟨C₂,v⟩ := fine_mesh p h
  let L := s ×ˢ (C₁ ×ˢ C₂)
  have a (j : I × E × E) (m : j ∈ L) : ‖j.2.1‖ ≤ 1 :=
    u.unit _ (mem_product.mp (mem_product.mp m).2).1
  have b (j : I × E × E) (m : j ∈ L) : ‖B j.1 (M j.2.2)‖ ≤ 1 :=
    ((B _).norm_map _).le.trans
      (mesh_contract p (v.unit _ (mem_product.mp (mem_product.mp m).2).2))
  have z (j : I × E × E) (m : j ∈ L) : ‖P₀ (adjoint M j.2.1)‖ ≤ 1/1000000000 :=
    ((P₀*adjoint M).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (a j m)).trans c)
  obtain ⟨X,r,l⟩ := fine_moment path k d half e (s:=L) (f:=fun j => adjoint M j.2.1)
    (g:=fun j => B j.1 (M j.2.2)) (w₀:=fun j => w₀ j.1)
    (fun j m => mesh_contract q (a j m)) b z (fun _ m => w _ (mem_product.mp m).1)
  refine ⟨X,r,le_of_mul_le_mul_right ?_ (exp_pos (50*dR E/10^17))⟩
  refine (fine_lower p u v w B X).trans (l.trans ((fine_sum u v tot).trans ?_))
  rw [← exp_add,exp_le_exp]
  linarith only [d]
end Growth.TightImages
end
@[expose] public noncomputable section
namespace Growth.TightImages
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset Module Real
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {C₁ C₂ : Finset E}
def pay (d : ℝ) (k : ℕ) := d*((1:ℝ)/10^14)^k

def fee (d : ℝ) (k : ℕ) (δ : ℝ) :=
  pay d k + exp (-(d/10^16))*d + d*d^(6*k)*δ

theorem gauge_bounds (p : ‖M‖ ≤ 1) (k : ℕ) (X Y : Rot E) :
    gauge M k X Y ≤ dR E ∧ (‖cross M X Y‖ ≤ 1/10000000 → gauge M k X Y ≤ pay (dR E) k) := by
  have h := (tail_trace_bounds (cross M X Y) k).2
  have b : 0 ≤ dR E := by unfold dR;positivity
  constructor
  · exact h.trans (mul_le_of_le_one_right b (pow_le_one₀ (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (cross_short p _ _))))
  intro g
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ k) b)
  exact (pow_le_pow_left₀ (norm_nonneg _) g 2).trans (by norm_num)

theorem shifted (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ) (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^44)
    (c : ‖P₀*adjoint M‖ ≤ 1/1000000000)
    (μ : Law E) (S : Rot E) (k : ℕ) :
    ∃ X, RotationPath D Q J K n X ∧
      μ.mean (fun R => gauge M k (X*R) S) ≤ pay (dR E) k + exp (-(dR E/10^16))*dR E := by
  let B (i : Mark E) := i.2*S⁻¹
  obtain ⟨X,r,g⟩ := tail path sc f dim half p h c B μ.pos μ.total
  refine ⟨X,r,?_⟩
  have a : 0 ≤ dR E := by unfold dR;positivity
  have b := rare_bound (fun i : Mark E => 1/10000000 < ‖M*op (X*B i)*M‖)
    (fun i => gauge M k (X*i.2) S) (fun _ => 4*pay (dR E) k) μ.pos
    (fun _ _ => by unfold pay;positivity) (fun i _ l => by
      rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      apply (gauge_bounds p _ _ _).2
      rw [cross,mul_assoc X];exact le_of_not_gt l) (fun _ _ => (gauge_bounds p _ _ _).1)
  rw [←Finset.sum_mul,μ.total,one_mul,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at b
  simp only [Law.mean,smul_eq_mul]
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right g a))
end Growth.TightImages
end
@[expose] public noncomputable section
namespace Growth.TightImages
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open BGT.Gap.Power.Rotations.Front.Moving
open Finset Module Real
open scoped Pointwise RealInnerProductSpace Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {C₁ C₂ : Finset E}
variable {μ : Law E}

theorem saving (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ) (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^44)
    (c : ‖P₀*adjoint M‖ ≤ 1/1000000000) (law : TravelLaw μ D Q J K j δ)
    (order : 2*k ≤ j) (S : Rot E) :
    μ.mean (fun R => gauge M k R S) ≤ fee (dR E) k (n*δ) := by
  obtain ⟨X,u,g⟩ := shifted path sc f dim half p h c μ S k
  have v := (StableTest.poly (law.path u) (mul_nonneg (Nat.cast_nonneg _) law.pos) order (gauge_test p k S))
  unfold fee
  linarith only [(abs_le.mp v).2,g]

theorem one_choice (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ) (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^44)
    (c : ‖P₀*adjoint M‖ ≤ 1/1000000000) (law : TravelLaw μ D Q J K j δ)
    (order : 2*k ≤ j) (B : I → Rot E)
    (price : (s.card:ℝ)*fee (dR E) k (n*δ) < ((1:ℝ)/10^12)^k) :
    ∃ i ∈ μ.atoms, ∀ b ∈ s, ‖M*op (i.2*B b)*M‖ ≤ 1/1000000 := by
  let W (i : I) (R : Rot E) := gauge M k R (B i)⁻¹
  have low (i : I) (R : Rot E) : 0 ≤ W i R := (tail_trace_bounds ..).1
  by_contra! bad
  have g : ((1:ℝ)/10^12)^k ≤ ∑ i ∈ s, μ.mean (W i) := by
    simp only [Law.mean,smul_eq_mul]
    rw [sum_comm]
    conv => lhs;rw [←one_mul (((1:ℝ)/10^12)^k),←μ.total,Finset.sum_mul]
    refine sum_le_sum fun r a => ?_
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (μ.pos _ a)
    obtain ⟨i,t,l⟩ := bad _ a
    refine le_trans ?_ (single_le_sum (f:=fun i => W i r.2) (fun j _ => low j _) t)
    unfold W BGT.Gap.Power.Rotations.Front.Moving.gauge cross
    rw [inv_inv]
    rw [μ.total,show (1:ℝ)/10^12 = ((1:ℝ)/1000000)^2 by norm_num]
    exact tail_trace_lower (by norm_num) l k
  apply price.not_ge
  refine g.trans ?_
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => saving path sc f dim half p h c law order _
end Growth.TightImages
end
