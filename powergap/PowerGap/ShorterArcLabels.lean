/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Labels
public import PowerGap.PilotPrelude
public import PowerGap.ShorterAnchoredCover
public import PowerGap.ShorterCoreMidpoint
public import PowerGap.ShorterCornerSquare
public import PowerGap.ShorterDiscReturnStart
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterKernelLeaf
public import PowerGap.ShorterLocalChunkVolume
public import PowerGap.ShorterNearScalar
public import PowerGap.ShorterProjectedSkew
public import PowerGap.ShorterRealPhase
public import PowerGap.ShorterRecordBounds

/-! The word probes and the restoring step cost only powers of the logarithm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {u t d : ℕ}
set_option exponentiation.threshold 25000000

theorem order_kernel_cost (big : 6000001 ≤ u) (dim : d ≤ u^3000001) (j₀ : j ≤ u) :
    let L := 2^(112*d)*2^(u^3000004)
    let base := 2^(u^3000007)
    L^j*L ≤ base ∧ base^j*L < 2^(u^3000010) := by
  have up : 1 < u := by omega
  have a : 112*d ≤ u^3000004 := by
    exact (Nat.mul_le_mul (by omega : 112 ≤ u) dim).trans
      ((pow_succ' u 3000001).symm.trans_le (Nat.pow_le_pow_right up.le (by decide)))
  have b (i : ℕ) : u^i+u^i < u^(i+1) := by
    rw [← two_mul,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have top : 112*d+u^3000004 ≤ u^3000005 := (Nat.add_le_add a le_rfl).trans (b 3000004).le
  have v (k : ℕ) : u^k*j ≤ u^(k+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ j₀
  dsimp only
  rw [← pow_add,← pow_mul,← pow_add,← pow_mul,← pow_add]
  constructor
  · refine Nat.pow_le_pow_right (by decide) ?_
    have r := (Nat.mul_le_mul_right j top).trans (v 3000005)
    have s := top.trans (Nat.pow_le_pow_right up.le (by decide : 3000005 ≤ 3000006))
    exact (Nat.add_le_add r s).trans (b 3000006).le
  · apply Nat.pow_lt_pow_right (by decide)
    exact ((Nat.add_le_add (v 3000007)
      (top.trans (Nat.pow_le_pow_right up.le (by decide : 3000005 ≤ 3000008)))).trans_lt
        (b 3000008)).trans_le (Nat.pow_le_pow_right up.le (by decide))

theorem order_kernel_probe (big : 6000001 ≤ t) (hi : n ≤ (2^t)^13000000) :
    4*(n^6130)^(t^4) ≤ 2^(t^8) := by
  have t₀ : 2 ≤ t^7 := (by omega : 2 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have x : 2*t^7 ≤ t^8 := (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans_eq
    (pow_succ' t 7).symm
  refine (Nat.mul_le_mul_left 4 (local_probe_size big hi)).trans ?_
  rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem kernel_budget [Nontrivial E] (one : 1 ∈ C) (sym : C⁻¹ = C)
    (big : 6000001 ≤ t) (lo : t^13000000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (sparse : SparseWords C l (invPower (u^3000001) 5) (2^(u^3000004)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5))
    (many : 2^(u^3000010) ≤ S.card) :
    KernelBudget C S l (2^(t^8)) (2^(u^3000007)) (invPower (u^3000001) 5) := by
  have tp : 0 < t := by omega
  have j₀ := (Nat.pow_le_pow_right tp (by decide : 4 ≤ 13000000)).trans lo
  have tu := (Nat.le_self_pow (by decide : 4 ≠ 0) t).trans j₀
  have ub := big.trans tu
  have un : u ≤ u^3000001 := Nat.le_self_pow (by decide) _
  have nb := ub.trans un
  have top := (Nat.pow_le_pow_left hi 3000001).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 3000001 ≤ 13000000))
  have w := order_kernel_probe big top
  have pr := probe_cost_scale (E := E) nb dim (j₀.trans un)
    (local_cost_gain big nb top) (by decide : 0+4 ≤ 990)
  rw [show invPower (u^3000001) 0 = 1 by simp [invPower,power]] at pr
  obtain ⟨a,b⟩ := order_kernel_cost ub dim j₀
  have g : 1 ≤ ((u^3000001)^6130)^(t^4) := one_le_pow₀ (one_le_pow₀ (one_le_pow₀ (by omega)))
  refine ⟨one,sym,(invPower_pos nb _).le,by omega,inside,sep,
    _,_,_,_,g,w,?_,pr,sparse,by positivity,a,b.trans_le many⟩
  rw [← two_mul]
  exact invPower_gain nb (by decide : 4 < 5) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The number of restrictions does not multiply the covering cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
  {w h d M : ℕ}


variable {u t L a x y : ℕ} [Nontrivial E] [DecidableEq J]
set_option exponentiation.threshold 25000000

set_option maxHeartbeats 850000 in
theorem kernel_union (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t)
    (lo : t^13000000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (sm : δ ≤ wordEps (t^8)) (fine : 104*a+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower (u^3000001) 5) δ)
    (time : 2^(L+L) ≤ l) (p : t^12 ≤ a) (q : 120000000*a ≤ L)
    (sparse : SparseWords C l (invPower (u^3000001) 5) (2^(u^3000004)))
    (inside : A ⊆ C) (sa : UDSeparated A (invPower (u^3000001) 5)) (many : 2^(u^3000010) ≤ A.card)
    (yes : S ⊆ C^(2^L)) (sep : UDSeparated S (invPower (u^3000001) 5))
    (blocks : b.card ≤ u^3000001) (cv : ∀ i ∈ b, Shadow P i S (1/2000) (2^x))
    (size : 2^y ≤ S.card^u) (scope : (x+u^3000009)*u < y) :
    ∃ V ⊆ C^l, UDSeparated V (invPower (u^3000001) 5) ∧
      Cluster P b V (1/2000+1/2000) ∧ 2^(u^3000004) < V.card := by
  have tp : 0 < t := by omega
  have top := (Nat.pow_le_pow_left hi 3000001).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 3000001 ≤ 13000000))
  have up := (pow_pos tp _).trans_le lo
  have h := kernel_budget one sym big lo hi dim sparse inside sa many
  have ne : S.Nonempty := by
    apply card_pos.mp
    by_contra! small
    rw [show S.card = 0 by omega,zero_pow up.ne'] at size
    exact (by positivity : 0 < 2^y).not_ge size
  have he := local_power_size big top (by decide : 1 ≤ 6130)
  rw [pow_one] at he
  obtain ⟨t₀,t₁⟩ := tree_duration big p q
  have tree := h.tree (b := b) (r := (2^L+2^L)*2^(t^8)) act sub (wordEps_pos (104*a)).le
    (Nat.succ_le_of_lt (by positivity))
    (fun c s short => gather_leaf act sub one sym big lo hi dim sm fine gap (t₀.trans time)
      ne yes sep (fun i v => cv i (s v)) short size scope)
    (blocks.trans he) (t₁.trans time)
  obtain ⟨V,v,k,d⟩ := tree.mono one (Subset.refl _) (t₁.trans time) (tree_accuracy big p)
  refine ⟨V,v.trans (filter_subset _ _),k,?_,
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right up (by decide))) d⟩
  intro i ib X hx Y hy
  exact (ud.tri _ 1 _).trans (add_le_add ((mem_filter.mp (v hx)).2 i ib)
    ((ud.symm _ _).le.trans ((mem_filter.mp (v hy)).2 i ib)))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Packing on small summands followed by a balanced tree of approximate kernels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000
variable [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq J]
  {v D R z B : ℕ}
variable {u : ℕ}
set_option exponentiation.threshold 25000000
variable {Q T₀ e a : ℕ}

/-- A local packing scale for up to u^b projections, each of
dimension at most 2u^r. The precision and the payment are separate requirements. -/
def LocalPayment (u r b B : ℕ) :=
  3000013 ≤ B ∧ b ≤ 3000001 ∧
  ∃ v p D R : ℕ, 0 < R ∧ R ≤ 3000001 ∧ D < R+690003 ∧
    u ≤ v^2 ∧ 0 < p ∧ p ≤ 2^(u^694700) ∧ 2*u^r ≤ v^D ∧
    (∀ x ≥ v, CoveredProducts p (2*u^r) (2^(2*u^r*x^R)) (x^(D+R+4))) ∧
    (2*u^r*(2*v^R)+u^3000009)*u < u^B

theorem make_payment {b₁ B₁ x : ℕ}
    (big : 6000001 ≤ u) (sz : 3000013 ≤ B₁) (ct : b₁ ≤ 3000001)
    (pr : 0 < R) (top : R ≤ 3000001) (depth : D < R+690003)
    (base : u ≤ v^2) (pp : 0 < p) (words : p ≤ 2^(u^694700)) (fit : 2*u^r ≤ v^D)
    (ind : ∀ y ≥ v, CoveredProducts p (2*u^r) (2^(2*u^r*y^R)) (y^(D+R+4)))
    (cost : v^R ≤ u^x) (budget : r+x+3 ≤ B₁) :
    LocalPayment u r b₁ B₁ := by
  refine ⟨by omega,ct,v,p,D,R,pr,top,depth,base,pp,words,fit,ind,?_⟩
  have up : 1 < u := by omega
  have a := Nat.mul_le_mul_left (u^r) cost
  rw [← pow_add] at a
  have z := a.trans (Nat.pow_le_pow_right up.le (by omega : r+x ≤ B₁-3))
  have h := Nat.pow_le_pow_right up.le (by omega : 3000009 ≤ B₁-3)
  have y : 2*u^r*(2*v^R)+u^3000009 ≤ u^(B₁-2) := by
    have w := Nat.mul_le_mul_right (u^(B₁-3)) (by omega : 5 ≤ u)
    rw [← pow_succ',show B₁-3+1=B₁-2 by omega] at w
    rw [show 2*u^r*(2*v^R)=4*(u^r*v^R) by ring]
    omega
  refine (Nat.mul_le_mul_right u y).trans_lt ?_
  rw [← pow_succ]
  exact Nat.pow_lt_pow_right up (by omega)

set_option maxHeartbeats 900000 in
theorem chunk_induction (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (big : 2^k ≤ u) (size : 2^64 ≤ k)
    {b₁ r₁ B₁ : ℕ} (prior : LocalPayment u r₁ b₁ B₁)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^694900)) (invPower (u^3000001) 5) (wordEps (u^694900)))
    (pay : FineCells (C^(2^(u^694900))) (wordEps (101*u^694700))
      (invPower (u^3000001) 5) (2^(u^(B₁))))
    (sparse : SparseWords C (2^(u^694900)) (invPower (u^3000001) 5) (2^(u^3000004)))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5))
    (many : 2^(u^(B₁)) ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ 2*u^(r₁))
    (blocks : c.card ≤ u^(b₁)) :
    ∃ A ⊆ C^(2^(u^694900)), UDSeparated A (invPower (u^3000001) 5) ∧
      Cluster P c A (1/2000+1/2000) ∧ 2^(u^3000004) < A.card := by
  obtain ⟨t,s,g,h⟩ := choose_local_log big size
  obtain ⟨sz,ct,v,p,D,R,rp,rt,dep,base,pp,lw,fit,ind,spend⟩ := prior
  have up : 0 < u := lt_of_lt_of_le (by positivity) big
  have pr : u*u^3000001 ≤ u^B₁ := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right up (by omega)
  obtain ⟨_,_,ep,win,acc,tm,_⟩ := local_inputs s g h
  have ub : 2 ≤ u := (by omega : 2 ≤ t).trans
    ((Nat.le_self_pow (by decide : (13000000:ℕ) ≠ 0) t).trans g)
  have len : u^694875 ≤ u^694900 := Nat.pow_le_pow_right up (by decide)
  have subw : C^(2^(u^694875)) ⊆ C^(2^(u^694900)) :=
    pow_subset_pow_right one (Nat.pow_le_pow_right (by decide) len)
  have cg : CentralGap C (2^(u^694875)) (invPower (u^3000001) 5) (wordEps (u^694875)) :=
    fun X x z Y y => (gap X (subw x) z Y (subw y)).trans (wordEps_mono len)
  have fc : FineCells (C^(2^(u^694875))) (wordEps (101*u^694700))
      (invPower (u^3000001) 5) (2^(u^B₁)) := fun A a => pay A (a.trans subw)
  have ok := blocks.trans (Nat.pow_le_pow_right up ct)
  obtain ⟨W,z,a₁,q,j⟩ := all_small_chunks act sub one sym s g h dim cg fc inside sep many
    norm rp rt dep fit ind dims ok base pp lw pr
  have time : 2^(u^694875+u^694875) ≤ 2^(u^694900) := by
    apply Nat.pow_le_pow_right (by decide)
    rw [← two_mul]
    refine (Nat.mul_le_mul_right _ ub).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right up (by decide)
  exact kernel_union act sub one sym s g h dim (wordEps_mono (tm.trans len)) acc gap time
    ep win sparse inside sep
    ((Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right up (by omega : 3000010 ≤ B₁))).trans many)
    z a₁ ok q j spend

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The shorter packing bound covers every individual subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {u e d i r b B v x y : ℕ}

theorem pilot_payment (pilot : PilotScale u) (big : 6000001 ≤ u)
    (low : 300001 ≤ r) (high : r ≤ 2670000)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*264899 ≤ 300001*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*300001+1 ≤ u := (by decide : 2*300001+1 ≤ 6000001).trans big
  have span : (r+1)*76800 ≤ 300001*694700 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^300001 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 300001) (by decide) size fit
  have e : v^300001 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := pilot_compare (r := r) (x := 76800) (y := 694700) up e span
  have p := pilot_compare (r := r) (x := 264899) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^76800)) (D := 300001) (R := 264899) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq x y _ (by positivity) a) p (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Short products remain close to a scalar. The scalar is fixed by testing one vector outside both exceptional subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [DecidableEq (Rot E)]

def CoreAccess (D : Finset (Rot E)) (J : E →L[ℝ] E) (H m : ℕ) (C : Finset (Rot E)) :=
  ∀ k ≤ m, ∀ V ∈ C^k, EarlyOrbit D J H 1 V

def CoreGuard (D : Finset (Rot E)) (J : E →L[ℝ] E) (H m : ℕ)
    (S : Finset I) (R : I → Rot E) :=
  ∃ C : Finset (Rot E), (∀ i ∈ S, ∀ j ∈ S, (R i)⁻¹ * R j ∈ C) ∧ CoreAccess D J H m C

omit [FiniteDimensional ℝ E] in
theorem CoreAccess.subset (p : CoreAccess D J H m C) {A : Finset (Rot E)} (sub : A ⊆ C) :
    CoreAccess D J H m A :=
  fun k hk V hV => p k hk V (pow_subset_pow_left sub hV)

omit [FiniteDimensional ℝ E] in
theorem CoreAccess.one (p : CoreAccess D J H m C) (pm : 0 < m) (v : V ∈ C) :
    EarlyOrbit D J H 1 V := p 1 pm V (by rwa [pow_one])

variable [Nontrivial E]
theorem CoreAccess.words (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (ph : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 ≤ η) (room : 8/H ≤ η^2)
    (dim : 4*r < finrank ℝ E)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η))
    (le : k ≤ m) (w : V ∈ C^k) :
    1/100 < bias J V ∧ NearOn V 1 r (5*k*η) := by
  induction k generalizing V with
  | zero =>
    rw [pow_zero,Finset.mem_one] at w
    subst V
    refine ⟨?_,⊥,by simp,?_⟩
    · simp only [bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
      norm_num
    intro x _
    simp
  | succ k ih =>
    rw [pow_succ] at w
    obtain ⟨U,u,V,v,rfl⟩ := mem_mul.mp w
    have pk := p k (by omega) U u
    have pv := p.one (by omega) v
    obtain ⟨x,j⟩ := ih (by omega) u
    have hi := bias_step s nn tiny (b.upper U (pk.mem (by decide) ph) x)
      (b.upper V (pv.mem (by decide) ph) (base V v).1)
    have g := p (k+1) le (U*V) (by rw [pow_succ]; exact mul_mem_mul u v)
    obtain ⟨z,_,q⟩ := NearOn.arc s g b ph nn tiny few pos room hi
    refine ⟨hi,?_⟩
    rw [Nat.cast_succ,show 5*((k:ℝ)+1)*η = (5*(k:ℝ)*η+3*η)+2*η by ring]
    exact (j.mult (base V v).2).realign q s (by omega)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Either a common nearly fixed map exists, or a midpoint walk would have negative squared norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)]

theorem core_average (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (short : ∀ k ≤ m, ∀ V ∈ C^k, ‖vec (op V-1)‖^2 ≤ a) :
    ∃ A : E →L[ℝ] E, ‖vec (A-1)‖^2 ≤ a ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  by_contra! bad
  have descend (k : ℕ) (le : k ≤ m) : ∃ A : E →L[ℝ] E,
      ‖vec A‖^2 + k*δ^2/4 ≤ finrank ℝ E ∧
      ∀ j : ℕ, j+k ≤ m → ∀ V ∈ C^j, ‖vec (op V*A-1)‖^2 ≤ a := by
    induction k with
    | zero =>
      refine ⟨1, by simp [vec_id_sq],?_⟩
      intro j h V v
      rw [mul_one]
      exact short j (by omega) V v
    | succ k ih =>
      obtain ⟨A,p,q⟩ := ih (by omega)
      have g := q 0 (by omega) 1 (by rw [pow_zero,Finset.mem_one])
      rw [map_one,one_mul] at g
      obtain ⟨V,v,d⟩ := bad A g
      rw [sub_mul,one_mul] at d
      have i := blend_save V A pos (d.trans_le (norm_lt_vec _))
      refine ⟨blend (op V*A) A,?_,?_⟩
      · rw [Nat.cast_succ]
        linarith only [p,i]
      intro j hj W w
      refine blend_step _ _ _ ?_ (q j (by omega) W w)
      rw [← mul_assoc,← map_mul]
      exact q (j+1) (by omega) _ (by rw [pow_succ]; exact mul_mem_mul w v)
  obtain ⟨A,p,_⟩ := descend m le_rfl
  linarith only [p,many,sq_nonneg ‖vec A‖]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The same singular cutoff controls both sides of all pair differences. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


theorem core_cut (h : ‖vec (A-1)‖^2 ≤ 10*r) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ 160*r ∧ ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4 := by
  apply small_singular (by norm_num)
  rw [← vec_square]
  push_cast
  exact h.trans_eq (by ring)

theorem core_right (p : ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4)
    (v : ‖(op V-1)*A‖ ≤ δ) (u : ‖(op U-1)*A‖ ≤ δ) :
    ‖(op V-op U)*Pᗮ.starProjection‖ ≤ 2*δ+‖op V-op U‖/4 := by
  let X := op V-op U
  have eq : X*A = (op V-1)*A-(op U-1)*A := by
    rw [← sub_mul,sub_sub_sub_cancel_right]
  have s : ‖X*A‖ ≤ 2*δ := by
    rw [eq,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add v u)
  have w : X*Pᗮ.starProjection = (X*A)*Pᗮ.starProjection-X*((A-1)*Pᗮ.starProjection) := by
    rw [← mul_assoc X (A-1),mul_sub,mul_one,sub_mul (X*A) X]
    abel
  change ‖X*Pᗮ.starProjection‖ ≤ _
  rw [w]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    Pᗮ.starProjection_norm_le).trans s)) ?_
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left p (norm_nonneg _)).trans_eq
    (by rw [← div_eq_mul_one_div]))

theorem core_compression (p : ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4)
    (v : ‖(op V-1)*A‖ ≤ δ) (u : ‖(op U-1)*A‖ ≤ δ)
    (v' : ‖(op V⁻¹-1)*A‖ ≤ δ) (u' : ‖(op U⁻¹-1)*A‖ ≤ δ)
    (rec : ‖compression P V-compression P U‖ ≤ δ) :
    ‖op V-op U‖ ≤ 10*δ := by
  let X := op V-op U
  have a := core_right p v u
  have b := core_right p v' u'
  rw [← adj_op_inv,← adj_op_inv,← map_sub,adjoint.norm_map,
    ← proj_adj Pᗮ,← transpose_mul,adjoint.norm_map] at b
  have eq : X = P.starProjection*X*P.starProjection +
      Pᗮ.starProjection*X*P.starProjection+X*Pᗮ.starProjection := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      sub_mul,one_mul,sub_mul,mul_sub X 1 _,mul_one]
    abel
  have g := (norm_mul_le (Pᗮ.starProjection*X) P.starProjection).trans
    ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans b)
  have h : ‖X‖ ≤ (δ+(2*δ+‖op V-op U‖/4))+(2*δ+‖op V-op U‖/4) := by
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (compression_projected rec) g)) a)
  unfold X at h
  linarith only [h]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! All products have small Hilbert–Schmidt displacement. Midpoint descent then gives one common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)]

structure CoreBudget (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ε η δ : ℝ) (H m r : ℕ) : Prop where
  powers : 0 < H
  steps : 0 < m
  nn : 0 ≤ ε
  tiny : ε ≤ 1/100
  few : 3000*(dR E*ε^2) ≤ r
  scale : 0 ≤ η
  room : 8/H ≤ η^2
  dim : 4*r < finrank ℝ E
  walk : (finrank ℝ E:ℝ) * (5*m*η)^2 ≤ r
  tol : 0 ≤ δ
  many : 4*(finrank ℝ E:ℝ) < m*δ^2

theorem CoreAccess.common (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η δ H m r)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η)) :
    ∃ (A : E →L[ℝ] E) (P : Submodule ℝ E), finrank ℝ P ≤ 160*r ∧
      ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4 ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  have short (k : ℕ) (hk : k ≤ m) (V : Rot E) (hv : V ∈ C^k) :
      ‖vec (op V-1)‖^2 ≤ 10*r := by
    have nw := (p.words s b z.powers z.nn z.tiny z.few z.scale z.room z.dim base hk hv).2
    have pn := z.scale
    apply (nw.energy (by positivity)).trans
    have w : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
      refine le_trans ?_ z.walk
      gcongr
    linarith only [w]
  obtain ⟨A,c,f⟩ := core_average z.tol z.many short
  obtain ⟨P,o,w⟩ := core_cut c
  exact ⟨A,P,o,w,f⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Once phases agree, nearness to the identity survives conjugation and implies small normalized distance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

theorem NearOn.pull (a : NearOn V 1 r η) (U : Rot E) :
    NearOn (U⁻¹*V*U) 1 r η := by
  obtain ⟨P,g,p⟩ := a
  refine ⟨P.map (op U⁻¹).toLinearMap,(finrank_map_le _ _).trans g,?_⟩
  intro x hx
  have h : U x ∈ Pᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro y hy
    have w := (mem_orthogonal _ _).mp hx (op U⁻¹ y)
      (show op U⁻¹ y ∈ P.map (op U⁻¹).toLinearMap from ⟨y,hy,rfl⟩)
    rw [← adj_op_inv,adjoint_inner_left] at w
    exact w
  have f := p (U x) h
  rw [U.norm_map] at f
  change ‖U.symm (V (U x)) - x‖ ≤ _
  rwa [← U.norm_map (_ - _),map_sub,U.apply_symm_apply]

variable [Nontrivial E]

theorem close_high (J : E →L[ℝ] E) (p : separation U V ≤ 1) :
    1/100 < bias J (U⁻¹*V) := by
  have a := pow_le_pow_left₀ (norm_nonneg _) p 2
  rw [norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at a
  exact lt_of_lt_of_le (by linarith only [a]) (real_le_bias J _)

theorem NearOn.frame_close (a : NearOn (U⁻¹*V) 1 r η) (nn : 0 ≤ η)
    (ep : 0 ≤ ε) (small : 8*r + 2*dR E*η^2 ≤ dR E*ε^2) :
    separation U V ≤ ε := by
  have f := a.energy nn
  rw [vec_scale] at f
  apply le_of_sq_le_sq _ ep
  rw [← separation_left U⁻¹,inv_mul_cancel,separation_symm,separation_eq,map_one]
  exact le_of_mul_le_mul_left (f.trans small) dR_pos

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A contraction pointwise almost fixed by a short family of products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)]

theorem core_contraction (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (short : ∀ k ≤ m, ∀ V ∈ C^k, ‖vec (op V-1)‖^2 ≤ a) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ a ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  by_contra! bad
  have descend (k : ℕ) (le : k ≤ m) : ∃ A : E →L[ℝ] E,
      ‖A‖ ≤ 1 ∧ ‖vec A‖^2 + k*δ^2/4 ≤ finrank ℝ E ∧
      ∀ j : ℕ, j+k ≤ m → ∀ V ∈ C^j, ‖vec (op V*A-1)‖^2 ≤ a := by
    induction k with
    | zero =>
      refine ⟨1,opNorm_le_bound _ zero_le_one (fun x => by simp),by simp [vec_id_sq],?_⟩
      intro j h V v
      rw [mul_one]
      exact short j (by omega) V v
    | succ k ih =>
      obtain ⟨A,f,p,q⟩ := ih (by omega)
      have g := q 0 (by omega) 1 (by rw [pow_zero,Finset.mem_one])
      rw [map_one,one_mul] at g
      obtain ⟨V,v,d⟩ := bad A f g
      rw [sub_mul,one_mul] at d
      have i := blend_save V A pos (d.trans_le (norm_lt_vec _))
      refine ⟨blend (op V*A) A,?_,?_,?_⟩
      · rw [blend,norm_smul,Real.norm_of_nonneg (by norm_num)]
        have r := (norm_add_le (op V*A) A).trans (add_le_add (mul_small (norm_op V) f) f)
        linarith only [r]
      · rw [Nat.cast_succ]
        linarith only [p,i]
      intro j hj W w
      refine blend_step _ _ _ ?_ (q j (by omega) W w)
      rw [← mul_assoc,← map_mul]
      exact q (j+1) (by omega) _ (by rw [pow_succ]; exact mul_mem_mul w v)
  obtain ⟨A,_,p,_⟩ := descend m le_rfl
  linarith only [p,many,sq_nonneg ‖vec A‖]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A simultaneous contraction for every aligned word in a controlled set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)]

theorem CoreAccess.stable (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η δ H m r)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η)) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ 10*r ∧
      ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  have short (k : ℕ) (hk : k ≤ m) (V : Rot E) (hv : V ∈ C^k) :
      ‖vec (op V-1)‖^2 ≤ 10*r := by
    have nw := (p.words s b z.powers z.nn z.tiny z.few z.scale z.room z.dim base hk hv).2
    have pn := z.scale
    apply (nw.energy (by positivity)).trans
    have w : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
      refine le_trans ?_ z.walk
      gcongr
    linarith only [w]
  exact core_contraction z.tol z.many short

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Combine the phase selection, coarse separation and simultaneous contraction bounds. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}

structure ArcControl (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (Rot E)] (C : Finset (Rot E))
    (J K : E →L[ℝ] E) (r : ℕ) (η δ ρ : ℝ) : Prop where
  scalar : ScalarList J K
  access : ∃ (D : Finset (Rot E)) (H m : ℕ) (ε θ : ℝ), CoreAccess D J H m C ∧
    Early D J ε θ ∧ CoreBudget E ε η δ H m r
  scale : 0 ≤ ρ
  small : ρ ≤ 1
  fit : 8*((r+r:ℕ):ℝ) + 2*dR E*(3*η)^2 ≤ dR E*ρ^2
  fraction : 320*(r:ℝ) ≤ dR E

theorem ArcControl.phase (g : ArcControl E C J K r η δ ρ) (c : V ∈ C)
    (high : 1/100 < bias J V) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ NearOn V (scaleMatrix J u) r η := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  exact NearOn.arc g.scalar (p.one z.steps c) b z.powers z.nn z.tiny z.few z.scale z.room high

omit [Nontrivial E] in
theorem ArcControl.nonneg (g : ArcControl E C J K r η δ ρ) : 0 ≤ η := by
  obtain ⟨_,_,_,_,_,_,_,z⟩ := g.access
  exact z.scale

theorem ArcControl.near (g : ArcControl E C J K r η δ ρ)
    (a : NearOn (U⁻¹*V) 1 (r+r) (3*η)) : separation U V ≤ ρ :=
  a.frame_close (mul_nonneg (by norm_num) g.nonneg) g.scale g.fit

theorem ArcControl.stable (g : ArcControl E C J K r η δ ρ) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖frame (A-1)‖^2 ≤ 1/32 ∧
      ∀ V ∈ C, NearOn V 1 (r+r) (3*η) → ‖(op V-1)*A‖ ≤ δ := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  obtain ⟨A,f,a,h⟩ := (p.subset (show B ⊆ C from filter_subset _ _)).stable g.scalar b z w
  refine ⟨A,f,?_,fun V v a => h V (mem_filter.mpr ⟨v,a⟩)⟩
  rw [vec_scale] at a
  apply le_of_mul_le_mul_left _ (dR_pos (E := E))
  linarith only [a,g.fraction]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A phase label per point, with a common estimate on equal-label pairs in the same coarse cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


theorem ArcControl.labels [Finite I] (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (a : ∀ i ∈ S, R i ∈ C) (w : ∀ i ∈ S, 1/100 < bias J (R i)) :
    ∃ f : I → ℕ, (S.image f).card ≤ 2^((l+3)*2) ∧ ∀ i ∈ S, ∀ j ∈ S, f i = f j →
      NearOn ((R i)⁻¹ * R j) 1 (r+r) (3*((2:ℝ)^l)⁻¹) := by
  have e (i : I) : ∃ z : ℂ, i ∈ S → ‖z‖ = 1 ∧
      NearOn (R i) (scaleMatrix J z) r ((2:ℝ)^l)⁻¹ := by
    by_cases hi : i ∈ S
    · obtain ⟨u,s,c⟩ := g.phase (a i hi) (w i hi)
      exact ⟨u,fun _ => ⟨s,c⟩⟩
    exact ⟨0,fun p => (hi p).elim⟩
  choose z h using e
  have b := unit_family_cost S z (fun i hi => (h i hi).1.le) l
  rw [Complex.finrank_real_complex] at b
  obtain ⟨f,num,col⟩ := realization S z ((2:ℝ)^l)⁻¹
  refine ⟨f,num.trans b,fun i hi j hj hj' => ?_⟩
  exact (h i hi).2.translate (h j hj).2 g.scalar (close_in_cell g.nonneg col i hi j hj hj')

theorem ArcControl.clique [Finite I] (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (a : ∀ i ∈ S, R i ∈ C) (w : ∀ i ∈ S, 1/100 < bias J (R i))
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ < separation (R i) (R j)) :
    S.card ≤ 2^((l+3)*2) := by
  obtain ⟨f,b,h⟩ := g.labels a w
  have inj : Set.InjOn f S := fun i hi j hj e =>
    Classical.byContradiction fun v => (sep i hi j hj v).not_ge (g.near (h i hi j hj e))
  rwa [card_image_of_injOn inj] at b

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
