/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PackingScale
public import PowerGap.PilotPrelude
public import PowerGap.ShorterJetSeparation
public import PowerGap.ShorterLocalChunkVolume
public import PowerGap.ShorterLocalTransfer

/-! Translate a separated cell to a new alphabet of short words acting almost trivially on the prescribed summands. -/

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

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem CentralGap.words (gap : CentralGap C l δ η) (one : 1 ∈ C)
    (inside : S ⊆ C^m) (fit : m*r ≤ l) : CentralGap S r δ η := by
  have h : S^r ⊆ C^l := fun _ x => pow_subset_pow_right one fit (word_charge inside x)
  exact fun _ x a _ y => gap _ (h x) a _ (h y)

theorem cluster_transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13000000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : (m+m)*(2^(t^8)+2^(t^8)) ≤ l)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (tight : Cluster P b S (1/2000+1/2000)) :
    ∃ T ⊆ nearby P b C ((m+m)*2^(t^8)) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 5) ∧
      S.card ≤ T.card^(t^4)*2^(t^16*finrank ℝ E) := by
  let R : S → Rot E := fun U => U.1
  let D := relatives S.attach R
  have a : D ⊆ C^(m+m) := by
    intro U u
    obtain ⟨x,_,y,_,rfl⟩ := unpack u
    exact sym_word_mul (sym_word_inv sym (inside x.2)) (inside y.2)
  have w : ∀ X ∈ D, Motion P b X (1/4) := by
    intro U u
    obtain ⟨x,_,y,_,rfl⟩ := unpack u
    exact (tight.motion act (fun _ z => closed_word sub (inside z)) x.2 y.2).mono (by norm_num)
  obtain ⟨T,d,g,p⟩ := act.transfer (fun _ z => closed_word sub (a z)) big lo hi dim sm fine
    (gap.words one a time) w (attach_nonempty_iff.mpr ne) (R := R) rfl
    (fun i _ j _ e => sep _ i.2 _ j.2 (fun u => e (Subtype.ext u)))
  rw [card_attach] at p
  refine ⟨T,?_,g,p⟩
  intro U u
  obtain ⟨h,v⟩ := mem_filter.mp (d u)
  exact mem_filter.mpr ⟨word_charge a h,v⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! One reduction of the simultaneous coarse covering costs. The number of marked blocks is charged to full products once. -/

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
  {L d B : ℕ}

theorem reduce_cover (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13000000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : (m+m)*(2^(t^8)+2^(t^8)) ≤ l)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (cover : ∀ i ∈ c, Shadow P i S (1/2000) (2^M))
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ A ⊆ C^(q*c.card), UDSeparated A ε → A.card ≤ 2^B)
    (len : (m+m)*2^(t^8)*p ≤ q) (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ)
    (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000) (ih : CoveredProducts p d (2^L) N)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ d)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹) :
    ∃ T ⊆ C^((m+m)*2^(t^8)), UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^L)) ∧ ∃ j : ℕ, N*j ≤ B ∧
      S.card ≤ 2^(M*j)*(T.card^(t^4)*2^(t^16*finrank ℝ E)) := by
  obtain ⟨b,h,u,w⟩ := mark_price act sub one norm pos non room bound (2^N)
  obtain ⟨A,x,y⟩ := cluster_many (b := b) ne (fun _ v => cover _ (h v))
  obtain ⟨T,j,v,s⟩ := cluster_transfer act sub one sym big lo hi dim sm fine gap time
    x.2.1 (x.1.trans inside) (fun _ a _ b e => sep _ (x.1 a) _ (x.1 b) e) y
  refine ⟨T,j.trans (filter_subset _ _),v,chunk_descend act sub one sym j (by positivity)
    len slack small ih dims prec (Nat.one_le_pow _ _ (by decide)) w,b.card,?_,?_⟩
  · rw [← pow_mul] at u
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u
  rw [pow_mul]
  exact x.2.2.trans (Nat.mul_le_mul_left _ s)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! All the auxiliary records and the costs of the marked summands together consume at most half of the current exponent. -/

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
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

variable {u v α β γ d w : ℕ}

theorem mark_charge (pos : 0 < v) (wage : 4*w ≤ v) (rate : α*v^2 ≤ β)
    (mark : β*j ≤ v*γ) :
    4*w*(α*j) ≤ γ := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ v*(v*(α*j)) := Nat.mul_le_mul_left v (Nat.mul_le_mul_right _ wage)
    _ = α*v^2*j := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ rate).trans mark

theorem next_payment (big : 2 ≤ t)
    (old : 2^γ ≤ u^w) (paid : u ≤ 2^α*(b^(t^4)*2^β))
    (x : 4*w*α ≤ γ) (y : 4*w*β ≤ γ) :
    2^γ ≤ b^(w*t^5) := by
  have s := old.trans (Nat.pow_le_pow_left paid w)
  rw [mul_left_comm (2^α) _ _,← pow_add,mul_pow,← pow_mul,← pow_mul] at s
  have p := Nat.pow_le_pow_left s 2
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul] at p
  have q : (α+β)*w*2 ≤ γ := by nlinarith only [x,y]
  have h : 2^γ ≤ b^(t^4*w*2) := by
    rw [pow_mul,sq] at p
    exact Nat.le_of_mul_le_mul_right
      (p.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) q))) (by positivity)
  by_cases g : w = 0
  · simpa [g] using old
  have z : 0 < b := by
    have a := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
    by_contra! e
    have r : b = 0 := by omega
    rw [r,zero_pow (by positivity)] at h
    exact (by positivity : 0 < 2^γ).not_ge h
  exact h.trans (Nat.pow_le_pow_right z (by
    rw [show w*t^5 = t^4*w*t by ring]
    exact Nat.mul_le_mul_left _ big))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Set the coarse and fine bit counts so that the next marked cost is much smaller than the current fine count. -/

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
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

variable {v u D R J : ℕ}

def shadowBits (m v R i : ℕ) := m*(2*v^(R+i))
def wordRate (t : ℕ) := 2*2^(t^8)
def cardRate (t : ℕ) := t^5

theorem shadow_start {m : ℕ} (big : 16 ≤ v) (high : D < R+J) (cap : m ≤ v^D) :
    16*m^2 ≤ shadowBits m v R J := by
  unfold shadowBits
  rw [show 16*m^2 = m*(16*m) by ring]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul big cap).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by omega : 0 < v) high).trans (by omega)

theorem shadow_margin {m : ℕ} (big : 16 ≤ v) (a : AtScale v R i u) (cap : m ≤ v^D) :
    shadowBits m v R (i+1)*v^2 ≤ u^(D+R+4) := by
  have e := a.lower
  unfold shadowBits
  rw [mul_assoc,add_assoc D R,pow_add u D]
  refine Nat.mul_le_mul (cap.trans (Nat.pow_le_pow_left e D)) ?_
  rw [← add_assoc,pow_succ,show 2*(v^(R+i)*v)*v^2 = v^(R+i)*(2*v^3) by ring,pow_add u]
  refine Nat.mul_le_mul a.left ?_
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ v)).trans
    ((by rw [← pow_succ'] : v*v^3 = v^4).trans_le (Nat.pow_le_pow_left e _))

theorem shadow_done (m : ℕ) (a : AtScale v R i u) :
    m*u^R ≤ shadowBits m v R i := Nat.mul_le_mul_left _ a.right

theorem word_rate (t m : ℕ) : m*wordRate t = (m+m)*2^(t^8) := by
  unfold wordRate
  ring

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Across all bit scales the alphabet loses one logarithmic factor per step. The same global product count pays at each step. -/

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

theorem chunk_loop (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13000000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (time : 2*(m*wordRate t^z) ≤ l)
    (inside : S ⊆ C^m) (sep : UDSeparated S (invPower n 5))
    (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ A ⊆ C^(q*c.card), UDSeparated A ε → A.card ≤ 2^(v*B))
    (len : m*wordRate t^z*p ≤ q) (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ)
    (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (u^(D+R+4)))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*(t^16*n) ≤ B)
    (a : ℕ) (limit : a ≤ z) :
    ∃ T ⊆ C^(m*wordRate t^a), UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^shadowBits boundDim v R (z-a))) ∧
      2^B ≤ T.card^(cardRate t^a) := by
  induction a with
  | zero =>
    rw [pow_zero,mul_one,Nat.sub_zero,pow_zero]
    exact ⟨S,inside,sep,fun _ h => chunk_volume (dims _ h) (shadow_start vg start allow),
      by simpa using many⟩
  | succ a ih =>
    obtain ⟨A,d,e,f,g⟩ := ih (by omega)
    have cp : 0 < cardRate t := by unfold cardRate;positivity
    have wp : 0 < wordRate t := by unfold wordRate;positivity
    have an : A.Nonempty := by
      by_contra! h
      rw [h,card_empty,zero_pow (by positivity)] at g
      exact (by positivity : 0 < 2^B).not_ge g
    let j := z-(a+1)
    have step : z-a = j+1 := by unfold j;omega
    rw [step] at f
    obtain ⟨u,u₀⟩ := find_scale pr first j
    have ml : m*wordRate t^(a+1) ≤ m*wordRate t^z :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right wp limit)
    have tx := (Nat.mul_le_mul_left 2 ml).trans time
    have lx := (Nat.mul_le_mul_right p ml).trans len
    rw [pow_succ,← mul_assoc m,word_rate] at lx
    rw [pow_succ,← mul_assoc m,word_rate,show ∀ r : ℕ, 2*(r*2^(t^8)) =
      r*(2^(t^8)+2^(t^8)) from fun _ => by ring] at tx
    obtain ⟨T,w,y,a₁,i,h,s⟩ := reduce_cover act sub one sym big lo hi dim sm fine gap
      tx an d e f norm pos non room bound lx slack small (ind u u₀.lower) dims prec
    rw [pow_succ,← mul_assoc m,word_rate,pow_succ]
    have wc : 4*cardRate t^a ≤ 4*cardRate t^z :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right cp (by omega))
    refine ⟨T,w,y,fun i h => ?_,next_payment (by omega : 2 ≤ t) g s
      (mark_charge (by omega) (wc.trans wage) (shadow_margin vg u₀ allow) h)
      ((Nat.mul_le_mul wc (Nat.mul_le_mul_left _ dim)).trans rich)⟩
    obtain ⟨V,hv,b⟩ := a₁ i h
    exact ⟨V,hv.trans (Nat.pow_le_pow_right (by decide) (shadow_done boundDim u₀)),b⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Uniform local packing theorem on a family of summands. No independent multiplication of projection counts is assumed. -/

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

variable {w : ℕ}

theorem all_chunks (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13000000) (dim : finrank ℝ E ≤ n)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C l (invPower n 5) η)
    (pay : FineCells (C^l) ε (invPower n 5) (2^B))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower n 5)) (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (wp : 0 < w) (len : w^r ≤ l) (endpt : n^3 < (v/2)^r*B)
    (products : wordRate t^z*p*c.card ≤ w) (reach : 2*wordRate t^z ≤ w)
    (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ) (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (u^(D+R+4)))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*(t^16*n) ≤ B) :
    ∃ T ⊆ C^l, UDSeparated T (invPower n 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^(boundDim*(2*v^R)))) ∧
      2^B ≤ T.card^(cardRate t^z) := by
  obtain ⟨m,A,b,ml,g,a,e,y,h⟩ := chunk_window one big lo hi dim vg wp endpt len pay
    inside sep many
  have tx : 2*(m*wordRate t^z) ≤ l := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left m reach).trans ml
  have lx : m*wordRate t^z*p*c.card ≤ m*w := by
    rw [mul_assoc m,mul_assoc m]
    exact Nat.mul_le_mul_left m products
  obtain ⟨T,d,v₀,q,h₀⟩ := chunk_loop act sub one sym big lo hi dim sm fine gap tx
    a e y norm pos non room (fun _ u z => h _ (u.trans (pow_subset_pow_right one lx)) z)
    le_rfl slack small allow ind dims prec pr start first vg wage (rich.trans g) z le_rfl
  simp only [Nat.sub_self,shadowBits,Nat.add_zero] at q
  exact ⟨T,d.trans (pow_subset_pow_right one (by omega)),v₀,q,
    (Nat.pow_le_pow_right (by decide) g).trans h₀⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The logarithmic auxiliary parameter absorbs a fixed number of cover reductions. -/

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
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

variable {u v : ℕ}

theorem log_lower_slope (high : 64 ≤ k) :
    13000000*(k+1)+1 ≤ 2^k := by
  induction k,high using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ]
    omega

theorem local_log_small (high : 2^64 ≤ t) :
    t^13000000 ≤ 2^(t-1) := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have p := log_lower_slope a
  have w := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le _).trans ?_
  rw [← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem choose_local_log (high : 2^k ≤ u) (large : 2^64 ≤ k) :
    ∃ t : ℕ, 6000001 ≤ t ∧ t^13000000 ≤ u ∧ u ≤ 2^t := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have e := local_log_small (show 2^64 ≤ Nat.log 2 u+1 by omega)
  rw [Nat.add_sub_cancel] at e
  exact ⟨Nat.log 2 u+1,by omega,e.trans (Nat.pow_log_le_self 2
    (show u ≠ 0 from (lt_of_lt_of_le (by positivity) high).ne')),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The fixed number of iterations, the marked price and the terminal logarithmic loss fit in the auxiliary parameter. -/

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
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 50000000
variable {t i b : ℕ}
set_option exponentiation.threshold 50000000
variable {v u d B L R A : ℕ}

theorem local_wage (big : 6000001 ≤ t) (lo : t^13000000 ≤ u) (base : u ≤ v^2) :
    4*cardRate t^690003 ≤ v ∧
    4*cardRate t^690003*t^16 ≤ u := by
  have pp : 0 < t := by omega
  have a : 4*cardRate t^690003 ≤ t^3450016 := by
    unfold cardRate
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ t)).trans_eq (by rw [← pow_succ'])
  constructor
  · have h := Nat.pow_le_pow_left a 2
    rw [← pow_mul] at h
    by_contra! e
    exact (Nat.pow_lt_pow_left e (by decide : (2:ℕ) ≠ 0)).not_ge
      (h.trans ((Nat.pow_le_pow_right pp (by decide : 3450016*2 ≤ 13000000)).trans
        (lo.trans base)))
  refine (Nat.mul_le_mul_right _ a).trans ?_
  rw [← pow_add]
  exact (Nat.pow_le_pow_right pp (by decide : 3450016+16 ≤ 13000000)).trans lo

theorem local_endpoint (vg : 16 ≤ v) (base : u ≤ v^2) (b : 0 < B) :
    (u^3000001)^3 < (v/2)^40000000*B := by
  have z : v ≤ (v/2)^2 := by
    have a : v ≤ 3*(v/2) := by omega
    exact a.trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega))
  have t := Nat.pow_le_pow_left (base.trans (Nat.pow_le_pow_left z 2)) (3000001*3)
  rw [← pow_mul,← pow_mul] at t
  rw [← pow_mul]
  exact lt_of_le_of_lt t ((Nat.pow_lt_pow_right (by omega : 1 < v/2)
    (by decide : 2*2*(3000001*3) < 40000000)).trans_le (Nat.le_mul_of_pos_right _ b))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! All alphabet changes and all products used to mark summands fit in one window of words. -/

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
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 50000000
variable {t i b : ℕ}
set_option exponentiation.threshold 50000000
variable {v u d B L R A : ℕ}

theorem local_word_price (big : 6000001 ≤ t) (high : t^12 ≤ A) :
    wordRate t^690003 ≤ 2^A := by
  unfold wordRate
  rw [← pow_succ',← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have a : t^8+1 ≤ t^9 := by
    have b := Nat.mul_le_mul_left (t^8) (show 2 ≤ t by omega)
    have p := Nat.one_le_pow 8 t (by omega)
    rw [← pow_succ,show 8+1 = (9:ℕ) by rfl] at b
    omega
  refine (Nat.mul_le_mul a (by omega : 690003 ≤ t)).trans ?_
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 9+1 ≤ 12)).trans high

theorem local_word_count (big : 6000001 ≤ t) (high : t^12 ≤ A)
    (small : n ≤ (2^t)^13000000) :
    2*n ≤ 2^A := by
  have a := local_power_size big small (by decide : 1 ≤ 6130)
  rw [pow_one] at a
  refine (Nat.mul_le_mul_left 2 a).trans ?_
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 3 < 12)).trans_le high

theorem local_windows (big : 6000001 ≤ t) (high : t^12 ≤ A)
    (small : n ≤ (2^t)^13000000) (d : m ≤ n) (cost : p ≤ 2^A) (cap : 120000000*A ≤ L) :
    (2^(3*A))^40000000 ≤ 2^L ∧ wordRate t^690003*p*m ≤ 2^(3*A) ∧
      2*wordRate t^690003 ≤ 2^(3*A) := by
  have a := local_word_price big high
  have g := local_word_count big high small
  constructor
  · rw [← pow_mul,show 3*A*40000000 = 120000000*A by ring]
    exact Nat.pow_le_pow_right (by decide) cap
  constructor
  · refine (Nat.mul_le_mul (Nat.mul_le_mul a cost) (show m ≤ 2^A by omega)).trans_eq ?_
    rw [← pow_add,← pow_add,show A+A+A = 3*A by omega]
  refine (Nat.mul_le_mul_left 2 a).trans ?_
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have x := Nat.one_le_pow 12 t (by omega)
  omega

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Elementary dyadic comparisons for the four displacement scales. -/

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
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}
set_option exponentiation.threshold 25000000
variable {v u d B L R A : ℕ}

def wordEps (A : ℕ) : ℝ := ((2:ℝ)^A)⁻¹

theorem wordEps_pos (A : ℕ) : 0 < wordEps A := by unfold wordEps;positivity

theorem wordEps_mono (le : A ≤ L) : wordEps L ≤ wordEps A := by
  unfold wordEps
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)

theorem wordEps_mul (w : p ≤ 2^A) (le : A+k ≤ L) :
    (p:ℝ)*wordEps L ≤ wordEps k := by
  rw [wordEps,wordEps,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2^k) w).trans
    ((pow_add (2:ℕ) A k).symm.trans_le (Nat.pow_le_pow_right (by decide) le))

theorem wordEps_dbl (x : 0 < A) (w : 2*m ≤ 2^A) :
    wordEps (101*A) + 2*(m:ℝ)*wordEps (102*A) ≤ wordEps (100*A) := by
  have a := wordEps_mul w (by omega : A+101*A ≤ 102*A)
  push_cast at a
  refine (add_le_add le_rfl a).trans ?_
  rw [← two_mul]
  exact_mod_cast wordEps_mul (by decide : 2 ≤ (2:ℕ)^1) (by omega : 1+100*A ≤ 101*A)

theorem wordEps_fit (x : 0 < A) (pp : 0 < p) (w : p ≤ 2^A) :
    (p:ℝ)*wordEps (104*A) ≤ wordEps (102*A) ∧ wordEps (104*A) ≤ 1/2000 ∧
      wordEps (100*A) ≤ ((p:ℝ)^100)⁻¹ := by
  refine ⟨wordEps_mul w (by omega),?_,?_⟩
  · exact (wordEps_mono (by omega : 11 ≤ 104*A)).trans (by norm_num [wordEps])
  unfold wordEps
  rw [mul_comm,pow_mul]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.pow_le_pow_left w 100

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Compare the ambient, logarithmic, word and displacement scales. -/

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
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}
set_option exponentiation.threshold 25000000
variable {v u d B L R A : ℕ}

theorem local_inputs (big : 6000001 ≤ t) (lo : t^13000000 ≤ u) (hi : u ≤ 2^t) :
    t^4 ≤ u^3000001 ∧ u^3000001 ≤ (2^t)^13000000 ∧ t^12 ≤ u^694700 ∧
    120000000*u^694700 ≤ u^694875 ∧ 104*u^694700+t^7 ≤ 2^(t^2) ∧
    t^8 ≤ u^694875 ∧ 0 < u^694700 := by
  have tp : 0 < t := by omega
  have a := (Nat.le_self_pow (by decide : (13000000:ℕ) ≠ 0) t).trans lo
  have up : 0 < u := by omega
  have b : t^12 ≤ u^694700 := (Nat.pow_le_pow_right tp
    (by decide : 12 ≤ 13000000)).trans (lo.trans (Nat.le_self_pow
      (by decide : (694700:ℕ) ≠ 0) u))
  have q : 120000000 ≤ u := (by decide : 120000000 ≤ 6000001^2).trans ((Nat.pow_le_pow_left
    big 2).trans ((Nat.pow_le_pow_right tp (by decide : 2 ≤ 13000000)).trans lo))
  have c : 120000000*u^694700 ≤ u^694875 :=
    (Nat.mul_le_mul_right (u^694700) q).trans ((pow_succ' u 694700).symm.trans_le
      (Nat.pow_le_pow_right up (by decide : 694700+1 ≤ 694875)))
  refine ⟨(Nat.pow_le_pow_right tp (by decide : 4 ≤ 13000000)).trans (lo.trans
      (Nat.le_self_pow (by decide : (3000001:ℕ) ≠ 0) u)),
    (Nat.pow_le_pow_left hi 3000001).trans (Nat.pow_le_pow_right (by positivity) (by decide)),
    b,c,?_,(Nat.pow_le_pow_right tp (by decide : 8 ≤ 12)).trans (b.trans
      (Nat.pow_le_pow_right up (by decide))),by positivity⟩
  have w := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 12)).trans b
  refine le_trans (by omega : 104*u^694700+t^7 ≤ u^694875) ((Nat.pow_le_pow_left hi _).trans ?_)
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Explicit simultaneous packing on small summands. The only smaller-dimensional input is CoveredProducts at the given parameter. -/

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

theorem all_small_chunks (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^13000000 ≤ u) (hi : u ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^694875)) (invPower (u^3000001) 5) (wordEps (u^694875)))
    (pay : FineCells (C^(2^(u^694875))) (wordEps (101*u^694700)) (invPower (u^3000001) 5) (2^B))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^3000001) 5)) (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (rp : 0 < R) (rmax : R ≤ 3000001) (start : D < R+690003)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ x ≥ v, CoveredProducts p boundDim (2^(boundDim*x^R)) (x^(D+R+4)))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (blocks : c.card ≤ u^3000001)
    (base : u ≤ v^2) (pp : 0 < p) (cost : p ≤ 2^(u^694700)) (rich : u*u^3000001 ≤ B) :
    ∃ T ⊆ C^(2^(u^694875)), UDSeparated T (invPower (u^3000001) 5) ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^(boundDim*(2*v^R)))) ∧ 2^B ≤ T.card^u := by
  have tp : 0 < t := by omega
  have up := (pow_pos tp _).trans_le lo
  have vg : 9900001 ≤ v := by
    by_contra! e
    have a := (Nat.pow_le_pow_left big 3).trans ((Nat.pow_le_pow_right tp
      (by decide : 3 ≤ 13000000)).trans (lo.trans base))
    have h := a.trans (Nat.pow_le_pow_left e.le 2)
    exact (by decide : ¬ (6000001:ℕ)^3 ≤ 9900001^2) h
  obtain ⟨a,b,d,f,h,j,g⟩ := local_inputs big lo hi
  obtain ⟨x,y,q⟩ := local_windows big d b blocks cost f
  obtain ⟨z,r⟩ := local_wage big lo base
  have bx := (Nat.mul_le_mul_left 2 blocks).trans (local_word_count big d b)
  have v₀ : 16 ≤ v := by omega
  have en := local_endpoint v₀ base (lt_of_lt_of_le (by positivity) rich)
  obtain ⟨sl,sm,pr⟩ := wordEps_fit g pp cost
  have w := (Nat.mul_le_mul_right (u^3000001) r).trans rich
  rw [mul_assoc (4*cardRate t^690003)] at w
  obtain ⟨T,e₁,e₂,e₃,e₄⟩ := all_chunks act sub one sym big a b dim (wordEps_mono j) h
    gap pay inside sep many norm (wordEps_pos _).le (wordEps_pos _).le (wordEps_dbl g bx)
    (by positivity) x en y q sl sm allow ind dims pr rp start (by omega) v₀ z w
  have full : 0 < T.card := by
    by_contra! bad
    have cp : 0 < cardRate t := by unfold cardRate;positivity
    rw [show T.card = 0 by omega,zero_pow (by positivity)] at e₄
    exact (by positivity : 0 < 2^B).not_ge e₄
  refine ⟨T,e₁,e₂,e₃,e₄.trans (Nat.pow_le_pow_right full ?_)⟩
  have lr := (Nat.le_mul_of_pos_right _ (pow_pos tp 16)).trans r
  omega

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The tensor square of a matrix multiplies and takes traces as expected. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

def tensorBoth (A : E →L[ℝ] E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (TensorProduct.map A.toLinearMap A.toLinearMap).toContinuousLinearMap

theorem both_pure (A : E →L[ℝ] E) (x y : E) :
    tensorBoth A (x ⊗ₜ[ℝ] y) = A x ⊗ₜ[ℝ] A y := by
  rw [tensorBoth,LinearMap.coe_toContinuousLinearMap',TensorProduct.map_tmul]
  rfl

theorem both_mul (A B : E →L[ℝ] E) :
    tensorBoth (A*B) = tensorBoth A * tensorBoth B := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    change _ = tensorBoth A (tensorBoth B (x ⊗ₜ[ℝ] y))
    rw [both_pure,both_pure,both_pure]; rfl
  | add x y a b => rw [map_add,map_add,a,b]

theorem both_ad (V : Rot E) : tensorBoth (op V) = op (adRot V) := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x y => rw [both_pure]; rfl
  | add x y a b => rw [map_add,map_add,a,b]

theorem both_trace (A : E →L[ℝ] E) : realTr (tensorBoth A) = realTr A ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis (b.tensorProduct b),realTr_basis b,sq,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',both_pure,inner_tmul]

theorem both_adj (A : E →L[ℝ] E) : adjoint (tensorBoth A) = tensorBoth (adjoint A) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left]
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | tmul z u =>
      rw [both_pure,both_pure,inner_tmul,inner_tmul,adjoint_inner_left,adjoint_inner_left]
    | add v w h k => rw [map_add,inner_add_right,inner_add_right,h,k]
  | add x y a b => rw [map_add,inner_add_left,inner_add_left,a,b]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
