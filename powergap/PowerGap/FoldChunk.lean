/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldCost

/-! Simultaneous covers via the displacement estimate. Adapted from LocalChunkReduce, LocalChunkLoop and LocalChunkAll. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace ShortProbes
open Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ}
set_option exponentiation.threshold 25000000

variable [∀ i, FiniteDimensional ℝ (F' i)] [DecidableEq J]
  {L d B v D R z w β : ℕ} {ν : ℝ}

omit [FiniteDimensional ℝ E] in
theorem reduce_window (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (shift : MoveAt C P l t k ν β)
    (time : m ≤ l)
    (ne : S.Nonempty) (inside : S ⊆ C^m) (sep : UDSeparated S ν)
    (cover : ∀ i ∈ c, Shadow P i S (1/2000) (2^M))
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ A ⊆ C^(q*c.card), UDSeparated A ε → A.card ≤ 2^B)
    (len : (m+m)*2^(t^8)*p ≤ q) (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ)
    (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000) (ih : CoveredProducts p d (2^L) N)
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ d)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹) :
    ∃ T ⊆ C^((m+m)*2^(t^8)), UDSeparated T ν ∧
      (∀ i ∈ c, Shadow P i T (1/2000) (2^L)) ∧ ∃ j : ℕ, N*j ≤ B ∧
      S.card ≤ 2^(M*j)*(T.card^(t^4)*2^β) := by
  obtain ⟨b,h,u,w⟩ := mark_price act sub one norm pos non room bound (2^N)
  obtain ⟨A,x,y⟩ := cluster_many (b := b) ne (fun _ v => cover _ (h v))
  obtain ⟨T,j,v,s⟩ := shift time
    x.2.1 (x.1.trans inside) (fun _ a _ b e => sep _ (x.1 a) _ (x.1 b) e) y
  refine ⟨T,j.trans (filter_subset _ _),v,chunk_descend act sub one sym j (by positivity)
    len slack small ih dims prec (Nat.one_le_pow _ _ (by decide)) w,b.card,?_,?_⟩
  · rw [← pow_mul] at u
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u
  rw [pow_mul]
  exact x.2.2.trans (Nat.mul_le_mul_left _ s)

omit [FiniteDimensional ℝ E] in
theorem window_loop (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t)
    (shift : MoveAt C P l t k ν β)
    (time : m*wordRate t^z ≤ l)
    (inside : S ⊆ C^m) (sep : UDSeparated S ν)
    (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ A ⊆ C^(q*c.card), UDSeparated A ε → A.card ≤ 2^(v*B))
    (len : m*wordRate t^z*p ≤ q) (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ)
    (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (fineBits boundDim v R u))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*β ≤ B)
    (a : ℕ) (limit : a ≤ z) :
    ∃ T ⊆ C^(m*wordRate t^a), UDSeparated T ν ∧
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
    have tx : m*wordRate t^a ≤ l :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right wp (by omega : a ≤ z))).trans time
    have lx := (Nat.mul_le_mul_right p ml).trans len
    rw [pow_succ,← mul_assoc m,word_rate] at lx
    obtain ⟨T,w,y,a₁,i,h,s⟩ := reduce_window act sub one sym shift
      tx an d e f norm pos non room bound lx slack small (ind u u₀.lower) dims prec
    rw [pow_succ,← mul_assoc m,word_rate,pow_succ]
    have wc : 4*cardRate t^a ≤ 4*cardRate t^z :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right cp (by omega))
    refine ⟨T,w,y,fun i h => ?_,next_payment (by omega : 2 ≤ t) g s
      (mark_charge (by omega) (wc.trans wage) (shadow_fine (m:=boundDim) u₀.left) h)
      ((Nat.mul_le_mul_right _ wc).trans rich)⟩
    obtain ⟨V,hv,b⟩ := a₁ i h
    exact ⟨V,hv.trans (Nat.pow_le_pow_right (by decide) (shadow_done boundDim u₀)),b⟩

theorem window_chunks (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^14900000) (dim : finrank ℝ E ≤ n)
    (shift : MoveAt C P l t k (invPower n 5) β)
    (pay : FineCells (C^l) ε (invPower n 5) (2^B))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower n 5)) (many : 2^B ≤ S.card)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (wp : 0 < w) (len : w^r ≤ l) (endpt : n^3 < (v/2)^r*B)
    (products : wordRate t^z*p*c.card ≤ w) (reach : 2*wordRate t^z ≤ w)
    (slack : (p:ℝ)*((2:ℝ)^k)⁻¹ ≤ ρ) (small : ((2:ℝ)^k)⁻¹ ≤ 1/2000)
    {boundDim : ℕ} (allow : boundDim ≤ v^D)
    (ind : ∀ u ≥ v, CoveredProducts p boundDim (2^(boundDim*u^R)) (fineBits boundDim v R u))
    (dims : ∀ i ∈ c, finrank ℝ (F' i) ≤ boundDim)
    (prec : δ ≤ ((p:ℝ)^100)⁻¹)
    (pr : 0 < R) (start : D < R+z) (first : 2*R+1 ≤ v) (vg : 16 ≤ v)
    (wage : 4*cardRate t^z ≤ v) (rich : 4*cardRate t^z*β ≤ B) :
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
  obtain ⟨T,d,v₀,q,h₀⟩ := window_loop act sub one sym big shift (by omega : m*wordRate t^z ≤ l)
    a e y norm pos non room (fun _ u z => h _ (u.trans (pow_subset_pow_right one lx)) z)
    le_rfl slack small allow ind dims prec pr start first vg wage (rich.trans g) z le_rfl
  simp only [Nat.sub_self,shadowBits,Nat.add_zero] at q
  exact ⟨T,d.trans (pow_subset_pow_right one (by omega)),v₀,q,
    (Nat.pow_le_pow_right (by decide) g).trans h₀⟩

end ShortProbes
end BGT.Gap.Power.Rotations
