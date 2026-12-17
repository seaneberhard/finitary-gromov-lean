/- This file adapts the digit count of Anish Gupta,
GrowthGap.WideDigits, at revision 2e68fdef246ac4b50fc6c8b9e72a158409d532f5.
The digit base and the radius are independent parameters. Apache-2.0. -/
module
public import GrowthGap.PolynomialLift
public import GrowthGap.WideDigits
public import GrowthGap.ShortChain

/-! A length-independent relative budget for arbitrary short subnormal series. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Walks Subgroup Squared
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S X : Finset G}
  {H K : Subgroup G} {q r L j m R : ℕ}

/-- The whole terminal marking is retained after every digit. -/
def Code (S : Finset G) (L q j : ℕ) (H : Subgroup G) : Prop :=
  ∃ A ⊆ S^(L*(3*(q-1))*j+1), A.card = q^j*S.card ∧
    ∀ x ∈ A, ∃ t ∈ H, ∃ u ∈ S, x = t*u

theorem Code.start : Code S L q 0 H :=
  ⟨S,by simp,by simp,fun x hx => ⟨1,H.one_mem,x,hx,(one_mul x).symm⟩⟩

theorem Code.mono (a : Code S L q j H) (le : H ≤ K) : Code S L q j K := by
  obtain ⟨A,inc,size,h⟩ := a
  refine ⟨A,inc,size,fun x hx => ?_⟩
  obtain ⟨t,ht,p,hp,rfl⟩ := h x hx
  exact ⟨t,le ht,p,hp,rfl⟩

/-- A step with a character invisible on the preceding subgroup buys a fresh
factor of q. No bound on the number of intervening finite steps is needed. -/
theorem Code.step (a : Code S L q j H) (s : Alphabet S) (lo : 2 ≤ L)
    (xs : X ⊆ S^L) (sub : H ≤ gen X) (neq : ¬Enough (gen X) H) :
    Code S L q (j+1) (gen X) := by
  unfold Enough at neq
  push Not at neq
  obtain ⟨f,zero,nz⟩ := neq
  obtain ⟨y,hy,pos,bd⟩ := extreme (section_alpha s (gen X) L) (section_gen s xs le_rfl) f nz
  obtain ⟨ys,yx⟩ := section_spec.mp hy
  obtain ⟨A,inc,size,form⟩ := a
  let T := (univ : Finset (Fin q)) ×ˢ A
  let d := fun v : Fin q × G => y^(3*v.1.val)*v.2
  have inj : Set.InjOn d T := by
    rintro ⟨i,x⟩ h₁ ⟨k,z⟩ h₂ e
    obtain ⟨a,ha,u,hu,rfl⟩ := form x (mem_product.mp h₁).2
    obtain ⟨b,hb,v,hv,rfl⟩ := form z (mem_product.mp h₂).2
    have eq : i = k := Fin.ext (unique_digit s f zero sub yx pos bd lo ha hb hu hv e)
    subst k
    exact Prod.ext rfl (mul_left_cancel e)
  refine ⟨T.image d,?_,?_,?_⟩
  · intro z hz
    obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp hz
    have cost : L*(3*i.val) ≤ L*(3*(q-1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (by omega))
    rw [Nat.mul_succ,add_right_comm,add_comm]
    exact mem_power (s.pad (repeated ys _) cost) (inc (mem_product.mp hx).2)
  · rw [card_image_of_injOn inj,card_product,card_univ,Fintype.card_fin,size,pow_succ',mul_assoc]
  intro z hz
  obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨t,ht,u,hu,rfl⟩ := form x (mem_product.mp hx).2
  exact ⟨_,(gen X).mul_mem ((gen X).pow_mem yx (3*i.val))
    (sub ht),u,hu,(mul_assoc _ _ _).symm⟩

theorem Code.limit (a : Code S L q j H) (s : Alphabet S)
    (room : L*(3*(q-1))*j+1 ≤ R) (cap : (S^R).card < q^j*S.card) : False := by
  obtain ⟨A,inc,size,_⟩ := a
  exact cap.not_ge (size.ge.trans (card_le_card (inc.trans (pow_subset_pow_right s.unit room))))

/-- The radius for the rank test is independent of the cyclic lifting radius. -/
theorem ascent (chain : ShortChain (S^L) H) (s : Alphabet S) (lo : 2 ≤ L)
    (rp : 0 < r) (rankRoom : L*(3*(q-1))*r+1 ≤ R)
    (rankCap : (S^R).card < q^r*S.card)
    (cyclicRoom : m*(2*(L*(24*r^2))+L)+1 ≤ R)
    (cyclicCap : (S^R).card < 2^m*S.card) :
    ∃ j < r, Code S L q j H ∧ PowerRank H j ∧ Virtual H := by
  induction chain with
  | @start H short =>
    have fin : Finite H := Finite.of_injective (fun x : H => (⟨x.val,short x x.property⟩ : ↥(S^L)))
      (fun _ _ h => Subtype.ext (congrArg (fun y : ↥(S^L) => y.val) h))
    exact ⟨0,rp,Code.start,rank_finite fin,virtual_finite fin⟩
  | cover _ le _ c ih =>
    obtain ⟨j,ju,box,p,w⟩ := ih
    have v : Covers _ _ := ⟨_,c⟩
    exact ⟨j,ju,box.mono le,p.extend le v,w.extend le v⟩
  | @cyclic Y g _ sub hg norm ih =>
    obtain ⟨j,ju,box,p,w⟩ := ih
    have le := base_le (gen Y) g
    by_cases e : Enough (extendBy (gen Y) g) (gen Y)
    · let : Group.FG (extendBy (gen Y) g) := by rw [← gen_insert]; exact gen_fg _
      have c := e.covers le (extend_derived norm)
      exact ⟨j,ju,box.mono le,p.extend le c,w.extend le c⟩
    have nb : Code S L q (j+1) (extendBy (gen Y) g) := by
      rw [← gen_insert] at le e ⊢
      exact box.step s lo (insert_subset hg sub) le e
    have h : j + 1 < r := by
      by_contra bad
      have eq : j+1 = r := by omega
      rw [eq] at nb
      exact nb.limit s rankRoom rankCap
    exact ⟨j+1,h,nb,p.cyclic norm,
      polynomial_cyclic s lo rp sub hg norm (p.mono ju.le) w cyclicCap cyclicRoom⟩

/-- Linear dependence on L, cubic dependence on the log-volume parameter.
The form at a larger radius follows by monotonicity. -/
theorem ascent_binary (chain : ShortChain (S^L) H) (s : Alphabet S) (lo : 2 ≤ L)
    (mp : 1 ≤ m) (room : 50*m^3*L ≤ R)
    (cap : (S^R).card < 2^m*S.card) :
    PowerRank H (m-1) ∧ Virtual H := by
  have x : 1 ≤ m*L := by exact Nat.succ_le_of_lt (Nat.mul_pos mp (by omega))
  have y : m*L ≤ m^3*L := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have a : L*(3*(2-1))*m+1 ≤ 50*m^3*L := by norm_num; nlinarith only [x,y]
  have b : m*(2*(L*(24*m^2))+L)+1 ≤ 50*m^3*L := by nlinarith only [x,y]
  obtain ⟨j,hj,_,p,w⟩ := ascent chain s lo mp (a.trans room) cap (b.trans room) cap
  exact ⟨p.mono (by omega),w⟩

theorem ascent_generated (chain : ShortChain (S^L) (⊤ : Subgroup G))
    (s : Alphabet S) (lo : 2 ≤ L) (mp : 1 ≤ m) (room : 50*m^3*L ≤ R)
    (cap : (S^R).card < 2^m*S.card) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ Group.IsNilpotent K := by
  obtain ⟨K,_,fi,nil⟩ := (ascent_binary chain s lo mp room cap).2
  exact ⟨K,fi.finiteIndex,nil⟩

end BGT.Gap.Power
