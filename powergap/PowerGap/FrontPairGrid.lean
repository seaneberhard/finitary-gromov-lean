/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGateHalt
public import PowerGap.FrontGateAttach
public import PowerGap.FrontDirect
public import PowerGap.FrontPairTest

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! Keep the exact word length after damping, leaving time for one further local transfer. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

open scoped Classical
variable {P J y : ℕ} [FiniteDimensional ℝ E] [Nontrivial E]
    {u : Model E} {d f : Finset u.idx}

theorem Grid.damp_twice (a : Grid t n k b P J q p v D R z w r η ε)
    (dim : finrank ℝ E ≤ n) (sub : ∀ X ∈ C, X ∈ u.act.range)
    (sym : symmetric C = C) (gap : Narrow C (P^4) η)
    (dur : 2^(t^8) ≤ P)
    (halt : Halt u (d ∪ f) (C^(2^(t^8)*P^3)) k n y)
    (room₀ : (q*(2*v^R)*J+(n*y*t^4+t^16*n))*cardRate t^z < b)
    (dims : ∀ i ∈ d, finrank ℝ (u.block i).pts ≤ q) (size : d.card ≤ J)
    (inside : T ⊆ nearby u.readAt f C (2^(t^8)) (((2:ℝ)^k)⁻¹))
    (sep : UDSeparated T (invPower n 5)) (many : 2^b ≤ T.card) : False := by
  classical
  have short : T ⊆ C^(2^(t^8)) := inside.trans (filter_subset _ _)
  have subT : ∀ X ∈ T, X ∈ u.act.range := fun _ x => closed_word sub (short x)
  have motion := sym_small (b:=f) u.actions subT (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹)
    (fun _ x => (mem_filter.mp (inside x)).2)
  have length : (symmetric T)^(P^3) ⊆ C^(2^(t^8)*P^3) := by
    rw [← sym]
    exact sym_words (by rwa [sym]) le_rfl
  have wide : (symmetric T)^(P^3) ⊆ C^(P^4) := by
    have bnd : 2^(t^8)*P^3 ≤ P^4 := by rw [show P^4=P*P^3 by ring]; gcongr
    rw [← sym]
    exact sym_words (by rwa [sym]) bnd
  exact a.exclude_part dim (sym_in subT) (mem_insert_self _ _) (symmetric_eq _)
    (gap.sub wide) (fun _ x => mem_insert_of_mem (mem_union_left _ x))
    sep many (fun K z => halt K (z.trans length)) room₀ motion dims size

theorem Grid.forbid_twice [Finite I] (a : Grid t n k b P J q p v D R z w r η ε)
    (dim : finrank ℝ E ≤ n) (dur : 2^(t^8) ≤ P)
    (ne : s.Nonempty) (many : 2^(b*t^4+t^16*n) ≤ s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 5 < ud (B i) (B j))
    (sub : ∀ i ∈ s, B i ∈ u.act.range)
    (gap : Narrow (relatives s B) (P^4) η)
    (halt : Halt u (d ∪ f) (relatives s B^(2^(t^8)*P^3)) k n y)
    (room₀ : (q*(2*v^R)*J+(n*y*t^4+t^16*n))*cardRate t^z < b)
    (dims : ∀ i ∈ d, finrank ℝ (u.block i).pts ≤ q) (size : d.card ≤ J)
    (stable : ∀ j ∈ f, FixedOn s (fun i => u.readAt j (B i))) : False := by
  classical
  have g := a.params
  have one := rel_one (R:=B) ne
  have src : ∀ X ∈ relatives s B, X ∈ u.act.range := by
    intro X x
    obtain ⟨i,hi,j,hj,rfl⟩ := unpack x
    exact u.act.range.mul_mem (u.act.range.inv_mem (sub _ hi)) (sub _ hj)
  have short : 2^(t^8)+2^(t^8) ≤ P^4 := by
    have e := a.pwr
    have v : 2 ≤ P := (Nat.le_self_pow (by have := g.large; positivity : t^8 ≠ 0) 2).trans dur
    exact (Nat.add_le_add dur dur).trans ((by omega : P+P ≤ 2*P).trans
      ((Nat.mul_le_mul_right _ v).trans ((sq P).symm.le.trans
        (Nat.pow_le_pow_right e (by decide)))))
  have near := gap.sub (pow_subset_pow_right one short)
  have cg := near.gap one (a.bounds size).1 le_rfl
  have fixed : ∀ X ∈ relatives s B, Motion u.readAt f X (1/4) := by
    intro X x j hj
    obtain ⟨i,hi,k,hk,rfl⟩ := unpack x
    rw [u.actions.mul j (u.act.range.inv_mem (sub _ hi)) (sub _ hk),u.actions.inv j (sub _ hi),
      ud.unit_rel]
    exact (stable _ hj _ hi _ hk).trans (by norm_num)
  obtain ⟨T,hT,vT,uT⟩ := u.actions.transfer src g.large g.lower g.upper dim g.tiny g.fine
    cg fixed ne (R:=B) rfl sep
  exact a.damp_twice dim src (relative_symmetric ne) gap dur halt room₀ dims size hT vT
    (after_damping many dim (by have := g.large; omega) uT)

end

/-! The root gap and two covers give a contradiction. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

open scoped Classical
variable {P J y : ℕ} [FiniteDimensional ℝ E] [Nontrivial E]
    {u : Model E} {d f : Finset u.idx}

theorem Grid.no_gate [Finite I] {c₀ r₀ y₀ : ℕ} (a : Grid t n k b P J q p v D R z w r η ε)
    (v₀ : Case G W l n h c₀) (dur : 2^(t^8) ≤ P)
    (length : P^4*2 ≤ l)
    (bound : finrank ℝ E ≤ J*r₀) (rp : 0 < r₀)
    (e : 0 ≤ δ) (apart : invPower n 5 + 2*δ ≤ 1/2000)
    (fit : 2*((P:ℝ)^4*(2*δ)+((l:ℝ)^100)⁻¹) ≤ η) (tiny : η ≤ 1/4000)
    (ne : s.Nonempty) (many : 2^(b*t^4+t^16*n) ≤ s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/2000 < ud (B i) (B j))
    (mem : ∀ i ∈ s, B i ∈ G)
    (idK : (2:ℝ)^k=(P:ℝ)^8) (sm : η ≤ invPower n 5)
    (room₀ : (q*(2*v^R)*J+(n*y*t^4+t^16*n))*cardRate t^z < b)
    (time : 4*(2^(t^8))^2 ≤ P)
    (cost : n*y₀+(n*y₀*t^4+t^16*n) ≤ n*y)
    (obj : Gated s B q r₀ y₀ P δ) : False := by
  classical
  obtain ⟨M,Z,f₁,num,close,J₀,cap⟩ := obj
  let d := univ.filter (fun i : M.idx => finrank ℝ (M.block i).pts ≤ q)
  let f := univ.filter (fun j : M.idx => FixedOn s (fun i => f₁ i j))
  have sub : ∀ i ∈ s, M.act (f₁ i) ∈ M.act.range := fun i _ => ⟨f₁ i,rfl⟩
  have ap : Approx s B (fun i => M.act (f₁ i)) Z δ := close
  have cg := v₀.shadow (ap.admits mem) (by positivity) length
    (by rw [Nat.cast_pow]; exact fit) tiny
  have size : d.card ≤ J := by
    have all := Nat.le_of_mul_le_mul_right (num.trans bound) rp
    exact (card_le_univ d).trans all
  refine a.forbid_twice (d:=d) (f:=f) v₀.dim dur ne many (ap.apart sep apart) sub cg
    ?_ room₀ (fun _ x => (mem_filter.mp x).2) size ?_
  · have flags : ∀ j, Flag s M f₁ q j → j ∈ d ∪ f := by
      intro j h
      exact mem_union.mpr (h.imp (fun e => mem_filter.mpr ⟨mem_univ _,e⟩)
        fun e => mem_filter.mpr ⟨mem_univ _,e⟩)
    refine cap.halt a.params v₀.dim ne cg sm (a.bounds size).1 idK flags ?_ ?_
    · convert Nat.mul_le_mul_right (P^3) time using 1 <;> ring
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ v₀.dim)
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ v₀.dim)) le_rfl)).trans cost
  intro j hj
  simp only [M.read_act]
  exact (mem_filter.mp hj).2

end

/-! One of the two searches must find a block. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

open scoped Classical
variable {P J y : ℕ} [FiniteDimensional ℝ E]
    {u : Model E} {d f : Finset u.idx}

theorem Grid.both_tiers {c₀ r₀ z₀ e Q y₀ : ℕ} (a : Grid t n k b P J q p v D R z w r η ε)
    (v₀ : Case G W l n h c₀) (dur : 2^(t^8) ≤ P)
    (length : P^4*2 ≤ l) (time : 4*(2^(t^8))^2 ≤ P)
    (exp : 0 < h) (bound : n ≤ J*e)
    {sched : Schedule n 1 r₀ 0} {c₁ : Schedule Q 1 z₀ 0}
    (tiers : Tiers sched c₁ q e P σ)
    (apart : invPower n 5 + 2*(2*σ) ≤ 1/2000)
    (fit : 2*((P:ℝ)^4*(2*(2*σ))+((l:ℝ)^100)⁻¹) ≤ η) (tiny : η ≤ 1/4000)
    (idK : (2:ℝ)^k=(P:ℝ)^8) (sm : η ≤ invPower n 5)
    (room₀ : (q*(2*v^R)*J+(n*y*t^4+t^16*n))*cardRate t^z < b)
    (cost : b*t^4+t^16*n + 6*n*y₀ ≤ h)
    (last : n*y₀+(n*y₀*t^4+t^16*n) ≤ n*y) :
    Hit c₁ q y₀ P G.attach (fun x => (x : Rot E)) ∨
    PairHit sched Q y₀ P G.attach (fun x => (x : Rot E)) := by
  classical
  have : Nontrivial E := v₀.positive exp
  have hi := v₀.high
  have ne : G.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hi)
  have pos : 0 ≤ σ := by
    obtain ⟨v,w,_⟩ := tiers.upper 0 (by rw [zero_mul]; exact sched.np)
    linarith only [v,w,sched.initial]
  let B : ↥G → Rot E := fun x => x.1
  have num : 2^h ≤ G.attach.card := by rw [card_attach]; exact hi
  by_cases rank : z₀ ≤ finrank ℝ E
  · by_contra! fail
    obtain ⟨u,k,m⟩ := tiers.test fail.1 fail.2 (attach_nonempty_iff.mpr ne) rank v₀.dim
    exact a.no_gate v₀ dur length (v₀.dim.trans bound) tiers.pos (by positivity)
      apart fit tiny k.2.1 (keep_many num k cost)
      (fun i _ j _ d => v₀.packed _ i.2 _ j.2 (fun e => d (Subtype.ext e)))
      (fun i _ => i.2) idK sm room₀ time last m
  have jpos : 0 < J := Nat.pos_of_ne_zero fun g => by
    rw [g,zero_mul] at bound
    exact sched.np.not_ge bound
  have many := (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.le_add_right _ _).trans cost)).trans num
  have off : Controlled G.attach B q (finrank ℝ E) y P (2*σ) :=
    Controlled.stop tiers.big le_rfl (by positivity) (.inl ((lt_of_not_ge rank).le.trans tiers.low))
  exact (a.no_control v₀ dur length (Nat.le_mul_of_pos_left _ jpos)
    (Module.finrank_pos_iff.mpr this) (by positivity) apart fit tiny
    (attach_nonempty_iff.mpr ne) many
    (fun i _ j _ d => v₀.packed _ i.2 _ j.2 (fun e => d (Subtype.ext e)))
    (fun i _ => i.2) idK sm room₀ off).elim

end

end Front
end BGT.Gap.Power.Rotations
