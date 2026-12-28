/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetTraceSample

/-! Exact Taylor separation for every family satisfying the distance alternative. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Sublist
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled divisors)

open Growth.ScalarGrid.Row (Distinct totalMass totalDegreeCost)
variable [Fintype σ] {α : Type} [Fintype α] [DecidableEq α] {w : α → σ → ℂ}
  {S : Finset σ} {m : σ → σ} {r : α → ℕ} {L A J p : ℕ} {D : ℝ}

theorem sample_selector (c : ∀ i, Sampled (r i) (w i) S A L) (h : ∀ i, Paired m (w i) S)
    (dist : Distinct w S univ) (rl : ∀ i, r i ≤ L) (ap : 0 < A) (k : 0 < S.card)
    (budget : S.card ≤ A^2*J) (pow : S.card*L ≤ 2^p)
    (de : ∀ i, totalDegreeCost (r i) L A J S.card p ≤ D)
    (small : Row.error S.card J A L * liftCost J (scaleAt S.card L D) ≤ 1/2)
    (i : α) :
    ∃ Q : Poly, (∀ j, Q-(if j = i then 1 else 0) ∈ (atPoint (w j))^(J+1)) ∧
      (Q.totalDegree:ℝ) ≤ D + ↑J ∧
      mass Q ≤ totalMass S.card J L * liftCost J (scaleAt S.card L D) * 2 := by
  let t := scaleAt S.card L D
  obtain ⟨pd,tp,ta,_,g⟩ := common_scale ap (de i) pow
  have good : ∀ j, CostRange (r j) L A J S.card t :=
    fun j => (common_scale ap (de j) pow).2.2.2.1
  have pm : 0 ≤ totalMass S.card J L := by unfold totalMass allowanceMass; positivity
  obtain ⟨Q,vals,deg,cost⟩ := TaylorJet.select (fun j => (c j).unit) tp ta pd pm small
    (sample_frame c h dist rl ap k budget de good g) i
  refine ⟨Q,fun j => ?_,deg,cost⟩
  apply unscale_pair tp
  rw [vals]
  split
  · rw [map_one,cut_fix (by simp)]
  · rw [map_zero,map_zero]

end Growth.ScalarGrid.Sublist

end

/-! A sample and its coordinatewise inverse in independent polynomial variables. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Sublist
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled divisors)

variable {k N A L s : ℕ} {ε : ℝ}

abbrev Pair (k : ℕ) := Fin k ⊕ Fin k

def retained (k : ℕ) : Finset (Pair k) := univ.map Function.Embedding.inl

def twin (x : Fin k → ℂ) : Pair k → ℂ := Sum.elim x (fun j => (x j)⁻¹)

theorem retained_card (k : ℕ) : (retained k).card = k := by
  rw [retained,card_map,card_univ,Fintype.card_fin]

theorem retained_mem (i : Fin k) : Sum.inl i ∈ retained k :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem paired {x : Fin k → ℂ} (u : ∀ a, ‖x a‖ = 1) : Paired Sum.swap (twin x) (retained k) := by
  constructor
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact u j
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rfl

theorem pair_sample {Z : Fin N → ℂ} (c : Controlled s Z ε)
    (φ : Fin k ↪ Fin N) (ap : 0 < A) (kp : 0 < k)
    (room : 8*((N:ℝ)+((A+1)/2:ℕ)*ε) ≤ (k:ℝ)*((A+1)/2:ℕ))
    (L : ℕ) : Sampled s (twin (Z ∘ φ)) (retained k) A L := by
  let e : Pair k → Fin N := Sum.elim φ φ
  apply sample c _ e _ _ ap _ _ L
  · intro i
    cases i with
    | inl j => exact c.root _
    | inr j => exact (inv_pow _ _).trans (by rw [Function.comp_apply,c.root,inv_one])
  · intro i hi j hj h
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    exact congrArg Sum.inl (φ.injective (show φ a = φ b from h))
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    rfl
  · rwa [retained_card]
  · rwa [Fintype.card_fin,retained_card]

theorem pair_distinct {α : Type} [Fintype α] {x : α → Fin k → ℂ} (h : Function.Injective x) :
    Row.Distinct (fun i => twin (x i)) (retained k) univ := by
  intro i _ j _ e
  exact h (funext fun a => e _ (retained_mem a))

end Growth.ScalarGrid.Sublist

end

/-! Separation of arbitrary distinct sublists with a common trace budget. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Sublist
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump Growth.ScalarGrid.TaylorJet

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Farey (gap mismatch Controlled divisors)

open Growth.ScalarGrid.Row (totalMass totalDegreeCost)
variable {α : Type} [Fintype α] [DecidableEq α] {k N A L J p : ℕ}
    {Z : α → Fin N → ℂ} {r : α → ℕ} {D ε : ℝ}

theorem paired_selector (c : ∀ i, Controlled (r i) (Z i) ε) (φ : α → Fin k ↪ Fin N)
    (dist : Function.Injective (fun i => Z i ∘ φ i))
    (rl : ∀ i, r i ≤ L) (ap : 0 < A) (kp : 0 < k)
    (room : 8*((N:ℝ)+((A+1)/2:ℕ)*ε) ≤ (k:ℝ)*((A+1)/2:ℕ))
    (budget : k ≤ A^2*J) (pow : k*L ≤ 2^p)
    (de : ∀ i, totalDegreeCost (r i) L A J k p ≤ D)
    (small : Row.error k J A L * liftCost J (scaleAt k L D) ≤ 1/2)
    (i : α) :
    ∃ Q : MvPolynomial (Pair k) ℂ,
      (∀ j, Q-(if j = i then 1 else 0) ∈ (atPoint (twin (Z j ∘ φ j)))^(J+1)) ∧
      (Q.totalDegree:ℝ) ≤ D + ↑J ∧ mass Q ≤ totalMass k J L * liftCost J (scaleAt k L D) * 2 := by
  have s := fun j => pair_sample (c j) (φ j) ap kp room L
  have b : ∀ j, Paired Sum.swap (twin (Z j ∘ φ j)) (retained k) :=
    fun j => paired fun a => (c j).unit (φ j a)
  have u := sample_selector (p := p) (J := J) (D := D) s b (pair_distinct dist) rl ap
    (by rwa [retained_card]) (by rwa [retained_card]) (by rwa [retained_card])
    (by rwa [retained_card]) (by rwa [retained_card]) i
  simpa only [retained_card] using u

end Growth.ScalarGrid.Sublist

end
