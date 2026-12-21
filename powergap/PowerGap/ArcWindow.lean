/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeshPacking
public import PowerGap.MeshMargin
public import PowerGap.NestedDirect
public import PowerGap.WindowCap
public import PowerGap.ArcNet
public import PowerGap.FixedWindow

/-! Telescope the number of coarse phase classes. Only one phase record is charged at the longer length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

theorem Design.mesh_upper (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (bound : finrank ℝ E ≤ t^2610000) (room : j ≤ t^912650)
    (mesh : Mesh J ((relatives S R)^orbitLength t q j) b₀) :
    b₀.card ≤ 2^(finrank ℝ E*t^2013000) := by
  let := Ready.nontrivial p
  have tp : 0 < t := by omega
  obtain ⟨v,vq,fit,up⟩ := Fractional.round (T := t) (D := 500000) (n := t^2610000)
    (by decide) (by omega) (Nat.pow_le_pow_right tp (by decide))
  have high : v^500000 ≤ t^(2610000+1) := by
    rw [pow_succ' t 2610000]
    exact up.trans (Nat.mul_le_mul_right _ (by omega))
  have low : v^385530 ≤ t^2013000 :=
    cover_compare (r:=2610000) tp high (by decide)
  have cap : t^4620004 ≤ v^885534 :=
    cover_fine (r:=2610000) tp fit (by decide)
  have span : 2^(v^174150) ≤ 2^(t^912810) :=
    Nat.pow_le_pow_right (by decide) (cover_compare (r:=2610000) tp high (by decide))
  have test : CoveredProducts (2^(v^174150)) (finrank ℝ E) (2^(finrank ℝ E*v^385530)) (v^885534) :=
    pilot_scale p.scale v vq v le_rfl _ (finrank_pos (R := ℝ) (M := E)) (bound.trans fit)
  refine le_trans (b := 2^(finrank ℝ E*v^385530)) ?_
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ low))
  refine (mesh.pack (Ready.has_one p) test ?_
    (product_width big p.index p.stage d.error room (by positivity) span)).le
  intro C sub sep
  exact (p.cap _ (product_limit big d.length room span) C sub sep).trans
    (Nat.pow_le_pow_right (by decide) cap)

theorem Design.arc_window (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (e+2013002) 4620005 ≤ e+k+m)
    (low : 54 ≤ k) (z : ℕ) (room : z+t^m ≤ t^912650)
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  let := Ready.nontrivial p
  choose f hf using fun j => mesh_exists p.units ((relatives S R)^orbitLength t q j)
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have cost : (f (z+t^m)).card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
    by_cases high : 2607003 ≤ e
    · have pay : 4620005 ≤ e+k+m := by omega
      refine le_trans (b := 2^(t^4620004)) ?_ (Nat.pow_le_pow_right (by decide) ?_)
      · refine p.cap _ (orbit_limit big d.length room) _ (hf _).subset ?_
        intro U x V y uv
        exact ((fixed_margin big p.index p.stage d.error room).trans
          (show fixedR t ≤ 1 from dyadic_small _ _)).trans_lt
          (((hf _).apart U x V y uv).trans_le (separation_le U V))
      refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale.lower))
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have bound := scale.upto.trans (Nat.pow_le_pow_right (by omega : 0 < t)
      (by omega : e+1 ≤ 2610000))
    refine (d.mesh_upper p bound room (hf _)).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨v,l,c⟩ := telescope_card (f := fun k => (f (z+k)).card)
    (N := t^m) (A := finrank ℝ E*t^(k-1)) (pow_pos (by omega) _) (by simpa using ne) cost
  rw [← add_assoc] at c
  have g : ArcScale t e (finrank ℝ E) := ⟨scale.lo,scale.lower,scale.upto,p.dim⟩
  have b' : Mesh J ((relatives S R)^(32*orbitLength t q (z+v))) (f (z+v+1)) :=
    by rw [← orbit_succ]; exact hf _
  obtain ⟨a,w,hc⟩ := d.arc_net p g (by omega : z+v ≤ z+t^m) b b'
  refine ⟨z+v,by omega,by omega,f (z+v),a,hf _,w,?_⟩
  refine hc.trans ((Nat.mul_le_mul_left _ c).trans ?_)
  rw [← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have r := arc_price big low (finrank_pos (R := ℝ) (M := E))
  refine (Nat.add_le_add_right r _).trans ?_
  rw [← two_mul,← mul_left_comm (finrank ℝ E)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show 2 ≤ t by omega))).trans
    (by rw [← pow_succ',Nat.sub_add_cancel (by omega)])

end Sketch
end BGT.Gap.Power.Rotations
