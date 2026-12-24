/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndCoreTrace
public import PowerGap.TightEndCountingBlock
public import PowerGap.TightEndKernelFlip
public import PowerGap.TightEndKernelLoss
public import PowerGap.TightEndPlaneCommon
public import PowerGap.TightEndRayScore
public import PowerGap.TightEndScoreRoom
public import PowerGap.TightEndSquareCount
public import PowerGap.TightEndSummandActions

/-! A map small on the translated range of a common contraction is small on every good direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable [Nontrivial E]

theorem kernel_action (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (p : P = forbidden J K Q)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 493810)⁻¹ ≤ 1/32)
    (unit : ‖x‖ ≤ 1) (hit : ∀ i ∈ law.atoms, ‖adjoint A (i.2⁻¹ x)‖ ≤ δ) :
    ‖Pᗮ.starProjection x‖^2 ≤ 4*(δ^2 + dR E*(tower t 493810)⁻¹) := by
  have g : ‖adjoint A‖ ≤ 1 := (adjoint.norm_map _).le.trans f
  have a : ‖frame (adjoint A-1)‖^2 ≤ 1/32 := by
    rw [← adjoint_one (𝕜 := ℝ) (E := E),← map_sub,ray_frame_adjoint]
    exact cost
  obtain ⟨V,v,q⟩ := kernel_flip s p x
  have d := kernel_loss big h s dim g a fee
    (show Pᗮ.starProjection x ∈ (forbidden J K Q)ᗮ by rw [← p];exact Pᗮ.starProjection_apply_mem _)
  have u : law.mean (fun U => ‖adjoint A (U⁻¹ x)‖^2) ≤ δ^2 := by
    refine le_trans ?_ (law.mean_const _).le
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hit i hi) 2) (law.pos _ hi)
  have w := shift_kernel big h unit g v
  have z := kernel_diff law (adjoint A) q
  linarith only [d,u,w,z,mul_nonneg (dR_nonneg E) (inv_nonneg.mpr (tower_pos t 493810).le)]

theorem kernel_restrict (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (p : P = forbidden J K Q)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 493810)⁻¹ ≤ 1/32)
    (u : ‖M‖ ≤ 2) (hit : ∀ i ∈ law.atoms, ‖M*op i.2*A‖ ≤ δ)
    (c : 0 ≤ ε) (r : 16*(δ^2 + dR E*(tower t 493810)⁻¹) ≤ ε^2) :
    ‖M*Pᗮ.starProjection‖ ≤ ε := by
  rw [← adjoint.norm_map (M*Pᗮ.starProjection),transpose_mul,proj_adj]
  refine opNorm_le_of_unit_norm c (fun x nx => ?_)
  let y := (1/2:ℝ) • x
  have ny : ‖y‖ = 1/2 := by rw [show y=(1/2:ℝ) • x from rfl,norm_smul,nx,mul_one,
    Real.norm_of_nonneg (by norm_num)]
  have a : ‖adjoint M y‖ ≤ 1 := by
    refine ((adjoint M).le_opNorm _).trans ?_
    rw [adjoint.norm_map,ny]
    linarith only [u]
  have v (i) (hi : i ∈ law.atoms) : ‖adjoint A (i.2⁻¹ (adjoint M y))‖ ≤ δ := by
    have d := (adjoint (M*op i.2*A)).le_opNorm y
    rw [adjoint.norm_map,transpose_mul,transpose_mul,adj_op_inv] at d
    exact d.trans ((mul_le_of_le_one_right (norm_nonneg _) (by rw [ny];norm_num)).trans (hit i hi))
  have w := kernel_action big h s p dim f cost fee a v
  unfold y at w
  rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow] at w
  apply le_of_sq_le_sq _ c
  change ‖Pᗮ.starProjection (adjoint M x)‖^2 ≤ _
  linarith only [w,r]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A uniform restriction estimate after any permitted right translate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

omit [FiniteDimensional ℝ E] in
theorem kernel_twist (U V X W : Rot E) (A : E →L[ℝ] E) :
    (op V-op U)*op X*op W*A =
      op (U*(X*W)) * ((op ((X*W)⁻¹*(U⁻¹*V)*(X*W))-1)*A) := by
  have e : U*(X*W)*((X*W)⁻¹*(U⁻¹*V)*(X*W)) = V*(X*W) := by group
  rw [← mul_assoc (op (U*(X*W))),mul_sub,mul_one,← map_mul op,e]
  rw [sub_mul,sub_mul,← map_mul op,← map_mul op,← map_mul op,← map_mul op]
  simp only [mul_assoc]

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}

theorem ArcControl.uniform (g : ArcControl E C J K r η δ ρ)
    (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (p : P = forbidden J K Q) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (fee : dR E*(tower t 493810)⁻¹ ≤ 1/32)
    (near : NearOn (U⁻¹*V) 1 (r+r) (3*η))
    (inside : ∀ i ∈ law.atoms, (X*i.2)⁻¹*(U⁻¹*V)*(X*i.2) ∈ C)
    (c : 0 ≤ ε) (a : 16*(δ^2 + dR E*(tower t 493810)⁻¹) ≤ ε^2) :
    ‖(op V-op U)*op X*Pᗮ.starProjection‖ ≤ ε := by
  obtain ⟨A,f,cost,small⟩ := g.stable
  refine kernel_restrict big h g.scalar p dim f cost fee ?_ ?_ c a
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans ?_)
    exact (norm_sub_le _ _).trans ((add_le_add (norm_op V) (norm_op U)).trans_eq (by norm_num))
  intro i hi
  rw [kernel_twist]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans
    (small _ (inside i hi) (near.pull _)))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The exceptional rank pays for the normalized error from any aligned pair, including all its controlled powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

theorem arc_fee (big : 6000001 ≤ t) (lo : t^e ≤ d) (fit : ((Rotations.TightEnd.splitAt e)+25)+j+j < e) :
    320*(↑(t^((Rotations.TightEnd.splitAt e)+25):ℕ):ℝ) ≤ (d:ℝ)*(invPower t j)^2 := by
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,le_div_iff₀ (power_pos big _)]
  change 320*power t ((Rotations.TightEnd.splitAt e)+25) * power t (j+j) ≤ (d:ℝ)
  rw [mul_assoc,power_mul]
  exact (power_gain big (by omega : ((Rotations.TightEnd.splitAt e)+25)+(j+j) < e) (by norm_num)).trans
    (Nat.cast_le.mpr lo)

theorem arc_fit (big : 6000001 ≤ t) (hi : d ≤ t^3000001) (lo : t^e ≤ d)
    (fit : ((Rotations.TightEnd.splitAt e)+25)+j+j < e) :
    8*(((t^((Rotations.TightEnd.splitAt e)+25)+t^((Rotations.TightEnd.splitAt e)+25):ℕ)):ℝ) + 2*(d:ℝ)*(3*(tower t 50)⁻¹)^2 ≤
      (d:ℝ)*(invPower t j)^2 := by
  have a : (d:ℝ)*(3*(tower t 50)⁻¹)^2 ≤ 1 := by
    refine le_trans ?_ (core_walk big hi)
    have w : 1 ≤ (coreM t:ℝ) := by rw [coreM_cast];exact tower_one _ _
    have v := tower_pos t 50
    gcongr
    linarith only [w]
  rw [Nat.cast_add]
  have l : 1 ≤ (↑(t^((Rotations.TightEnd.splitAt e)+25):ℕ):ℝ) := power_one big _
  linarith only [a,arc_fee big lo fit,l]

variable [DecidableEq (Rot E)]

theorem ArcScale.control (big : 6000001 ≤ t) (g : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (a : CoreAccess D J (coreH t) (coreM t) C)
    (b : Early D J (arcThreshold t e) θ) (fit : ((Rotations.TightEnd.splitAt e)+25)+j+j < e) :
    ArcControl E C J K (t^((Rotations.TightEnd.splitAt e)+25)) (tower t 50)⁻¹ (tower t 40)⁻¹ (invPower t j) :=
  ⟨s,⟨D,_,_,_,_,a,b,common_budget big g⟩,(invPower_pos big j).le,invPower_one big _,
    arc_fit big g.max g.lower fit,
    (arc_fee big g.lower fit).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (invPower_pos big _).le (invPower_one big _)))⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Quantitative budget at the translated inputs that occur in the conditioning argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

theorem arc_design_small (big : 6000001 ≤ t) (hi : d ≤ t^3000001) :
    (d:ℝ) * (tower t 493810)⁻¹ ≤ invPower t 5000000 := by
  rw [invPower,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul]
  have q : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr hi
  refine (mul_le_mul_of_nonneg_right q (power_pos big _).le).trans ?_
  rw [power_mul]
  exact polynomial_le_tower big (by decide) _ (by decide)

theorem arc_precision (big : 6000001 ≤ t) (hi : d ≤ t^3000001) :
    (d:ℝ)*(tower t 493810)⁻¹ ≤ 1/32 ∧
      16*(((tower t 40)⁻¹)^2 + (d:ℝ)*(tower t 493810)⁻¹) ≤ (invPower t 2093799)^2 := by
  have h := arc_design_small big hi
  have p : ((tower t 40)⁻¹)^2 ≤ invPower t 5000000 := by
    rw [inv_pow,invPower]
    exact (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (power_pos big _)).mpr
      ((polynomial_le_tower big (by decide) _ (by decide)).trans
        (le_self_pow₀ (tower_one _ _) (by decide)))
  refine ⟨h.trans ((invPower_tiny big (by decide)).trans (by norm_num)),?_⟩
  rw [sq (invPower t 2093799),invPower_mul]
  linarith only [h,p,invPower_gain big (by decide : 2093799+2093799 < 5000000)
    (by norm_num : (32:ℝ) ≤ 6000001)]

theorem arc_price (big : 6000001 ≤ t) (lo : 54 ≤ j) {d : ℕ} (dp : 0 < d) :
    (t^50+3)*2 ≤ d*t^(j-1) := by
  have tp : 0 < t := by omega
  have b := Nat.mul_le_mul_right (t^50) (show 8 ≤ t by omega)
  have h := pow_pos tp 50
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ dp)
  exact le_trans (by omega : (t^50+3)*2 ≤ t*t^50) ((pow_succ' _ _).symm.le.trans
    (Nat.pow_le_pow_right tp (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Round at the small scale on every translate of a good column. On the whole space only a coarse estimate is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

def ArcRound (D : Finset (Rot E)) (t L : ℕ) (P : Submodule ℝ E) (X Y : Rot E) :=
  separation X Y ≤ invPower t 200 ∧
    ∀ V ∈ D^(3*L), ‖(op X - op Y)*op V*Pᗮ.starProjection‖ ≤ invPower t 2093799

def ArcNet (D : Finset (Rot E)) (t L : ℕ) (P : Submodule ℝ E) (c₀ : Finset (Rot E)) :=
  ∀ X ∈ D^(32*L), ∃ Y ∈ c₀, ArcRound D t L P X Y

theorem Design.arc_net (p : Ready big i h S R J K) (a : Design law Q q t i h S R J K)
    (g : ArcScale t e (finrank ℝ E)) (room : j ≤ n)
    (b : Early ((relatives S R)^gapSpan t q n) J (arcThreshold t e) θ)
    (m : Mesh J ((relatives S R)^(32*orbitLength t q j)) b₀) :
    ∃ c₀, ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c₀ ∧
      c₀.card ≤ 2^((t^50+3)*2)*b₀.card := by
  let := Ready.nontrivial p
  have lo := g.lo
  have u := g.control big p.units (Ready.arc_access p q room) b (j := 200) (by unfold Rotations.TightEnd.splitAt; split <;> omega)
  have one := Ready.has_one p
  have sym := relatives_inv S R
  obtain ⟨c,hc,z,h⟩ := m.refine u (fun _ x _ y => arc_diff big one sym le_rfl x y)
  refine ⟨c,fun X hx => ?_,z⟩
  obtain ⟨Y,hy,w⟩ := h X hx
  refine ⟨Y,hy,by rw [separation_symm];exact u.near w,fun V hv => ?_⟩
  have f := arc_precision big p.dim
  refine u.uniform big a.moments rfl (ray_capacity p a) f.1 w ?_
    (invPower_pos big _).le f.2
  intro i hi
  have l := mul_mem_mul hv (atom_word p a hi)
  rw [← pow_add] at l
  refine arc_twist big one sym (hc hy) hx l le_rfl ?_
  have t₀ : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have d : 5 ≤ t^3000002 := le_trans (by omega : 5 ≤ t) (Nat.le_self_pow (by decide) _)
  exact le_trans (by omega : _ ≤ orbitLength t q j * 5) (Nat.mul_le_mul_left _ d)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Telescope with an arbitrary bound on the terminal mesh. The crude version needs only ambient dimension and the fine cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

theorem Design.terminal_crude (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) 5095005 ≤ e+k+m)
    (room : j ≤ t^493650) (mesh : Mesh J ((relatives S R)^orbitLength t q j) b₀) :
    b₀.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  let := Ready.nontrivial p
  have low : fixedR t ≤ 1 := dyadic_small _ _
  refine local_window_cap (v:=5095004) big scale.upto scale.lower fee
    (fun U x V y uv => low.trans_lt (mesh.apart U x V y uv)) ?_
  refine p.cap _ (orbit_limit big d.length room) _ mesh.subset ?_
  intro U x V y uv
  exact ((fixed_margin big p.index p.stage d.error room).trans low).trans_lt
    ((mesh.apart U x V y uv).trans_le (separation_le U V))

theorem Design.telescope_mesh (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e)
    (low : 54 ≤ k) (z : ℕ)
    (fee : ∀ b : Finset (Rot E), Mesh J ((relatives S R)^orbitLength t q (z+t^m)) b →
      b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m))
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  let := Ready.nontrivial p
  choose f hf using fun j => mesh_exists p.units ((relatives S R)^orbitLength t q j)
  have ne : 1 ≤ (f z).card := card_pos.mpr
    ((hf z).nonempty ⟨1,one_mem_pow (Ready.has_one p)⟩)
  have cost := fee _ (hf _)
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

theorem Design.arc_window (p : Ready big i h S R J K)
    (d : Design law Q q t i h S R J K)
    (scale : BlockScale t (finrank ℝ E) e) (fee : min (2*e+55) 5095005 ≤ e+k+m)
    (low : 54 ≤ k) (z : ℕ) (room : z+t^m ≤ t^493650)
    (b : Early ((relatives S R)^gapSpan t q (z+t^m)) J (arcThreshold t e) θ) :
    ∃ j, z ≤ j ∧ j < z+t^m ∧ ∃ a c : Finset (Rot E),
      Mesh J ((relatives S R)^orbitLength t q j) a ∧
      ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c ∧
      c.card ≤ 2^(finrank ℝ E*t^k)*a.card := by
  exact d.telescope_mesh p scale low z (fun _ => d.terminal_crude p scale fee room) b

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Translated conjugators retain the thin-family property. This estimate applies both to the weighted opening and to ordinary steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

variable {z : ℕ}

theorem Ready.mesh_count (p : Ready big i h S R J K)
    (g : ArcScale t e (finrank ℝ E)) (room : j ≤ n)
    (b : Early ((relatives S R)^gapSpan t q n) J (arcThreshold t e) θ)
    (fit : ((Rotations.TightEnd.splitAt e)+25)+l+l < e) (zlo : 54 ≤ z) (pos : 0 < L) (len : L ≤ finrank ℝ E)
    (w : W ∈ (relatives S R)^orbitLength t q j)
    (m : Mesh J ((relatives S R)^orbitLength t q j) a₀)
    (o : Mesh J (a₀.image (turn W)) b₀)
    (bound : ∀ B : Finset a₀, ∀ F : a₀ → Rot E,
      SafeFamily t ((relatives S R)^gapSpan t q n) J B F →
      ThinFamily B F J →
      (∀ V ∈ B, ‖adAverage W L (point (F V)) - point (F V)‖ ≤ invPower t l) →
      B.card ≤ 2^(finrank ℝ E*t^z)) :
    a₀.card ≤ 2^(finrank ℝ E*t^(z+1))*b₀.card := by
  let := Ready.nontrivial p
  have u := g.control big p.units (Ready.arc_access p q room) b fit
  have one := Ready.has_one p
  have sym := relatives_inv S R
  have a := m.thin u (fun _ x _ y => arc_diff big one sym (by omega) (m.subset x) (m.subset y))
  have s : (tower t 40)⁻¹ ≤ 1 := (inv_le_one₀ (tower_pos _ _)).mpr (tower_one _ _)
  refine le_trans (u.orbit (N := 2^(finrank ℝ E*t^z)) s pos len o
    (fun _ x _ y _ r => arc_power_twist big one sym (m.subset x) (m.subset y) w
      (r.trans_le (len.trans p.dim))) ?_) ?_
  · intro U _ B v
    refine bound B (fun V => U⁻¹*V.val) ?_ ?_ v
    · intro X _ Y _
      rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
      exact Ready.gap_orbit p room (m.subset X.property) (m.subset Y.property)
    intro X _ Y _ n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
    exact a _ X.property _ Y.property (fun e => n (Subtype.ext e))
  rw [← mul_assoc,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have h := arc_price big (show 54 ≤ z+1 by omega) (finrank_pos (R := ℝ) (M := E))
  rw [Nat.add_sub_cancel] at h
  exact (Nat.add_le_add_left h _).trans (by
    rw [← two_mul,← mul_left_comm (finrank ℝ E),pow_succ' t z]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The exact cross term in a twisted product for a prescribed test matrix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

theorem ray_dot (P : Submodule ℝ E) (a b : Finset (Rot E)) :
    ⟪frame (rotMean b),frame (rayMean P a)⟫ =
      ⟪frame (rayMean P b),frame (rayMean P a)⟫ := by
  rw [rayMean,rayMean,ray_project Pᗮ (rotMean b) (rotMean a),
    ray_project Pᗮ _ (rotMean a),mul_assoc]
  have f : Pᗮ.starProjection * Pᗮ.starProjection = Pᗮ.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (Pᗮ.starProjection_apply_mem _)
  rw [f]

theorem ray_mean_id (P : Submodule ℝ E) (a : Finset (Rot E)) :
    (𝔼 X ∈ a, ⟪point X,frame (rayMean P a)⟫) = rayScore P a := by
  rw [mean_dot,ray_dot P a a,rayScore]
  exact real_inner_self_eq_norm_sq (frame (rayMean P a))

theorem ray_cross (a : Finset (Rot E)) (N : E →L[ℝ] E) (U : Rot E) :
    (𝔼 X ∈ a, 𝔼 Y ∈ a, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) =
      ⟪frame (N*op U*adjoint N),frame (rotMean a*op U*adjoint (rotMean a))⟫ := by
  let D := rotMean a
  let L := N * op U⁻¹
  have w (X : Rot E) : (𝔼 Y ∈ a, ⟪frame N,frame (shifted N U (X*U*Y⁻¹))⟫) =
      tau (adjoint N * op X * (op U * adjoint D * L)) := by
    rw [← show (𝔼 Y ∈ a, tau ((adjoint N * op X * op U) * op Y⁻¹ * L)) =
      tau (adjoint N * op X * (op U * adjoint D * L)) by
        rw [mean_adjoint]; simp only [D,mul_assoc]]
    apply expect_congr rfl
    intro Y _
    simp only [shifted,frame_inner,map_mul op,mul_assoc,L]
  simp_rw [w]
  rw [mean_linear,frame_inner,transpose_mul,transpose_mul,adjoint_adjoint,adj_op_inv]
  simp only [D,L,mul_assoc]
  rw [show N*(op U⁻¹*(adjoint N*(rotMean a*(op U*adjoint (rotMean a))))) =
      (N*op U⁻¹)*(adjoint N*(rotMean a*(op U*adjoint (rotMean a)))) by rw [mul_assoc],
    tau_comm (N*op U⁻¹)]
  simp only [mul_assoc]

def rayTest (P : Submodule ℝ E) (a : Finset (Rot E)) (U : Rot E) (p : Rot E × Rot E) :=
  2*(⟪point p.1,frame (rayMean P a)⟫ + ⟪point p.2,frame (rayMean P a)⟫) -
    2*rayScore P a - 2*⟪frame (rayMean P a),frame (shifted (rayMean P a) U (p.1*U*p.2⁻¹))⟫

theorem ray_test_mean (P : Submodule ℝ E) (h : a.Nonempty) (U : Rot E) :
    (𝔼 p ∈ a ×ˢ a, rayTest P a U p) = 2*rayScore P a -
      2*⟪frame (rayMean P a*op U*adjoint (rayMean P a)),
        frame (rotMean a*op U*adjoint (rotMean a))⟫ := by
  rw [expect_product]
  simp only [rayTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,
    ray_mean_id,ray_cross]
  ring

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Bounds for the cross term and the cost of restricting the conditional mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

theorem ray_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X Y : H} {m p : ℝ} (mp : 0 ≤ m) (pp : 0 ≤ p)
    (small : 10^10*(m+p)^2 ≤ m) (z : ‖X‖^2 ≤ 4*m*(m+p)) (f : ‖Y‖^2 ≤ m+p) :
    2*⟪X,Y⟫ ≤ m/20000 := by
  refine (mul_le_mul_of_nonneg_left (real_inner_le_norm X Y) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  have l := mul_le_mul z f (sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right small mp,l,sq_nonneg m]

theorem ray_cross_bound (h : a.Nonempty) (P : Submodule ℝ E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (rayMean P a*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    (2-1/20000)*rayScore P a ≤ 𝔼 p ∈ a ×ˢ a, rayTest P a U p := by
  have f := (ray_frame_right ((adjoint.norm_map _).le.trans (small_rotMean h))
    (rotMean a*op U))
  rw [frame_right] at f
  have z := ray_error (sq_nonneg _) ((sq_nonneg _).trans (ray_ratio P)) small mix
    (f.trans (ray_score_cost P h))
  rw [ray_test_mean P h]
  unfold rayScore
  linarith only [z]

theorem ray_shift_error (h : b.Nonempty) (P : Submodule ℝ E) (Z : Rot E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    2*⟪frame (rotMean b*P.starProjection),frame (shifted (rayMean P a) U Z)⟫ ≤
      rayScore P a/20000 := by
  let N := rayMean P a
  have eq : ‖frame (shifted N U Z*P.starProjection)‖^2 =
      ‖frame (P.starProjection*op U*adjoint N)‖^2 := by
    rw [shifted,mul_assoc,mul_assoc,frame_left,← ray_frame_adjoint (N*(op U⁻¹*P.starProjection)),
      transpose_mul,transpose_mul,proj_adj,adj_op_inv,inv_inv]
  have b' := (ray_frame_left (small_rotMean h) _).trans (ray_ratio P)
  have v := ray_error (sq_nonneg ‖frame N‖) ((sq_nonneg _).trans (ray_ratio P)) small
    (eq.le.trans mix) (b'.trans (le_add_of_nonneg_left (sq_nonneg ‖frame N‖)))
  have l : P.starProjection*P.starProjection = P.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)
  rw [real_inner_comm,ray_project,mul_assoc,l] at v
  exact v

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! An energy test after rounding a twisted product to its nearest center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

def rayFlatTest (P : Submodule ℝ E) (a : Finset (Rot E)) (U Z X : Rot E) :=
  2*(⟪point X,frame (rayMean P a)⟫ + ⟪point X,frame (shifted (rayMean P a) U Z)⟫) -
    2*rayScore P a - 2*⟪frame (rayMean P a),frame (shifted (rayMean P a) U Z)⟫

theorem ray_flat (h : b.Nonempty) (P : Submodule ℝ E) (Z : Rot E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    (𝔼 X ∈ b, rayFlatTest P a U Z X) ≤ rayScore P b + rayScore P a/20000 := by
  have z := ray_shift_error h P Z small mix
  have t := test_complete (frame (rayMean P b)) _ _ 1 (shifted_norm (rayMean P a) U Z).symm
  simp only [rayFlatTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_dot]
  rw [ray_dot P a b,ray_dot_split P (rotMean b) (shifted (rayMean P a) U Z)]
  change _ ≤ ‖frame (rotMean b * Pᗮ.starProjection)‖^2 + _
  change _ ≤ 1^2 * ‖frame (rotMean b * Pᗮ.starProjection)‖^2 at t
  unfold rayScore rayMean at *
  linarith only [z,t]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The score changes little when the two twisted products agree only on the translated good columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I]
variable {a b c : Finset (Rot E)}

theorem arc_ray_norm (p : a.Nonempty)
    (g : ∀ V ∈ a, ‖(op X - op Z)*op V*Pᗮ.starProjection‖ ≤ ε) :
    ‖(op X - op Z)*rayMean P a‖ ≤ ε := by
  rw [rayMean,rotMean,smul_mul_assoc,Finset.sum_mul,mul_smul_comm,Finset.mul_sum,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  simp only [← mul_assoc]
  have q := sum_le_sum g
  rw [sum_const,nsmul_eq_mul] at q
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans q) (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by exact_mod_cast p.card_pos.ne') _)

theorem arc_shifted (U : Rot E) (p : ‖(op X - op Z)*B‖ ≤ ε) (k : ‖M‖ ≤ 1) :
    |⟪frame M,frame (shifted B U X)⟫-⟪frame M,frame (shifted B U Z)⟫| ≤ ε := by
  erw [← inner_sub_right (𝕜 := ℝ) (frame M) (frame (shifted B U X)) (frame (shifted B U Z)),
    real_inner_comm]
  refine (inner_estimate _ ((frame_small M).trans k)).trans ?_
  rw [← frame_sub,shifted,shifted,← sub_mul,← sub_mul,frame_right]
  exact (frame_small _).trans p

theorem arc_round (P : Submodule ℝ E) (h : a.Nonempty)
    (z : ‖(op (X*U*Y⁻¹) - op Z)*rayMean P a‖ ≤ ε) :
    rayTest P a U (X,Y) ≤ rayFlatTest P a U Z X + 4*ε := by
  have α := arc_shifted U z (norm_op X)
  change |⟪point X,_⟫ - ⟪point X,_⟫| ≤ ε at α
  rw [shifted_dot] at α
  have β := arc_shifted U z (rayMean_small P h)
  simp only [rayTest,rayFlatTest]
  linarith only [(abs_le.mp β).1,(abs_le.mp α).2]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Every twisted product has a rounded representative with small error on the current projected mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V W X Y Z : Rot E} {x y z : E} {law : Law E} {t : ℕ}
  {a b c D : Finset (Rot E)} {M T : E →L[ℝ] E} {δ ε l u r v : ℝ}

set_option exponentiation.threshold 25000000
variable {i h q j k n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E}

structure ArcOrbit (D : Finset (Rot E)) (t q j : ℕ) (P : Submodule ℝ E)
    (b c : Finset (Rot E)) : Prop where
  step : j < t^493650
  words : b ⊆ D^(3*orbitLength t q j)
  apart : Apart b 1
  net : ArcNet D t (orbitLength t q j) P c
  nonempty : 1 ∈ D → b.Nonempty

theorem ArcOrbit.round (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (v : ArcOrbit D t q j P b c) (u : U ∈ D^(2*q)) (sub : a ⊆ b) (ne : a.Nonempty) :
    ∃ g : Rot E × Rot E → Rot E, (∀ x ∈ a ×ˢ a, g x ∈ c) ∧
      ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ invPower t 200 ∧
        ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ invPower t 2093799 := by
  have i : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have w (x : Rot E × Rot E) (e : x ∈ a ×ˢ a) :
      ∃ V ∈ c, ArcRound D t (orbitLength t q j) P (x.1*U*x.2⁻¹) V := by
    obtain ⟨l,r⟩ := mem_product.mp e
    apply v.net
    refine pow_subset_pow_right one
      (show 3*orbitLength t q j+2*q+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul (v.words (sub l)) u) (word_inv sym (v.words (sub r)))
  choose! g m z using w
  exact ⟨g,m,fun x hx => ⟨(z x hx).1,arc_ray_norm ne fun V hv =>
    (z x hx).2 V (v.words (sub hv))⟩⟩

theorem arc_fine (big : 6000001 ≤ t) : 2 * invPower t 200 ≤ 1 :=
  (mul_le_mul_of_nonneg_left (invPower_tiny big (by decide)) (by norm_num)).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Use a phase-labelled mesh already in the opening window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem opening_edge (e : ℕ) : 2*openIndex e ≤ max 2016 (2*((e-2507500)/3)+30) := by
  unfold openIndex
  omega

theorem opening_mesh_fit (lo : 2094995 ≤ e) :
    (Rotations.TightEnd.splitAt e+25)+(openIndex e+2)+(openIndex e+2) < e := by
  unfold Rotations.TightEnd.splitAt openIndex
  split <;> omega

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
