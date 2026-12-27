/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioScales
public import PowerGap.WideTransfer

/-! Geometric alternatives for a relative argument. Neither of them assumes a bound on the size of the initial alphabet. A return through an abelian tower rules out any nonidentity kernel in a first failure. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

open Fractional

set_option exponentiation.threshold 25000000

def Through (S : Finset G) (D : ℕ) (α budget : ℝ) : Prop :=
  ∃ (K : Type) (_ : Group K) (_ : DecidableEq K) (q : G →* K)
    (X E Y : Finset G) (r d w : ℕ) (x : G) (a η : ℝ),
    gen X = q.ker ∧ X ⊆ S^(D/2) ∧
    d+w ≤ D ∧ d+1 ≤ D ∧ (D:ℝ) ≤ d + √D/2 ∧
    mass S D + log (S.image q).card ≤ √D/4 ∧
    x ∈ S^w ∧ x ∈ gen X ∧ x ≠ 1 ∧
    1 ≤ a ∧ 1+η ≤ a^α ∧
    Alphabet E ∧ Y ⊆ E ∧ E^(2*r+1) ⊆ S^(D/2) ∧
    log S.card ≤ log E.card + η*budget ∧ 4 * exp (a*log D) ≤ r ∧
    (ShortChain (S^(D/2)) (gen Y) → ShortChain (S^(D/2)) (gen X))

theorem First.no_through (h : First S D u α c b) (cp : 0 ≤ c) :
    ¬ Through S D α (c*u^α) := by
  rintro ⟨K,g,dec,q,X,E,Y,r,d,w,x,a,l,ker,sub,step,drop,cost,small,hx,xi,ne,ha,loss,
    e,ys,short,dense,long,lift⟩
  have len : 4 * exp (a*u) ≤ r :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h.log_lower (by linarith : 0 ≤ a))) (by norm_num)).trans long
  have chain := lift (h.return_chain cp ha loss e ys short dense len)
  exact ne (h.trivial ker sub chain step drop cost small hx xi)

/-- A geometric assertion sufficient for transfer. The logarithmic scale
m of the inner ball is much smaller than log D, and k lies between 1
and m³. The relative mass alone is required to be small. -/
def Split (C : ℝ) : Prop :=
  ∀ {K : Type} [Group K] [DecidableEq K] {A : Finset K} {R m k : ℕ} {α budget : ℝ},
    51/25 ≤ α →
    Alphabet A → gen A = ⊤ → 0 < R → (∃ x ∈ A^(R/2+1), x ∉ A^(R/2)) →
    100 ≤ m → 0 < k → k ≤ m^3 → 10^6*(m:ℝ)*C ≤ log R →
    mass A R ≤ budget → 10^7*log R ≤ budget → budget < log (((2^m)^k:ℕ):ℝ) →
    Through A R α budget ∨ Realized (A^(2*(2^m)^5021)).card (2^m) (2000000000*k)

theorem weight_count {M i : ℕ} (hi : 100 ≤ M) (hv : v ≤ 3) :
    weight v i ≤ level M i ^ 3 := by
  apply (Fractional.cube_bound hv i).trans
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega : 0 < M)) 3

def lowerScale (M : ℕ) (C α : ℝ) := max (startAt M C) (max 10 (10^8/price M α C))

theorem First.realized {N : ℕ} {C : ℝ} (hi : 100 ≤ 4*N^2) (big : 2000000000 ≤ N)
    (p : 1 ≤ C) (vl : v ≤ 3) (power : 51/25 ≤ 1+v)
    (h : First S D u (1+v) (price (4*N^2) (1+v) C) (lowerScale (4*N^2) C (1+v)))
    (top : gen S = ⊤) (alt : Split C) :
    ∃ i, target (baseAt (4*N^2) i) ≤ D/2 ∧ Realized
      (S^(2*baseAt (4*N^2) i^5021)).card (baseAt (4*N^2) i) (N * weight v i) := by
  have vp : 0 ≤ v := by linarith
  obtain ⟨i,lo,up⟩ := select_scale hi p vp h.reserve.pos ((le_max_left _ _).trans h.low) h.log_lower
  have high := (le_max_right _ _).trans h.low
  have pay := h.spend (price_pos hi p) ((le_max_left _ _).trans high)
    ((le_max_right _ _).trans high) (by linarith)
  have got := alt power h.letters top h.positive h.escape (level_high i hi)
    (Fractional.positive vp i) (weight_count hi vl) lo h.cap pay up
  have model := got.resolve_left (h.no_through (price_pos hi p).le)
  refine ⟨i,target_fit hi p lo h.positive,?_⟩
  obtain ⟨V,g,j,f,e,A,B,data⟩ := model
  exact ⟨V,g,j,f,e,A,B,{ data with dim := data.dim.trans (Nat.mul_le_mul_right _ big) }⟩

end BGT.Gap.Power.Ratio
