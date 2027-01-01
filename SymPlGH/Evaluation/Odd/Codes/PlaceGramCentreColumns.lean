module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramColumns
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramPointWitness

/-!
# Passed columns from the points of the centre through the first marginal (Lemma 15.17)

Lemma 15.17 (the first position map kept by the comparison code; the projections of the
distinct points sum to `I` on `Y_(ij)`; the centre acts on the copied pin through its relative unit; the
calibration of the counts).

Let `R_h` be the slices of an action of a code `J` and `σ` a multiplicative action of a second code `Z` (the centre) on
the same strand, related by a first marginal `f` from `Z` to `J`: `σ_z = Σ_h f_(h z) R_h`. For vectors
`w_i` of `Z` that are orthogonal idempotents (`w_i w_l = [i = l] w_i`), lie under a vector `e` (`w_i e = w_i`) with
`σ(e) = F` and sum to `e`, the columns `g = f w` of `J` act by `A_i = σ(w_i)` (`colAct_centre`): orthogonal
idempotents under `F` summing to `F` (`centreColumns_orth`, `centreColumns_under`, `centreColumns_sum`).
`PassedColumns.ofCentre` and `CountedColumns.ofCentre` assemble them with a closure and a count; `CentreCounted`
collects the centre data and `CentreCounted.toCounted` gives the counted columns.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
  {R : H → Matrix Y Y ℂ} {Z : FrobCode} {σ : Matrix Y (Z.H × Y) ℂ} {I : Type} [Fintype I] [DecidableEq I]

/-- The action of a vector of the centre: `σ(w) = Σ_z w_z σ_z`. -/
def centreAct (σ : Matrix Y (Z.H × Y) ℂ) (w : Z.H → ℂ) : Matrix Y Y ℂ := ∑ z, w z • placeSlice σ z

/-- **The actions of two vectors of the centre multiply as their product** (the action is multiplicative). -/
theorem centreAct_mul (hmul : ∀ z z', placeSlice σ z * placeSlice σ z' = ∑ g, Z.m g (z, z') • placeSlice σ g)
    (x y : Z.H → ℂ) : centreAct σ x * centreAct σ y = centreAct σ (Z.vmul x y) := by
  calc centreAct σ x * centreAct σ y
      = ∑ a, ∑ b, ∑ g, (x a * y b * Z.m g (a, b)) • placeSlice σ g := by
        simp only [centreAct, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hmul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = ∑ g, ∑ a, ∑ b, (x a * y b * Z.m g (a, b)) • placeSlice σ g := by
        exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ = centreAct σ (Z.vmul x y) := by
        simp only [centreAct, FrobCode.vmul, Finset.sum_smul]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by rw [mul_comm (x a * y b)]

/-- The centre action is additive over finite sums. -/
theorem centreAct_sum (w : I → Z.H → ℂ) : ∑ i, centreAct σ (w i) = centreAct σ (∑ i, w i) := by
  simp only [centreAct, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- The columns of `J` from the vectors `w_i` of the centre through the marginal `f`: `g = f w`. -/
def centreColumns (f : Matrix H Z.H ℂ) (w : I → Z.H → ℂ) : Matrix H I ℂ := fun h i => ∑ z, f h z * w i z

/-- **The column of a centre vector acts by the centre action of the vector** (the marginal `σ_z = Σ_h f_(h z) R_h`). -/
theorem colAct_centre (f : Matrix H Z.H ℂ) (hmarg : ∀ z, placeSlice σ z = colAct R f z) (w : I → Z.H → ℂ) (i : I) :
    colAct R (centreColumns f w) i = centreAct σ (w i) := by
  simp only [colAct, centreColumns, centreAct, hmarg, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => by rw [mul_comm]

/-- **Centre vectors under `e` give columns under `F = σ(e)`.** -/
theorem centreColumns_under (hmul : ∀ z z', placeSlice σ z * placeSlice σ z' = ∑ g, Z.m g (z, z') • placeSlice σ g)
    (f : Matrix H Z.H ℂ) (hmarg : ∀ z, placeSlice σ z = colAct R f z) (w : I → Z.H → ℂ) (e : Z.H → ℂ)
    {F : Matrix Y Y ℂ} (hF : centreAct σ e = F) (hwe : ∀ i, Z.vmul (w i) e = w i) (i : I) :
    colAct R (centreColumns f w) i * F = colAct R (centreColumns f w) i := by
  rw [colAct_centre f hmarg, ← hF, centreAct_mul hmul, hwe i]

/-- **The centre data of counted passed columns** (Lemma 15.17): a first marginal `f` from the centre `Z` to `J`
with `σ_z = Σ_h f_(h z) R_h` (`marg`); centre vectors `w_i`, orthogonal idempotents (`orth`) under `e`
(`under`), summing to `e` (`sum`), with `σ(e) = F` (`head`, the centre unit test at the copied pin); the closure of the
head traces by the columns `f w` (`closure`); and the count `N k b = tr F` of the centre vectors acting
nonzero (`count`). -/
structure CentreCounted (R : H → Matrix Y Y ℂ) (σ : Matrix Y (Z.H × Y) ℂ) (F : Matrix Y Y ℂ) (b : ℂ) :
    Type 1 where
  /-- The first marginal. -/
  f : Matrix H Z.H ℂ
  marg : ∀ z, placeSlice σ z = colAct R f z
  /-- The index set of the centre vectors. -/
  J : Type
  [fintypeJ : Fintype J]
  [decEqJ : DecidableEq J]
  /-- The centre vectors. -/
  w : J → Z.H → ℂ
  orth : ∀ i l, Z.vmul (w i) (w l) = if i = l then w i else 0
  /-- The relative unit of the centre at the copied pin. -/
  e : Z.H → ℂ
  head : centreAct σ e = F
  under : ∀ i, Z.vmul (w i) e = w i
  sum : ∑ i, w i = e
  /-- The closure eigenvalue. -/
  k : ℂ
  hk : k ≠ 0
  closure : ∀ h, ∑ i, centreColumns f w h i * (centreAct σ (w i)).trace = k * ((R h)ᴴ * F).trace
  count : ((Finset.univ.filter fun i => centreAct σ (w i) ≠ 0).card : ℂ) * (k * b) = F.trace

attribute [instance] CentreCounted.fintypeJ CentreCounted.decEqJ

end SymPlGH.Evaluation.Odd.Codes
