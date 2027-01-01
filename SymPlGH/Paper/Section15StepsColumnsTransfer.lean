module

public import SymPlGH.Paper.Section15StepsStringsTransfer
public import SymPlGH.Paper.Section15StepsColumnsHost

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.36 (7e) on the other side: the transfer wire of the mirror leg

The two sides exchanged: with lists of the coarse classes of rows adjoined and `p = γ_𝔩(e_{rsup})`, `A' = R_0` is the
wire of the functions on the columns (`M.AR`), the leg is `V_(R,-1) = R1` and its dual `V_(R,1) = Rv`. The transfer
wire is the string of two letters `A'` returning to `p`, `𝒥' = (A' A')^p` (`transferProjC`), and `δ : A' → V_(R,1) ⊗
V_(R,-1)` is the coordinate copy.

* `Rv_leftBlock_out_diag`: the diagonal entries of every entry of the passage of `C_L` through `V_(R,1)` out of `rsup`
  are `|T|/q = 1/n_L`;
* `junction_deltaC`: **`(1 ⊗ δ^*) r(p) (1 ⊗ δ) = 1/n_L`** on `𝒩 ⊗ Y ⊗ A'` for every wire `Y` passed by the coarse
  classes;
* `transferIotaC`, `transferIotaVC`, `transferRangeProjC`, `transferPassC`: the embedding of the transfer wire into
  `𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'`, its range projection and the passage `c_{𝒥'}` of the fine classes of columns.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

include M in
/-- The conjugate masked source `Ū'_m` is an isometry and `Z' Ū'_m = Ū'_m`. -/
theorem cornerUR_laws : (cornerUR charts)ᴴ * cornerUR charts = 1 ∧ cornerZR charts * cornerUR charts = cornerUR charts :=
  ⟨cornerUR_iso M, by rw [cornerZR, Matrix.mul_assoc, cornerUR_iso M, Matrix.mul_one]⟩

include M in
/-- **On `V_(R,1)` the blocks of `O_L` out of its point have the diagonal `|T| / q`**: they are the transposes of the
blocks of `O_L` on `V_(R,-1)` into its point. -/
theorem Rv_leftBlock_out_diag (x : (outerCodeFamily _ _ M.hL M.hR).X false) (y : Fin q) :
    passageBlock (M.Rv.pass false) charts.left.referenceClass x y y =
      (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  have mate : ∀ a c : (outerCodeFamily _ _ M.hL M.hR).X false,
      passageBlock (M.Rv.pass false) a c = (passageBlock (M.R1.pass false) c a)ᵀ := by
    intro a c
    rw [mirror_legMate M false, SymPlGH.Paper.StepsDualYB.passageBlock_mate]
    ext i j
    have hh := congrFun (congrFun ((M.R1.magic false).hermitian c a).eq i) j
    rw [Matrix.conjTranspose_apply] at hh
    simp only [Matrix.map_apply, Matrix.transpose_apply]
    rw [← hh, star_star]
  have e1 : passageBlock (M.Rv.pass false) charts.left.referenceClass x y y =
      ((Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) : ℕ) : ℂ)⁻¹ := by
    exact (congrFun (congrFun (mate _ x) y) y).trans (M.leftPosition_diag x y)
  rw [e1]
  have hc := OuterOpening.leftSupport_card_mul charts
  have hq : (q : ℂ) ≠ 0 := M.card_ne_zero'
  rw [Fintype.card_fin, Fintype.card_fin] at *
  have hT : (pair.leftSupport.card : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hc; exact hq (by simpa using hc.symm)
  rw [← hc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hT, one_mul]

/-- **The transfer wire** `𝒥 = (A A)^p`: the projection `l(p) r(p)` of the string of two letters `A`
returning to `p`. -/
abbrev transferProjC (k : ℕ) (r : Fin k) :
    Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q))
      ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) ℂ :=
  returnProj (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.AR.tensor M.AR)
    (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass)

/-- **`(1 ⊗ δ^*) r(p) (1 ⊗ δ) = 1/n_R`** (Lemma 15.36): for every wire `Y` passed by the coarse classes,
on `𝒩 ⊗ Y ⊗ A`, with `r(p)` the right action of `p` on `𝒩 ⊗ Y ⊗ Vᵛ`, extended by the identity on `V`.
In entries: the action `r(p)` at the diagonal of the letter `Vᵛ` is `|S|/q` times the identity. -/
theorem junction_deltaC (k : ℕ) (r : Fin k) {Y : Type} [Fintype Y] [DecidableEq Y]
    (PY : (outerCodeFamily _ _ M.hL M.hR).Carrier Y)
    (z z' : (outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) (y y' : Y) (x : Fin q) :
    adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) (PY.tensor M.Rv)
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass)
        (z, (y, x)) (z', (y', x)) =
      (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹ * (if z = z' ∧ y = y' then 1 else 0) := by
  have hr := FrameChain.rightActM_slotPoint (outerCodeFamily _ _ M.hL M.hR) (listL k) (PY.tensor M.Rv) r
    charts.left.referenceClass
  have e := congrFun (congrFun hr (z, (y, x))) (z', (y', x))
  refine e.trans ?_
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Carrier.tensor_pass,
    passageBlock_successiveCarrierPassage]
  have hb : ∀ c : (outerCodeFamily _ _ M.hL M.hR).X false,
      passageBlock (successiveCarrierPassage (PY.pass false) (M.Rv.pass false)) charts.left.referenceClass c
        (y', x) (y, x) = (if y' = y then 1 else 0) * ((pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹) := by
    intro c
    have h := congrFun (congrFun (passageBlock_successiveCarrierPassage (PY.pass false) (M.Rv.pass false)
      charts.left.referenceClass c) (y', x)) (y, x)
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply] at h
    rw [h, Finset.sum_congr rfl fun h' _ => by rw [Rv_leftBlock_out_diag M h' x], ← Finset.sum_mul]
    congr 1
    have hc := congrFun (congrFun ((PY.magic false).columnSum c) y') y
    simpa [Matrix.sum_apply, Matrix.one_apply] using hc
  change ∑ c, _ * star (passageBlock (successiveCarrierPassage (PY.pass false) (M.Rv.pass false))
    charts.left.referenceClass c (y', x) (y, x)) = _
  have hsum : ∑ c : (outerCodeFamily _ _ M.hL M.hR).X false,
      rightMulM ((outerCodeFamily _ _ M.hL M.hR).frameMul (listL k))
        (slotPoint (outerCodeFamily _ _ M.hL M.hR) (listL k) r c) z z' = if z = z' then 1 else 0 := by
    have h1 := rightMulM_sum ((outerCodeFamily _ _ M.hL M.hR).frameMul (listL k)) Finset.univ
      (fun c => slotPoint (outerCodeFamily _ _ M.hL M.hR) (listL k) r c)
    have h2 := sum_listGamma (outerCodeFamily _ _ M.hL M.hR) (listL k) r
    have h3 := listRight_unit (outerCodeFamily _ _ M.hL M.hR) (listL k)
    have e := congrFun (congrFun (h1.symm.trans ((congrArg _ h2).trans h3)) z) z'
    exact ((Matrix.sum_apply _ _ _ _).symm).trans (e.trans (Matrix.one_apply (i := z) (j := z')))
  simp only [hb, star_mul']
  by_cases hy : y' = y
  · subst hy
    simp only [if_true, star_one, one_mul, ← Finset.sum_mul, hsum]
    simp [mul_comm]
    left
    split_ifs <;> grind
  · simp [hy, Ne.symm hy]

/-- The coordinates of `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y`: the lists, then `Ȳ` and `Y` in the coordinates `S` of the
masked source and `Z` in the coordinates `D ⊗ L_{R,0}` of the chart `G_L`. -/
abbrev VCoordC (k : ℕ) := (outerCodeFamily _ _ M.hL M.hR).Tup (listL k) ×
  (pair.leftSupport × ((pair.leftSupport × Fin q) × pair.leftSupport))

/-- The coordinates of the string `Vᵛ V Vᵛ V` with lists adjoined. -/
abbrev AmbCoordC (k : ℕ) := (outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × (Fin q × (Fin q × Fin q)))

/-- **The passage `c_𝒱` of the fine classes of rows through `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y`**: the lists are passed
by the exchange, then `Ȳ` by the mate `c̄`, `Z` by `c_Z` and `Y` by `c`, letter by letter. -/
abbrev transferAmbPassC (k : ℕ) :
    Matrix (VCoordC M k × pair.leftSupport) (pair.leftSupport × VCoordC M k) ℂ :=
  listPass (outerCodeFamily _ _ M.hL M.hR) (listL k)
    (successiveCarrierPassage (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M))
      (successiveCarrierPassage (hostZPassR M) (cornerPassC M)))

/-- **The isometry `Ξ` of `𝒱` into the string `Vᵛ V Vᵛ V`** with lists adjoined:
`1 ⊗ Ū_m ⊗ G_L ⊗ U_m`, regrouped. -/
def ambEmbedC (k : ℕ) : Matrix (AmbCoordC M k) (VCoordC M k) ℂ :=
  Matrix.of fun a v => (if a.1 = v.1 then 1 else 0) * star (cornerUR charts a.2.1 v.2.1) *
    hostZChartR charts (a.2.2.1, a.2.2.2.1) v.2.2.1 * cornerUR charts a.2.2.2.2 v.2.2.2

/-- **The junction action `r₁(p)`** on the string `Vᵛ V Vᵛ V`: the right action of `p` on `𝒩 ⊗ Vᵛ`, extended
by the identity on the other letters. -/
def junction1C (k : ℕ) (p : (outerCodeFamily _ _ M.hL M.hR).Tup (listL k) → ℂ) :
    Matrix (AmbCoordC M k) (AmbCoordC M k) ℂ :=
  Matrix.of fun a b => adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) M.Rv p (a.1, a.2.1) (b.1, b.2.1) *
    (if a.2.2 = b.2.2 then 1 else 0)

/-- **The junction action `r₃(p)`** on the string `Vᵛ V Vᵛ V`: the right action of `p` on `𝒩 ⊗ Vᵛ V Vᵛ`,
extended by the identity on the last letter. -/
def junction3C (k : ℕ) (p : (outerCodeFamily _ _ M.hL M.hR).Tup (listL k) → ℂ) :
    Matrix (AmbCoordC M k) (AmbCoordC M k) ℂ :=
  Matrix.of fun a b => adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.Rv.tensor (M.R1.tensor M.Rv)) p
      (a.1, (a.2.1, (a.2.2.1, a.2.2.2.1))) (b.1, (b.2.1, (b.2.2.1, b.2.2.2.1))) *
    (if a.2.2.2.2 = b.2.2.2.2 then 1 else 0)

/-- **The embedding `ι = r₁(p) r₃(p) (1 ⊗ δ ⊗ δ)`** of the transfer wire into the string `Vᵛ V Vᵛ V`. -/
def transferIotaC (k : ℕ) (r : Fin k) :
    Matrix (AmbCoordC M k) ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) ℂ :=
  junction1C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass) *
    junction3C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass) *
    Matrix.of fun a j => (if a.1 = j.1 then 1 else 0) * deltaMat q (a.2.1, a.2.2.1) j.2.1 *
      deltaMat q (a.2.2.2.1, a.2.2.2.2) j.2.2

/-- **The embedding `ι` on the transfer wire** `𝒥 = l(p) r(p) (𝒩 ⊗ A ⊗ A)`: `ι l(p) r(p)`. -/
def transferIotaJC (k : ℕ) (r : Fin k) :
    Matrix (AmbCoordC M k) ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) ℂ :=
  (transferIotaC M k r : Matrix (AmbCoordC M k) ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) ℂ) *
    transferProjC M k r

/-- **The embedding `ι : 𝒥 → 𝒱`**, read in the coordinates of `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y`: `Ξ^* ι l(p) r(p)`. -/
def transferIotaVC (k : ℕ) (r : Fin k) :
    Matrix (VCoordC M k) ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) ℂ :=
  ((ambEmbedC M k)ᴴ : Matrix (VCoordC M k) (AmbCoordC M k) ℂ) * transferIotaJC M k r

/-- **The projection `Q_ι = n_R² ι ι^*`** onto the range of `ι`, in the coordinates of `𝒱`. -/
def transferRangeProjC (k : ℕ) (r : Fin k) : Matrix (VCoordC M k) (VCoordC M k) ℂ :=
  ((q : ℂ) * (pair.leftSupport.card : ℂ)⁻¹) ^ 2 •
    ((transferIotaVC M k r : Matrix (VCoordC M k) _ ℂ) * (transferIotaVC M k r)ᴴ)

/-- **The passage `c_𝒥 = n_R² (ι^* ⊗ 1) c_𝒱 (1 ⊗ ι)` of the fine classes of rows through the transfer wire**
(Lemma 15.36), on `𝒩 ⊗ A ⊗ A`. -/
def transferPassC (k : ℕ) (r : Fin k) :
    Matrix (((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) × pair.leftSupport)
      (pair.leftSupport × ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q))) ℂ :=
  ((q : ℂ) * (pair.leftSupport.card : ℂ)⁻¹) ^ 2 •
    (((transferIotaVC M k r)ᴴ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ) :
        Matrix (((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) × pair.leftSupport)
          (VCoordC M k × pair.leftSupport) ℂ) * transferAmbPassC M k *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ transferIotaVC M k r))

end Corner

end SymPlGH.Paper.Section15Steps
