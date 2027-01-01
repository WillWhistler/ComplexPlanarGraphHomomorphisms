module

public import SymPlGH.Paper.Section15StepsStringsCorner
public import SymPlGH.Evaluation.Odd.Structure.AlgebraBlocks

/-!
# Lemma 15.36 (7e): the transfer wire

At the matrices `M` of the left shore, with lists of the coarse classes of columns adjoined and
`p = γ_𝔯(e_{csup})`, `A = L_0` is the wire of the functions on the rows (`M.AL`), `V = L1`, `Vᵛ = Lv`.
The transfer wire is the string of two letters `A` returning to `p`, `𝒥 = (A A)^p`
(`transferProj`), and `δ : A → Vᵛ ⊗ V`, `e_x ↦ ē_x ⊗ e_x` (`deltaMat`), is the copying from a leg of
degree zero to the legs of the degrees `-1` and `1`.

* `junction_delta`: **`(1 ⊗ δ^*) r(p) (1 ⊗ δ) = 1/n_R`** on `𝒩 ⊗ Y ⊗ A` for every wire `Y` passed by the
  coarse classes, `r(p)` the action at the junction between the two letters of `δ`; the diagonal
  entries of every entry of the passage of `C_R` through `Vᵛ` out of `csup` are `|S|/q = 1/n_R`.
-/

@[expose] public section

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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The copying `δ : A → Vᵛ ⊗ V`**, `e_x ↦ ē_x ⊗ e_x`. -/
abbrev deltaMat (q : ℕ) : Matrix (Fin q × Fin q) (Fin q) ℂ := coordinateCopy (C := Fin q)

/-- **The transfer wire** `𝒥 = (A A)^p`: the projection `l(p) r(p)` of the string of two letters `A`
returning to `p`. -/
abbrev transferProj (k : ℕ) (r : Fin k) :
    Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q))
      ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) ℂ :=
  returnProj (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.AL.tensor M.AL)
    (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass)

/-- **`(1 ⊗ δ^*) r(p) (1 ⊗ δ) = 1/n_R`** (Lemma 15.36): for every wire `Y` passed by the coarse classes,
on `𝒩 ⊗ Y ⊗ A`, with `r(p)` the right action of `p` on `𝒩 ⊗ Y ⊗ Vᵛ`, extended by the identity on `V`.
In entries: the action `r(p)` at the diagonal of the letter `Vᵛ` is `|S|/q` times the identity. -/
theorem junction_delta (k : ℕ) (r : Fin k) {Y : Type} [Fintype Y] [DecidableEq Y]
    (PY : (outerCodeFamily _ _ M.hL M.hR).Carrier Y)
    (z z' : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) (y y' : Y) (x : Fin q) :
    adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) (PY.tensor M.Lv)
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass)
        (z, (y, x)) (z', (y', x)) =
      (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹ * (if z = z' ∧ y = y' then 1 else 0) := by
  have hr := FrameChain.rightActM_slotPoint (outerCodeFamily _ _ M.hL M.hR) (listR k) (PY.tensor M.Lv) r
    charts.right.referenceClass
  have e := congrFun (congrFun hr (z, (y, x))) (z', (y', x))
  refine e.trans ?_
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Carrier.tensor_pass,
    passageBlock_successiveCarrierPassage]
  have hb : ∀ c : (outerCodeFamily _ _ M.hL M.hR).X true,
      passageBlock (successiveCarrierPassage (PY.pass true) (M.Lv.pass true)) charts.right.referenceClass c
        (y', x) (y, x) = (if y' = y then 1 else 0) * ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹) := by
    intro c
    have h := congrFun (congrFun (passageBlock_successiveCarrierPassage (PY.pass true) (M.Lv.pass true)
      charts.right.referenceClass c) (y', x)) (y, x)
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply] at h
    rw [h, Finset.sum_congr rfl fun h' _ => by rw [M.Lv_rightBlock_out_diag h' x], ← Finset.sum_mul]
    congr 1
    have hc := congrFun (congrFun ((PY.magic true).columnSum c) y') y
    simpa [Matrix.sum_apply, Matrix.one_apply] using hc
  change ∑ c, _ * star (passageBlock (successiveCarrierPassage (PY.pass true) (M.Lv.pass true))
    charts.right.referenceClass c (y', x) (y, x)) = _
  have hsum : ∑ c : (outerCodeFamily _ _ M.hL M.hR).X true,
      rightMulM ((outerCodeFamily _ _ M.hL M.hR).frameMul (listR k))
        (slotPoint (outerCodeFamily _ _ M.hL M.hR) (listR k) r c) z z' = if z = z' then 1 else 0 := by
    have h1 := rightMulM_sum ((outerCodeFamily _ _ M.hL M.hR).frameMul (listR k)) Finset.univ
      (fun c => slotPoint (outerCodeFamily _ _ M.hL M.hR) (listR k) r c)
    have h2 := sum_listGamma (outerCodeFamily _ _ M.hL M.hR) (listR k) r
    have h3 := listRight_unit (outerCodeFamily _ _ M.hL M.hR) (listR k)
    have e := congrFun (congrFun (h1.symm.trans ((congrArg _ h2).trans h3)) z) z'
    have e' := (Matrix.sum_apply z z' Finset.univ _).symm.trans e
    simpa [Matrix.one_apply] using e'
  simp only [hb, star_mul']
  by_cases hy : y' = y
  · subst hy
    simp only [if_true, star_one, one_mul, ← Finset.sum_mul, hsum]
    simp [mul_comm]
    left; by_cases hz : z = z'
    · exact (if_pos hz).trans (if_pos ⟨hz, trivial⟩).symm
    · exact (if_neg hz).trans (if_neg (fun h => hz h.1)).symm
  · simp [hy, Ne.symm hy]

/-- The coordinates of `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y`: the lists, then `Ȳ` and `Y` in the coordinates `S` of the
masked source and `Z` in the coordinates `D ⊗ L_{R,0}` of the chart `G_L`. -/
abbrev VCoord (k : ℕ) := (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) ×
  (pair.rightSupport × ((pair.rightSupport × Fin q) × pair.rightSupport))

/-- The coordinates of the string `Vᵛ V Vᵛ V` with lists adjoined. -/
abbrev AmbCoord (k : ℕ) := (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × (Fin q × (Fin q × Fin q)))

/-- **The passage `c_𝒱` of the fine classes of rows through `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y`**: the lists are passed
by the exchange, then `Ȳ` by the mate `c̄`, `Z` by `c_Z` and `Y` by `c`, letter by letter. -/
abbrev transferAmbPass (k : ℕ) :
    Matrix (VCoord M k × pair.rightSupport) (pair.rightSupport × VCoord M k) ℂ :=
  listPass (outerCodeFamily _ _ M.hL M.hR) (listR k)
    (successiveCarrierPassage (SymPlGH.Paper.StepsDualYB.mate (cornerPass M))
      (successiveCarrierPassage (hostZPass M) (cornerPass M)))

/-- **The isometry `Ξ` of `𝒱` into the string `Vᵛ V Vᵛ V`** with lists adjoined:
`1 ⊗ Ū_m ⊗ G_L ⊗ U_m`, regrouped. -/
def ambEmbed (k : ℕ) : Matrix (AmbCoord M k) (VCoord M k) ℂ :=
  Matrix.of fun a v => (if a.1 = v.1 then 1 else 0) * star (charts.right.maskedSource a.2.1 v.2.1) *
    hostZChart charts (a.2.2.1, a.2.2.2.1) v.2.2.1 * charts.right.maskedSource a.2.2.2.2 v.2.2.2

/-- **The junction action `r₁(p)`** on the string `Vᵛ V Vᵛ V`: the right action of `p` on `𝒩 ⊗ Vᵛ`, extended
by the identity on the other letters. -/
def junction1 (k : ℕ) (p : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) → ℂ) :
    Matrix (AmbCoord M k) (AmbCoord M k) ℂ :=
  Matrix.of fun a b => adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) M.Lv p (a.1, a.2.1) (b.1, b.2.1) *
    (if a.2.2 = b.2.2 then 1 else 0)

/-- **The junction action `r₃(p)`** on the string `Vᵛ V Vᵛ V`: the right action of `p` on `𝒩 ⊗ Vᵛ V Vᵛ`,
extended by the identity on the last letter. -/
def junction3 (k : ℕ) (p : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) → ℂ) :
    Matrix (AmbCoord M k) (AmbCoord M k) ℂ :=
  Matrix.of fun a b => adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.Lv.tensor (M.L1.tensor M.Lv)) p
      (a.1, (a.2.1, (a.2.2.1, a.2.2.2.1))) (b.1, (b.2.1, (b.2.2.1, b.2.2.2.1))) *
    (if a.2.2.2.2 = b.2.2.2.2 then 1 else 0)

/-- **The embedding `ι = r₁(p) r₃(p) (1 ⊗ δ ⊗ δ)`** of the transfer wire into the string `Vᵛ V Vᵛ V`. -/
def transferIota (k : ℕ) (r : Fin k) :
    Matrix (AmbCoord M k) ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) ℂ :=
  junction1 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) *
    junction3 M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) *
    Matrix.of fun a j => (if a.1 = j.1 then 1 else 0) * deltaMat q (a.2.1, a.2.2.1) j.2.1 *
      deltaMat q (a.2.2.2.1, a.2.2.2.2) j.2.2

/-- **The embedding `ι` on the transfer wire** `𝒥 = l(p) r(p) (𝒩 ⊗ A ⊗ A)`: `ι l(p) r(p)`. -/
def transferIotaJ (k : ℕ) (r : Fin k) :
    Matrix (AmbCoord M k) ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) ℂ :=
  (transferIota M k r : Matrix (AmbCoord M k) ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) ℂ) *
    transferProj M k r

/-- **The embedding `ι : 𝒥 → 𝒱`**, read in the coordinates of `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y`: `Ξ^* ι l(p) r(p)`. -/
def transferIotaV (k : ℕ) (r : Fin k) :
    Matrix (VCoord M k) ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) ℂ :=
  ((ambEmbed M k)ᴴ : Matrix (VCoord M k) (AmbCoord M k) ℂ) * transferIotaJ M k r

/-- **The projection `Q_ι = n_R² ι ι^*`** onto the range of `ι`, in the coordinates of `𝒱`. -/
def transferRangeProj (k : ℕ) (r : Fin k) : Matrix (VCoord M k) (VCoord M k) ℂ :=
  ((q : ℂ) * (pair.rightSupport.card : ℂ)⁻¹) ^ 2 •
    ((transferIotaV M k r : Matrix (VCoord M k) _ ℂ) * (transferIotaV M k r)ᴴ)

/-- **The passage `c_𝒥 = n_R² (ι^* ⊗ 1) c_𝒱 (1 ⊗ ι)` of the fine classes of rows through the transfer wire**
(Lemma 15.36), on `𝒩 ⊗ A ⊗ A`. -/
def transferPass (k : ℕ) (r : Fin k) :
    Matrix (((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) × pair.rightSupport)
      (pair.rightSupport × ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q))) ℂ :=
  ((q : ℂ) * (pair.rightSupport.card : ℂ)⁻¹) ^ 2 •
    (((transferIotaV M k r)ᴴ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ) :
        Matrix (((outerCodeFamily _ _ M.hL M.hR).Tup (listR k) × (Fin q × Fin q)) × pair.rightSupport)
          (VCoord M k × pair.rightSupport) ℂ) * transferAmbPass M k *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ transferIotaV M k r))

end Corner

end SymPlGH.Paper.Section15Steps
