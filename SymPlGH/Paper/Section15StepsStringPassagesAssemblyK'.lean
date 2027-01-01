module

public import SymPlGH.Paper.Section15StepsStringPassagesK'
public import SymPlGH.Paper.Section15StepsStringPassagesProofAssembly
public import SymPlGH.Paper.Section15DualLegRowsHost

/-!
# Lemma 15.38 (7g) for the dual leg: the strings of `K′`, with their host

At the charts `K′ = dualLegCharts M` the string `V Vᵛ` of `K′` is the string `Vᵛ V` of the shore, and the host of
`K′` is read through the conjugate chart `G̃'` of the shore (`hostChartStrT`), with the passage `c'_Z`
(`hostZPassT`).

* `hostStrChartK'`, `StringPassagesHostK'`: the host clause of Lemma 15.38 at `K′`;
* `stringPassages_statementK'`: Lemma 15.38 at `K′`; `stringPassagesK'`: at one number it holds for the passages
  `stringPassK' M 1 0` of the fine classes of rows through the strings of `K′`, given their host clause.

Paper: Lemma 15.17(a); Lemma 15.38.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.TwoSorted.MaskedDoubleHadamardForm
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

/-! ### Lemma 15.38 at `K′` -/

section Strings

variable (k : ℕ) (r : Fin k)

/-- **The chart of the host of `K′`** in the coordinates of the string `V Vᵛ` of `K′` with lists adjoined:
`L_p ⊗ G̃'`, the string `V Vᵛ` of `K′` being the string `Vᵛ V` of the shore. -/
def hostStrChartK' : Matrix (ListTup M k × strType q [true, false]) (ListTup M k × (pair.rightSupport × Fin q)) ℂ :=
  (listLeft (outerCodeFamily _ _ M.hL M.hR) (listR k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r S.charts.right.referenceClass) ⊗ₖ
    hostChartStrT M).submatrix (strListEquiv (listR k) [true, false]) id

/-- **The host at `K′`** (7g): for the string `V Vᵛ` of `K′` the passage is the passage `c'_Z` of the host of `K′`,
carried by the list algebra beside it, read through the chart of the host. -/
def StringPassagesHostK'
    (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × pair.rightSupport)
      (pair.rightSupport × (ListTup M k × strType q T)) ℂ) : Prop :=
  c [true, false] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostStrChartK' M k r) =
    (hostStrChartK' M k r ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
      listPass (outerCodeFamily _ _ M.hL M.hR) (listR k) (hostZPassT M)

/-- **Lemma 15.38 (7g) at `K′`**: the fine classes of rows pass every string of `K′` returning to the place
`p = γ_𝔯(e_{csup})` by realisable passages that (i) commute with the two actions of the list algebra, (ii) commute
with the actions of the fine classes on the first and the last letter, (iii) commute with the gluing maps; and there
is a junction at the place, the seeds `w̃_T` of `K′` are transparent and not zero, and for the string `V Vᵛ` of `K′`
the passage is that of the host of `K′`. -/
def stringPassages_statementK' (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
    (cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × pair.rightSupport)
      (pair.rightSupport × (ListTup M k × (Fin q × Fin q))) ℂ) : Prop :=
  ∃ c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × pair.rightSupport)
      (pair.rightSupport × (ListTup M k × strType q T)) ℂ,
    StringPassagesLawsK' M k r d c ∧ StringPassagesLetters M k c ∧ StringPassagesGluingK' M k r cJ c ∧
      StringPassagesSeedsK' M k r c ∧ StringPassagesJunctionK' M k r c ∧ StringPassagesHostK' M k r c

end Strings

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

include xfer roots conj keep positive in
/-- **Lemma 15.38 (7g) at `K′`, at one number**: the passages `stringPassK' M 1 0` of the fine classes of rows
through the strings of `K′` returning to the place have all the properties of 7g, with the passage `c_𝒥` of the
transfer wire, when the passage through the string `V Vᵛ` of `K′` is that of the host of `K′`. -/
theorem stringPassagesK' (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
    (hhost : StringPassagesHostK' M 1 0 (stringPassK' M 1 0)) :
    stringPassages_statementK' M 1 0 d (transferPass M 1 0) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have hk : 0 < 1 := Nat.one_pos
  have hlaws : StringPassagesLaws M 1 0 d (stringPass M 1 0) := fun T =>
    ⟨stringPass_adjoint_realisable M xfer roots conj keep positive d 0 0 T,
      stringPass_onRange M 1 0 hfin hk T, fun η a b => stringPass_actions M 1 0 hfin hk T η a b⟩
  have hlet : StringPassagesLetters M 1 (stringPass M 1 0) :=
    ⟨fun b T => (stringPassAux_laws M 1 0 hfin hk T b).first, stringPass_lastLetter M 1 0 hfin hk⟩
  exact ⟨stringPassK' M 1 0, stringPassagesLaws_dual hlaws, stringPassagesLetters_dual hlet,
    stringPassagesGluing_dual (stringPass_gluing M 1 0 hfin hk),
    stringPassagesSeeds_dual (stringPass_seeds M 1 0 hfin hk),
    stringPassagesJunction_dual (stringPass_junction M 1 0 hfin hk), hhost⟩

end Corner

end SymPlGH.Paper.Section15Steps
