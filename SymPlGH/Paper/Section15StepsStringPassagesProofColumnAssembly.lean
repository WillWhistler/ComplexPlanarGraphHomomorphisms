module

public import SymPlGH.Paper.Section15StepsStringPassagesProofAssembly
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnJunction
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnHost
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnRealisable
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnSeeds
public import SymPlGH.Paper.Section15StepsColumnsListBanksPass

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the mirror strings

The two sides exchanged: at the matrices of the shores, with `k = N + 1` numbers of the coarse classes of rows, the
passages `c'_T = stringPassColumn` of the fine classes of columns through the mirror strings returning to the place
`p = γ_𝔩(e_{rsup})` satisfy every clause of Lemma 15.38 on the other side: realisable passages on the range commuting
with the two actions (i), the letters (ii), the gluing maps with the passage of the transfer wire `𝒥'` (iii), the
seeds, the junction and the host.

* `stringPass_seedsColumn`: the seeds of every mirror string;
* `stringPassagesColumn`: Lemma 15.38 on the other side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

namespace Corner

theorem stringPass_seedsColumn (k : ℕ) (r : Fin k)
    (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r))) (hk : 0 < k) :
    StringPassagesSeedsC M k r (stringPassColumn M k r) := by
  intro T
  cases T with
  | nil => exact emptyPass_seedColumn M k r
  | cons b T =>
    obtain ⟨h1, h2⟩ := stringPassAux_seedsColumn M k r hfin hk T b
    exact ⟨h1, stringSeed_neColumn M k r (b :: T), h2⟩

include xfer roots conj keep positive in
/-- **Lemma 15.38 (7g) on the other side, mirror strings** (Lemma 15.39): at the matrices of the shores, the
passages `c'_T` of the fine classes of columns through the mirror strings returning to the place
`p = γ_𝔩(e_{rsup})` have all the properties of 7g, with the passage `c_𝒥'` of the transfer wire. -/
theorem stringPassagesColumn (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left) (N : ℕ)
    (r : Fin (N + 1)) : stringPassages_statementC M (N + 1) r d (transferPassC M (N + 1) r) := by
  have hfin := transfer_finitePowerRaysC M xfer roots conj keep positive N r
  have hk : 0 < N + 1 := Nat.succ_pos N
  refine ⟨stringPassColumn M (N + 1) r, fun T => ⟨stringPass_adjoint_realisableColumn M xfer roots conj keep positive d N r T,
      stringPass_onRangeColumn M (N + 1) r hfin hk T, fun η a b => stringPass_actionsColumn M (N + 1) r hfin hk T η a b⟩,
    ⟨fun b T => (stringPassAux_lawsColumn M (N + 1) r hfin hk T b).first, stringPass_lastLetterColumn M (N + 1) r hfin hk⟩,
    stringPass_gluingColumn M (N + 1) r hfin hk, stringPass_seedsColumn M (N + 1) r hfin hk,
    stringPass_junctionColumn M (N + 1) r hfin hk, stringPass_hostColumn M (N + 1) r hfin hk⟩

end Corner

end SymPlGH.Paper.Section15Steps
