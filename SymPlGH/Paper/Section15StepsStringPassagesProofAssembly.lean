module

public import SymPlGH.Paper.Section15StepsStringPassagesProofJunction
public import SymPlGH.Paper.Section15StepsStringPassagesProofRealisable
public import SymPlGH.Paper.Section15StepsStringPassagesProofSeeds
public import SymPlGH.Paper.Section15StepsListBanksPass

/-!
# Section 15.11, Lemma 15.38 (7g): the strings

At the matrices of the shores, with `k = N + 1` numbers of the coarse classes of columns, the passages
`c_T = stringPass` of the fine classes of rows through the strings returning to the place satisfy every clause of
Lemma 15.38: realisable passages on the range commuting with the two actions (i), the letters (ii), the gluing
maps with the passage of the transfer wire (iii), the seeds, the junction and the host.

* `stringPass_seeds`: the seeds of every string;
* `stringPassages`: Lemma 15.38.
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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

namespace Corner

theorem stringPass_seeds (k : ℕ) (r : Fin k)
    (hfin : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r))) (hk : 0 < k) :
    StringPassagesSeeds M k r (stringPass M k r) := by
  intro T
  cases T with
  | nil => exact emptyPass_seed M k r
  | cons b T =>
    obtain ⟨h1, h2⟩ := stringPassAux_seeds M k r hfin hk T b
    exact ⟨h1, stringSeed_ne M k r (b :: T), h2⟩

include xfer roots conj keep positive in
/-- **Lemma 15.38 (7g), strings**: at the matrices of the shores, the passages `c_T` of the fine classes of rows
through the strings returning to the place `p = γ_𝔯(e_{csup})` have all the properties of 7g, with the passage
`c_𝒥` of the transfer wire (Lemma 15.36). -/
theorem stringPassages (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left) (N : ℕ)
    (r : Fin (N + 1)) : stringPassages_statement M (N + 1) r d (transferPass M (N + 1) r) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive N r
  have hk : 0 < N + 1 := Nat.succ_pos N
  refine ⟨stringPass M (N + 1) r, fun T => ⟨stringPass_adjoint_realisable M xfer roots conj keep positive d N r T,
      stringPass_onRange M (N + 1) r hfin hk T, fun η a b => stringPass_actions M (N + 1) r hfin hk T η a b⟩,
    ⟨fun b T => (stringPassAux_laws M (N + 1) r hfin hk T b).first, stringPass_lastLetter M (N + 1) r hfin hk⟩,
    stringPass_gluing M (N + 1) r hfin hk, stringPass_seeds M (N + 1) r hfin hk,
    stringPass_junction M (N + 1) r hfin hk, stringPass_host M (N + 1) r hfin hk⟩

end Corner

end SymPlGH.Paper.Section15Steps
