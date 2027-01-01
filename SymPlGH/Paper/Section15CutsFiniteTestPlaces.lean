module

public import SymPlGH.Paper.Section15CutsTwoLetterEmbedding
public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations

/-!
# Section 15.12, step 15.p.9.cuts: the finite test for the cuts at the passages of Lemma 15.39

At the places `p_c` of a list of numbers of both kinds, with the passages `bothSidesFP` of the fine classes of rows
and of columns through the strings returning to the place (Lemma 15.39), the algebra `𝒞` of the cuts (Section 15.8)
is the set of the central elements of `𝒩` whose two actions agree on the lift, at every place, of every object of
grade zero (`PrintedCuts`).

* `printedCuts_of_twoLetterParts_atPlaces`: **the finite test** (clause (CU); step 15.p.9.cuts): a central element
  of `𝒩` lies in `𝒞` as soon as its two actions agree on the lift, at every place, of the parts of grade zero of the
  two strings `F_L F_L` and `F_R F_R`. The lifts exist (Lemma 15.43(iv), `bothSides_lifts_exist`), the rules (L2)
  hold for maps and products (`bothSides_rule_L2`, `rule_L2_product_shore`), and every object of grade zero is
  carried into a juxtaposition of the two-letter parts (Lemma 15.44(iii), `twoLetter_embedding`).
* `printedCuts_iff_twoLetterParts_atPlaces`: the same as an equivalence: membership in `𝒞` is the agreement of the
  two actions on the lifts of the two-letter parts at every place.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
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
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (Corner.stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (Corner.p1C M) (Corner.colCut M))
  {N : ℕ} (sort : Fin (N + 1) → Bool)

namespace Corner

/-- The places of the list algebra, as an index type. -/
abbrev PlaceIdx : Type := {pc : (shoreFamily M).Tup sort → ℂ // IsPlace M sort pc}

/-- The passages of Lemma 15.39 at each place, read on the padded strings. -/
abbrev placesFP : ∀ (c : PlaceIdx M sort) (T : List Bool),
    FinePasses (shoreKindCharts M) sort (shoreFineWires M d) c.1 (padded T) :=
  fun c T => bothSidesFP M xfer roots conj keep positive d sort c.2 (padded T)

include hR hC in
/-- **The finite test** (clause (CU); step 15.p.9.cuts), at the passages of Lemma 15.39: a central element of `𝒩`
lies in `𝒞` as soon as its two actions agree on the lift, at every place, of the parts of grade zero of the two
strings `F_L F_L` and `F_R F_R`. -/
theorem printedCuts_of_twoLetterParts_atPlaces
    {z : (shoreFamily M).Tup sort → ℂ} (hz : ListCentral M sort z)
    (h2 : ∀ (c : PlaceIdx M sort)
      (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)),
      IsTwoLetterPart X → ∀ Y : Lifted X, ActsAlike Y.Λ.bim z) :
    PrintedCuts M d sort (fun c : PlaceIdx M sort => c.1) (placesFP M xfer roots conj keep positive d sort) z :=
  printedCuts_of_twoLetterParts_embedded M d sort (fun c : PlaceIdx M sort => c.1)
    (placesFP M xfer roots conj keep positive d sort) xfer conj keep
    (fun c X => (bothSides_lifts_exist M xfer roots conj keep positive d hR hC c.2).1 X)
    (fun c _ _ Y Y' => bothSides_rule_L2 M xfer roots conj keep positive d hR hC c.2 Y Y')
    (fun c _ _ _ Y Y' Y'' => rule_L2_product_shore c.2 Y Y' Y'') hz h2

include hR hC in
/-- **The finite test as an equivalence** (clause (CU); step 15.p.9.cuts), at the passages of Lemma 15.39: a
central element of `𝒩` lies in `𝒞` if and only if its two actions agree on the lift, at every place, of the parts
of grade zero of the two strings `F_L F_L` and `F_R F_R`. -/
theorem printedCuts_iff_twoLetterParts_atPlaces (z : (shoreFamily M).Tup sort → ℂ) :
    PrintedCuts M d sort (fun c : PlaceIdx M sort => c.1) (placesFP M xfer roots conj keep positive d sort) z ↔
      ListCentral M sort z ∧ ∀ (c : PlaceIdx M sort)
        (X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)),
        IsTwoLetterPart X → ∀ Y : Lifted X, ActsAlike Y.Λ.bim z :=
  ⟨fun h => ⟨h.1, fun c X _ Y => h.2 c X Y⟩,
    fun h => printedCuts_of_twoLetterParts_atPlaces M xfer roots conj keep positive d hR hC sort h.1 h.2⟩

end Corner

end SymPlGH.Paper.Section15Steps
