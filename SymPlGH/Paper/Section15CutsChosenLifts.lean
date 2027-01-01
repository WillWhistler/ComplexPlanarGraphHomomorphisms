module

public import SymPlGH.Paper.Section15CutsFiniteTestPlaces
public import SymPlGH.Paper.Section15StepsSymmetryBWire

/-!
# Section 15.12, step 15.p.9.cuts: the finite test on one chosen lift of each generating letter

At the places `p_c` of a list of numbers of both kinds, with the passages of Lemma 15.39, the algebra `𝒞` of the cuts
(`PrintedCuts`) is tested on the lift of one object at each place and side: the letter of the generating wire of the
side `b`, the part of grade zero of the string `F_b F_b` (Lemma 15.44(iii)), with any one of its lifts. Every part of
grade zero of a two-letter string of the side `b` is that letter up to a unitary map of `𝔉₀`
(`twoLetterPart_unitary`); its lift is an isometry by (L2), and an isometric map of bimodules carries the agreement
of the two actions back.

* `Corner.actsAlike_twoLetterPart_of_chosen`: agreement on one lift of the generating letter of the side `b` gives
  agreement on every lift of every part of grade zero of a two-letter string of that side.
* `Corner.printedCuts_iff_chosenLifts`: **membership in `𝒞` is centrality and agreement of the two actions on one
  chosen lift of each generating letter at every place** (clause (CU); step 15.p.9.cuts).
* `Corner.chosenLift`, `Corner.printedCuts_iff_chosenLift`: the same with the lifts of Lemma 15.43(iv) chosen once.

Paper: clause (CU); step 15.p.9.cuts; Lemmas 15.43(iv), 15.44(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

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

include hR hC in
/-- **Agreement on one lift of the generating letter gives agreement on every two-letter part of that side**: a
part of grade zero of a two-letter string of the side `b` is the generating letter of `b` up to a unitary map of
`𝔉₀`, whose lift is an isometric map of bimodules by (L2). -/
theorem actsAlike_twoLetterPart_of_chosen (c : PlaceIdx M sort)
    {X : GradeZeroRange M d sort c.1 (placesFP M xfer roots conj keep positive d sort c)} {b : Bool}
    (hw : X.word = [(b, false), (b, false)]) (hP : X.incl * X.inclᴴ = X.part.P)
    (Yc : Lifted (generatingLetter M d sort c.1 (placesFP M xfer roots conj keep positive d sort c) b))
    (V : Lifted X) {z : (shoreFamily M).Tup sort → ℂ} (h : ActsAlike Yc.Λ.bim z) : ActsAlike V.Λ.bim z := by
  obtain ⟨u, hu, hi, -⟩ := twoLetterPart_unitary hw hP
  have H := bothSides_rule_L2 M xfer roots conj keep positive d hR hC c.2 V Yc
  obtain ⟨f, hf, -⟩ := H.1 u hu
  exact actsAlike_of_isometry hf.1
    (lift_isometry H (bothSides_rule_L2 M xfer roots conj keep positive d hR hC c.2 V V) hu hi hf) h

include hR hC in
/-- **The finite test on chosen lifts** (clause (CU); step 15.p.9.cuts), at the passages of Lemma 15.39: for any
choice `Yc c b` of a lift of the generating letter of the side `b` at the place `c`, a central element of `𝒩` lies in
`𝒞` if and only if its two actions agree on every `Yc c b`. -/
theorem printedCuts_iff_chosenLifts
    (Yc : ∀ (c : PlaceIdx M sort) (b : Bool),
      Lifted (generatingLetter M d sort c.1 (placesFP M xfer roots conj keep positive d sort c) b))
    (z : (shoreFamily M).Tup sort → ℂ) :
    PrintedCuts M d sort (fun c : PlaceIdx M sort => c.1) (placesFP M xfer roots conj keep positive d sort) z ↔
      ListCentral M sort z ∧ ∀ (c : PlaceIdx M sort) (b : Bool), ActsAlike (Yc c b).Λ.bim z :=
  ⟨fun h => ⟨h.1, fun c b => h.2 c _ (Yc c b)⟩,
    fun h => printedCuts_of_twoLetterParts_atPlaces M xfer roots conj keep positive d hR hC sort h.1
      fun c _ ⟨b, hw, hP⟩ V =>
        actsAlike_twoLetterPart_of_chosen M xfer roots conj keep positive d hR hC sort c hw hP (Yc c b) V (h.2 c b)⟩

include hR hC in
/-- **The lifts of the generating letters, chosen once** at every place and side (Lemma 15.43(iv)). -/
def chosenLift (c : PlaceIdx M sort) (b : Bool) :
    Lifted (generatingLetter M d sort c.1 (placesFP M xfer roots conj keep positive d sort c) b) :=
  Classical.choice ((bothSides_lifts_exist M xfer roots conj keep positive d hR hC c.2).1 _)

include hR hC in
/-- **The finite test on the lifts chosen once** (clause (CU); step 15.p.9.cuts): a central element of `𝒩` lies in
`𝒞` if and only if its two actions agree on the chosen lift of the generating letter of each side at every place. -/
theorem printedCuts_iff_chosenLift (z : (shoreFamily M).Tup sort → ℂ) :
    PrintedCuts M d sort (fun c : PlaceIdx M sort => c.1) (placesFP M xfer roots conj keep positive d sort) z ↔
      ListCentral M sort z ∧ ∀ (c : PlaceIdx M sort) (b : Bool),
        ActsAlike (chosenLift M xfer roots conj keep positive d hR hC sort c b).Λ.bim z :=
  printedCuts_iff_chosenLifts M xfer roots conj keep positive d hR hC sort
    (chosenLift M xfer roots conj keep positive d hR hC sort) z

end Corner

end SymPlGH.Paper.Section15Steps
