module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostStepsHold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubStage

/-!
# The runs of the shaded doubled leaf, from the stages of the row (Lemma 14.9(b), Lemma 14.40)

The record after the shaded doubled leaf keeps the runs of the diagram (`SLRunsPlus`) from the row up to the record
before the box (`SLPreBoxRow`), the box and the merge away from the final digon (`SLBoxMergeStage`), and in the final
digon the box of the leaf (`SLBoxStage`), the facts of the record after it (`SLBoxedFactsFinal`), the row of the hub
(`SLHubRow`) and the facts of the record before the last retirement (`SLHubFactsFinal`): the steps of the normal
form of the hub hold at every record of the run (`slPostSteps_holds`), and the final digon is assembled by
`slBoxFinalStage_of` and `slHubStage_of` (`slRunsPlus_of_stages`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The record after the shaded doubled leaf keeps the runs of the diagram** (Lemma 14.9(b), Lemma 14.23), from the
stages of the row (see the head of the file). -/
theorem slRunsPlus_of_stages (hM : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hF : Cat.FlatCat) (hFR : Cat.FlatReach) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (hRow : SLPreBoxRow D Cat K Kt letters decs PM ops test scale)
    (hBM : SLBoxMergeStage D Cat K Kt letters decs PM ops test scale)
    (hBox : SLBoxStage D Cat K Kt letters decs PM ops test scale)
    (hFacts : SLBoxedFactsFinal D Cat K Kt letters decs PM ops test scale)
    (hHubRow : SLHubRow D Cat K Kt letters decs PM ops test scale)
    (hHubFacts : SLHubFactsFinal D Cat K Kt letters decs PM ops test scale) :
    SLRunsPlus D Cat K Kt letters decs PM ops test scale :=
  slRunsPlus_of D ops test scale hM hCat hNew hK htr hF hFR hWL hOW hRow hBM
    (slPostSteps_holds D Cat K Kt letters decs PM ops test scale)
    (slBoxFinalStage_of hCat hNew hK htr hF hWL hOW laws hBF hBox hFacts (slHubStage_of htr hF hWL hOW hHubRow hHubFacts))

end SymPlGH.Paper.Section14Record
