module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvBelow
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvCounts
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvContentLetters
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvFormsOff

/-!
# The pass of a deleted corner keeps the invariants between the stages (proof of Theorem 14.10, `Clearing`)

From the invariants between the stages and sound forms at a record, the record after the pass at `k`
(`Record.passRec`) keeps the invariants between the stages and has sound forms (`passRec_stageInv`), when the place
of the pass is as `PassSpot` says (or the moved stretch is empty, and the record is kept). It keeps the dart code,
the exponent, the leaves, the corner and readout leaves and the roots of the vertex trees; its program with three for
each crossing grows by at most three for each node of the moved trees and two, its expressions by two for each piece
(`passRec_counts_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The pass keeps the invariants between the stages and the sound forms**, at a place as `PassSpot` says. -/
theorem passRec_stageInv_of_spot (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hs : PassSpot r k)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) :
    StageInv K letters (r.passRec k) ∧ (r.passRec k).FormsSound K Kt := by
  have hform := pass_hform hF hs
  obtain ⟨-, hB, -, hne, hon, -⟩ := passWs_facts hS hs
  have hsk := passRec_stretchesKeyed hS hs
  refine ⟨{ backward := by rw [passRec_program hs.fz_ne]; exact hB
            treesBelow := passRec_treesBelow hS hs
            fit := passRec_fit hS hs
            keyed := passRec_itemsKeyed hS hs
            typed := passRec_wellTyped hS hs hform hK
            exprsBelow := passRec_exprsBelow hS hs
            exprLinear := passRec_exprsLinear hS hs hform
            exprBackward := passRec_exprsBackward hS hs hform
            contentsFree := passRec_contentsFree hS hs hform
            contentItems := passRec_contentItems hS hs hform hK
            stretchesKeyed := ⟨hsk.1, hsk.2.1⟩
            facesNodup := passRec_facesNodup hs hS.facesNodup
            keysNodup := passRec_keysNodup hS hs
            wordsNonempty := by rw [passRec_program hs.fz_ne]; exact hne
            formItems := passRec_formItems hS hs hform hK
            mapsFree := passRec_mapsFree hS hs hform
            formsNodup := passRec_formsNodup hS hs
            formsInBanks := passRec_formsInBanks hS hs hform
            formsGen := passRec_formsGen hS hs hF hK hdim PL M
            exprTyped := passRec_exprTyped hS hs hK
            entriesStart := passRec_entriesStart hS hs
            fixedArity := passRec_fixedArity hS hs
            programOn := by rw [passRec_program hs.fz_ne]; exact hon
            itemsOfTrees := passRec_itemsOfTrees hS hs
            vertexLeaves := passRec_vertexLeaves hs hS.vertexLeaves
            stretchesShaded := hsk.2.2
            contentLetters := passRec_contentLetters hS hs hK hF hS.contentLetters
            belowSep := passRec_belowSep hS hs hform
            contentWord := passRec_contentWord hS hs hK hF hS.contentWord },
    passRec_formsSound hS hs hF hK hdim PL⟩

/-- **The pass keeps the invariants between the stages and the forms**, when one content `c`, not that of the face of
`k`, has no form required. -/
theorem passRec_stageInv_off {c : ℕ} (hS : StageInv K letters r) (hF : r.FormsSoundOff K Kt c) (hs : PassSpot r k)
    (hc : (r.passCupFace k).2.2 ≠ c)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) :
    StageInv K letters (r.passRec k) ∧ (r.passRec k).FormsSoundOff K Kt c := by
  have hform := pass_hform_off hF hs hc
  obtain ⟨-, hB, -, hne, hon, -⟩ := passWs_facts hS hs
  have hsk := passRec_stretchesKeyed hS hs
  refine ⟨{ backward := by rw [passRec_program hs.fz_ne]; exact hB
            treesBelow := passRec_treesBelow hS hs
            fit := passRec_fit hS hs
            keyed := passRec_itemsKeyed hS hs
            typed := passRec_wellTyped hS hs hform hK
            exprsBelow := passRec_exprsBelow hS hs
            exprLinear := passRec_exprsLinear hS hs hform
            exprBackward := passRec_exprsBackward hS hs hform
            contentsFree := passRec_contentsFree hS hs hform
            contentItems := passRec_contentItems hS hs hform hK
            stretchesKeyed := ⟨hsk.1, hsk.2.1⟩
            facesNodup := passRec_facesNodup hs hS.facesNodup
            keysNodup := passRec_keysNodup hS hs
            wordsNonempty := by rw [passRec_program hs.fz_ne]; exact hne
            formItems := passRec_formItems hS hs hform hK
            mapsFree := passRec_mapsFree hS hs hform
            formsNodup := passRec_formsNodup hS hs
            formsInBanks := passRec_formsInBanks hS hs hform
            formsGen := passRec_formsGen_off hS hs hF hc hK hdim PL M
            exprTyped := passRec_exprTyped hS hs hK
            entriesStart := passRec_entriesStart hS hs
            fixedArity := passRec_fixedArity hS hs
            programOn := by rw [passRec_program hs.fz_ne]; exact hon
            itemsOfTrees := passRec_itemsOfTrees hS hs
            vertexLeaves := passRec_vertexLeaves hs hS.vertexLeaves
            stretchesShaded := hsk.2.2
            contentLetters := passRec_contentLetters_of_form hS hs hK hform hS.contentLetters
            belowSep := passRec_belowSep hS hs hform
            contentWord := passRec_contentWord_of_form hS hs hK hform hS.contentWord },
    passRec_formsSound_off hS hs hF hc hK hdim PL⟩

/-- **The pass keeps the invariants between the stages and the sound forms**: the record is kept for an empty moved
stretch, and otherwise the place of the pass is as `PassSpot` says. -/
theorem passRec_stageInv (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hspot : r.passFz k ≠ [] → PassSpot r k) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) :
    StageInv K letters (r.passRec k) ∧ (r.passRec k).FormsSound K Kt := by
  by_cases h : r.passFz k = []
  · rw [passRec_of_eq r k h]; exact ⟨hS, hF⟩
  · exact passRec_stageInv_of_spot hS hF (hspot h) hK hdim PL M

/-- **The counts of the pass**: the same dart code, exponent, leaves, corner and readout leaves and roots of the
vertex trees; the program with three for each crossing grows by at most three for each node of the moved trees and
two; the expressions by two for each piece. -/
theorem passRec_counts_spec (hS : StageInv K letters r) (hspot : r.passFz k ≠ [] → PassSpot r k) :
    (r.passRec k).graph = r.graph ∧ (r.passRec k).q = r.q ∧ (r.passRec k).treeLeaves = r.treeLeaves ∧
      (r.passRec k).treeCorners = r.treeCorners ∧ (r.passRec k).treeReadouts = r.treeReadouts ∧
      (r.passRec k).vertexTrees.map Prod.fst = r.vertexTrees.map Prod.fst ∧
      (r.passRec k).programNodes + 3 * (r.passRec k).treeCrossings ≤ r.programNodes + 3 * r.treeCrossings +
        (3 * ((r.passFz k).map fun f => f.2.nodes).sum + 2) ∧
      (r.passRec k).exprNodes = r.exprNodes + 2 * (intervalPieces (r.passFz k)).length := by
  by_cases h : r.passFz k = []
  · rw [passRec_of_eq r k h, h]; simp [intervalPieces]
  · have hs := hspot h
    obtain ⟨h1, h2, h3, -, -⟩ := passRec_counts hS hs
    exact ⟨passRec_graph h, passRec_q h, h1, h2, h3, passRec_roots hs, passRec_potential_le hS hs,
      passRec_exprNodes hs⟩

end SymPlGH.Paper.Section14Record
