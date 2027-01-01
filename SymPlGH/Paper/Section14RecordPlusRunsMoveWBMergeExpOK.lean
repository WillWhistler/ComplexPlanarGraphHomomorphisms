module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeGather
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCovered
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageGMerge
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos

/-!
# The nodes after the merge have their expansions (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

After the merge (`Record.mergeOp`) the words of the program are listed old words, the record is well typed (the state
of the merge, `Record.mergeOp_gstate`) and covered by the catalogue (`Record.mergeOp_covered`): its nodes have their
expansions (`Record.expOK_mergeOp`). Its strings are nonempty words of the listed letters, so their spelled strings
are nonempty when every listed letter is spelled by a nonempty word (`Record.mergeOp_flatWord_pos`), and the gathering
maps have their runs at the record after the merge (`Record.gatherRunsAt_mergeOp`). The same holds after the merge with
the dead root closed, at a record keeping the invariants of the stages (`Record.expOK_mergeCloseRoot`,
`Record.gatherRunsAt_mergeCloseRoot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

section Merge

variable (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)

include hK hdim PL hrot M hbl in
/-- **The strings after the merge are nonempty words of the listed letters.** -/
theorem Record.mergeOp_onWord {r : Record} {i : ℕ} {vis : Bool} (hS : StageInv K letters r)
    (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    (∀ p < (r.mergeOp i vis ops).program.length,
      MagicBlocks.OnWord letters ((r.mergeOp i vis ops).program.word p)) ∧
    ∀ p < (r.mergeOp i vis ops).program.length, (r.mergeOp i vis ops).program.word p ≠ [] := by
  obtain ⟨g, -⟩ := Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hF hsh
  exact ⟨g.on, g.ne⟩

include hK hdim PL hrot M hbl in
/-- **The nodes after the merge have their expansions**: the words of the program are listed old words, the record
is well typed and covered by the catalogue. -/
theorem Record.expOK_mergeOp (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hCat : Cat.FlatRename) (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops) {r : Record} {i : ℕ}
    {vis : Bool} (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (hcov : r.Covered Cat K) : Record.ExpOK Cat K (r.mergeOp i vis ops) := by
  obtain ⟨g, -⟩ := Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hF hsh
  exact ⟨hWL _, hOW _, g.old.typed, Record.mergeOp_covered ops hCat hK hrc hgc hbl hS hsh hcov⟩

include hK hdim PL hrot M hbl in
/-- **The spelled strings after the merge are nonempty**, every listed letter being spelled by a nonempty word. -/
theorem Record.mergeOp_flatWord_pos (hLS : Cat.LettersSpelled letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    ∀ q < (r.mergeOp i vis ops).program.length,
      0 < ((Cat.plusProgram (r.mergeOp i vis ops).program).word
        (Cat.flatAddr (r.mergeOp i vis ops).program q)).length := by
  obtain ⟨hon, hne⟩ := Record.mergeOp_onWord hK hdim PL ops hrot M hbl hS hF hsh
  exact Record.flatWord_pos hLS hon hne

include hK hdim PL hrot M hbl in
/-- **The runs through the gathering maps after the merge**, when the catalogue tells the listed letters apart, its
transports keep the colour letters, no letter of a spelled word is a colour letter and every listed letter is spelled
by a nonempty word. -/
theorem Record.gatherRunsAt_mergeOp (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hcolW : ∀ x : Letter, ∀ a ∈ Cat.wl x, Cat.isColour a = false) (hLS : Cat.LettersSpelled letters)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename)
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (hcov : r.Covered Cat K) : Record.GatherRunsAt Cat K (r.mergeOp i vis ops) :=
  Record.gatherRunsAt_of hinj htr
    (Record.expOK_mergeOp hK hdim PL ops hrot M hbl hWL hOW hCat hrc hgc hS hF hsh hcov)
    (fun q hq _ => Record.mergeOp_flatWord_pos hK hdim PL ops hrot M hbl hLS hS hF hsh q hq) hcolW

end Merge

section CloseRoot

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The nodes after the merge with the dead root closed have their expansions**, at a record keeping the invariants
of the stages. -/
theorem Record.expOK_mergeCloseRoot (hK : K.DetachedLocal) (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename)
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hsh : MergeContentShape r i vis) (hcov : r.Covered Cat K)
    (hSR : StageInv K letters (r.mergeCloseRoot ops i vis)) :
    Record.ExpOK Cat K (r.mergeCloseRoot ops i vis) :=
  ⟨hWL _, hOW _, hSR.typed, Record.mergeCloseRoot_covered ops hCat hK hrc hgc hbl hS hsh hcov⟩

/-- **The runs through the gathering maps after the merge with the dead root closed**, at a record keeping the
invariants of the stages. -/
theorem Record.gatherRunsAt_mergeCloseRoot (hK : K.DetachedLocal)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hcolW : ∀ x : Letter, ∀ a ∈ Cat.wl x, Cat.isColour a = false) (hLS : Cat.LettersSpelled letters)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hCat : Cat.FlatRename)
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hsh : MergeContentShape r i vis) (hcov : r.Covered Cat K)
    (hSR : StageInv K letters (r.mergeCloseRoot ops i vis)) :
    Record.GatherRunsAt Cat K (r.mergeCloseRoot ops i vis) :=
  Record.gatherRunsAt_of hinj htr
    (Record.expOK_mergeCloseRoot ops hK hbl hWL hOW hCat hrc hgc hS hsh hcov hSR)
    (fun q hq _ => Record.flatWord_pos hLS hSR.programOn hSR.wordsNonempty q hq) hcolW

end CloseRoot

end SymPlGH.Paper.Section14Record
