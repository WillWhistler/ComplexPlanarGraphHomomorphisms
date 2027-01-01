module

public import SymPlGH.Paper.Section14RecordProgramVacAt
public import SymPlGH.Paper.Section14RecordProgramVacCross
public import SymPlGH.Paper.Section14RecordProgramMergeBase
public import SymPlGH.Paper.Section14RecordMoveWBTermVacOp

/-!
# The trees after the vacuum leaves the disk, by a machine (proof of Theorem 14.10, `The content`)

`vacTreesP` computes `Record.vacTrees` on every record of the shape of the run (`vacTreesP_run`): the fresh key is
the bound of the keys (`vacFreshKey_eq_keyBound`); the crossing above the corner of the deleted `Q` is read by
`crossAtProgram`; the program gets the nodes of the joined crossing (`vtNodesP`); the tree of the vertex of `φ i` gets the
joined crossing (`vacAtP`); the items of the old crossing are renamed (`vtRenameFaceP`), or the two items of the new
crossing are put in place (`vtInsertFaceP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run memP memP_run idxOfProgram idxOfProgram_run takeP takeP_run dropP dropP_run lookupDP lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run ltP
  ltP_run)

theorem Record.vacFreshKey_eq_keyBound (r : Record) : r.vacFreshKey = r.keyBound := by
  unfold Record.vacFreshKey Record.keyBound Record.usedKeys
  rw [List.map_flatMap]

/-! ## Items and faces -/

section Faces

variable {J : Type} {eJ : BitEncoding J}

/-- The items of a list with the old crossing `κ` renamed (`RItem.vacRename`). -/
def vtRenameP (κ κQ pQ : Program J ℕ eJ NB) (l : Program J (List RItem) eJ (listBitEncoding ritemBits)) :
    Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  mapWithProgram l (ifProgram (eqP (itKeyP (entProgram ritemBits)) (inProgram κ)) (ritemP (inProgram κQ) (itSideP (entProgram ritemBits)) (inProgram pQ))
    (entProgram ritemBits))

@[simp] theorem vtRenameP_run (κ κQ pQ : Program J ℕ eJ NB) (l : Program J (List RItem) eJ (listBitEncoding ritemBits))
    (j : J) : (vtRenameP κ κQ pQ l).run j = (l.run j).map (RItem.vacRename (κ.run j) (κQ.run j) (pQ.run j)) := by
  simp only [vtRenameP, mapWithProgram_run]
  apply List.map_congr_left
  intro it _
  simp only [ifProgram_run, eqP_run, itKeyP_run, entProgram_run, inProgram_run, ritemP_run, itSideP_run, RItem.vacRename]
  by_cases h : it.key = κ.run j <;> simp [h]

/-- A face with the old crossing renamed in its entries. -/
def vtRenameFaceP (κ κQ pQ : Program J ℕ eJ NB) (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) :
    Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits :=
  (faceDartsP f).fanout (Program.fanout (mapWithProgram (faceEntriesP f)
    (vtRenameP (inProgram κ) (inProgram κQ) (inProgram pQ) (entProgram (listBitEncoding ritemBits)))) (faceContentP f))

@[simp] theorem vtRenameFaceP_run (κ κQ pQ : Program J ℕ eJ NB)
    (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (j : J) :
    (vtRenameFaceP κ κQ pQ f).run j = ((f.run j).1,
      (f.run j).2.1.map (List.map (RItem.vacRename (κ.run j) (κQ.run j) (pQ.run j))), (f.run j).2.2) := by
  simp [vtRenameFaceP]

/-- An entry of a list of numbers, with a default given by a machine. -/
def getDDP (l : Program J (List ℕ) eJ LNB) (n d : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  ifProgram (ltP n (lengthProgram l)) (getDP n l 0) d

@[simp] theorem getDDP_run (l : Program J (List ℕ) eJ LNB) (n d : Program J ℕ eJ NB) (j : J) :
    (getDDP l n d).run j = (l.run j).getD (n.run j) (d.run j) := by
  simp only [getDDP, ifProgram_run, ltP_run, lengthProgram_run, getDP_run]
  by_cases h : n.run j < (l.run j).length
  · simp [h, List.getD_eq_getElem]
  · simp [h, List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

/-- The dart after `w` in a list of darts (`nextIn`). -/
def nextInP (l : Program J (List ℕ) eJ LNB) (w : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  getDDP l (natModProgram (addP (idxOfProgram w l) (natProgram 1)) (lengthProgram l)) w

@[simp] theorem nextInP_run (l : Program J (List ℕ) eJ LNB) (w : Program J ℕ eJ NB) (j : J) :
    (nextInP l w).run j = nextIn (l.run j) (w.run j) := by
  simp [nextInP, nextIn]

/-- The entry of a face at the dart `x` with an item appended. -/
def vtAppendAtP (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (x : Program J ℕ eJ NB)
    (it : Program J RItem eJ ritemBits) : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits :=
  (faceDartsP f).fanout (Program.fanout (mbModifyAtP (faceEntriesP f) (idxOfProgram x (faceDartsP f))
    (appP (projectFirst (listBitEncoding ritemBits) eJ) (singleProgram (inProgram it)))) (faceContentP f))

@[simp] theorem vtAppendAtP_run (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (x : Program J ℕ eJ NB)
    (it : Program J RItem eJ ritemBits) (j : J) :
    (vtAppendAtP f x it).run j = ((f.run j).1,
      (f.run j).2.1.modify ((f.run j).1.idxOf (x.run j)) (· ++ [it.run j]), (f.run j).2.2) := by
  simp [vtAppendAtP, mbModifyAtP_run]

/-- The entry of a face at the dart `x` with an item put after its first `n` items. -/
def vtPutAtP (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (x n : Program J ℕ eJ NB)
    (it : Program J RItem eJ ritemBits) : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits :=
  let e : Program (List RItem × J) (List RItem) _ (listBitEncoding ritemBits) := projectFirst _ eJ
  (faceDartsP f).fanout (Program.fanout (mbModifyAtP (faceEntriesP f) (idxOfProgram x (faceDartsP f))
    (appP (takeP (inProgram n) e) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (inProgram it) (dropP (inProgram n) e))))
    (faceContentP f))

@[simp] theorem vtPutAtP_run (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (x n : Program J ℕ eJ NB)
    (it : Program J RItem eJ ritemBits) (j : J) :
    (vtPutAtP f x n it).run j = ((f.run j).1,
      (f.run j).2.1.modify ((f.run j).1.idxOf (x.run j)) (fun l => l.take (n.run j) ++ it.run j :: l.drop (n.run j)),
      (f.run j).2.2) := by
  simp [vtPutAtP, mbModifyAtP_run]

/-- **The two items of a new crossing put in place in a face** (`vacInsert`). -/
def vtInsertFaceP (r : Program J Record eJ recordData) (phi beyond κQ pQ : Program J ℕ eJ NB)
    (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits :=
  let f₁ := ifProgram (memP phi (faceDartsP f)) (vtAppendAtP f phi (ritemP κQ (constant _ _ (some false)) pQ)) f
  let nx := nextInP (faceDartsP f₁) beyond
  ifProgram (memP beyond (faceDartsP f₁))
    (vtPutAtP f₁ nx (lengthProgram (mbStretchItemsP r (RP (graphP r) nx))) (ritemP κQ (constant _ _ (some true)) pQ)) f₁

theorem vtInsertFaceP_run (r : Program J Record eJ recordData) (phi beyond κQ pQ : Program J ℕ eJ NB)
    (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (j : J) (i₀ : ℕ)
    (hphi : phi.run j = (r.run j).graph.vacPhi i₀) (hb : beyond.run j = (r.run j).graph.vacBeyond i₀) :
    (vtInsertFaceP r phi beyond κQ pQ f).run j = vacInsert (r.run j) i₀ (κQ.run j) (pQ.run j) (f.run j) := by
  unfold vacInsert
  simp only [vtInsertFaceP, ifProgram_run, memP_run, faceDartsP_run, hphi, hb]
  by_cases h1 : (r.run j).graph.vacPhi i₀ ∈ (f.run j).1
  · simp only [h1, decide_true, ite_true, vtAppendAtP_run, ritemP_run, constant_run]
    by_cases h2 : (r.run j).graph.vacBeyond i₀ ∈ (f.run j).1
    · simp [h2, vtPutAtP_run, nextInP_run, hb, ifProgram_run, memP_run, h1, hphi]
    · simp [h2, hphi]
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
    by_cases h2 : (r.run j).graph.vacBeyond i₀ ∈ (f.run j).1
    · simp [h2, vtPutAtP_run, nextInP_run, hb, ifProgram_run, memP_run, h1, hphi]
    · simp [h2]

end Faces

/-! ## The record -/

section Record

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)
  (M : Program I (ℕ × Bool) eI (prodBitEncoding NB BB))

/-- The tree of the vertex of `φ i` (`Record.wbTreeAt`). -/
def vtTreeP : Program I RTree eI rtreeBits :=
  lookupDP (FP (graphP r) i) (vertexTreesP r) (constant _ rtreeBits (.corner 0))

/-- The crossing above the corner of the deleted `Q` (`Record.vacCross`). -/
def vtCrossP : Program I (Option (ℕ × ℕ × Bool)) eI (optionBitEncoding chainEntryBits) :=
  crossAtProgram.comp ((vtTreeP r i).fanout (mbCnameP r (mgKbP r i)))

/-- The node of the joined crossing (`vacNode`). -/
def vtNodeP (n : Program I ℕ eI NB) (cr : Program I (Option (ℕ × ℕ × Bool)) eI (optionBitEncoding chainEntryBits)) :
    Program I ℕ eI NB :=
  let inv := (projectSecond NB BB).comp ((projectSecond NB _).comp ((optionGetD chainEntryBits (0, 0, false)).comp cr))
  ifProgram ((optionIsSome _).comp cr) (ifProgram inv (addP n (natProgram 2)) (addP n (natProgram 1))) n

@[simp] theorem vtNodeP_run (n : Program I ℕ eI NB)
    (cr : Program I (Option (ℕ × ℕ × Bool)) eI (optionBitEncoding chainEntryBits)) (j : I) :
    (vtNodeP n cr).run j = vacNode (n.run j) (cr.run j) := by
  simp only [vtNodeP, ifProgram_run, Program.comp_run, optionIsSome_run, projectSecond_run, optionGetD_run, addP_run,
    natProgram_run]
  rcases cr.run j with _ | ⟨a, b, c⟩
  · rfl
  · cases c <;> rfl

/-- The nodes of the joined crossing (`vacNodes`). -/
def vtNodesP (n : Program I ℕ eI NB) (cr : Program I (Option (ℕ × ℕ × Bool)) eI (optionBitEncoding chainEntryBits)) :
    Program I (List (WordNode ℕ ℕ)) eI (listBitEncoding wordNodeBits) :=
  let x := (optionGetD chainEntryBits (0, 0, false)).comp cr
  let p := (projectFirst NB BB).comp ((projectSecond NB _).comp x)
  let inv := (projectSecond NB BB).comp ((projectSecond NB _).comp x)
  let L := letterNodeP M
  ifProgram ((optionIsSome _).comp cr)
    (ifProgram inv (SymPlGH.Evaluation.Odd.Record.EvenProg.consP L (SymPlGH.Evaluation.Odd.Record.EvenProg.consP
        (dualNodeP p) (singleProgram (catNodeP n (addP n (natProgram 1))))))
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP L (singleProgram (catNodeP n p))))
    (singleProgram L)

@[simp] theorem vtNodesP_run (n : Program I ℕ eI NB)
    (cr : Program I (Option (ℕ × ℕ × Bool)) eI (optionBitEncoding chainEntryBits)) (j : I) :
    (vtNodesP M n cr).run j = vacNodes (n.run j) (M.run j) (cr.run j) := by
  simp only [vtNodesP, ifProgram_run, Program.comp_run, optionIsSome_run, projectSecond_run, projectFirst_run,
    optionGetD_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, singleProgram_run, letterNodeP_run, dualNodeP_run,
    catNodeP_run, addP_run, natProgram_run]
  rcases cr.run j with _ | ⟨a, b, c⟩
  · rfl
  · cases c <;> rfl


theorem vtTreeP_run (j : I) : (vtTreeP r i).run j = (r.run j).wbTreeAt ((r.run j).graph.vacPhi (i.run j)) := by
  simp only [vtTreeP, lookupDP_run, FP_run, graphP_run, vertexTreesP_run, constant_run, Record.wbTreeAt,
    lookup_eq_find?]
  rfl

theorem vtCrossP_run (j : I) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (vtCrossP r i).run j = (r.run j).vacCross (i.run j) := by
  simp only [vtCrossP, Program.comp_run, Program.fanout_run, crossAtProgram_run, vtTreeP_run, mbCnameP_run,
    mgKbP_run r i j hj, Record.vacCross, Record.vacCorner]
  rfl

/-- **The trees, the program and the readings after the vacuum left the disk** (`Record.vacTrees`). -/
def vacTreesP : Program I Record eI recordData :=
  let cr := vtCrossP r i
  let κQ := keyBoundP r
  let pQ := vtNodeP (lengthProgram (programP r)) cr
  let k := mbCnameP r (mgKbP r i)
  let phi := FP (graphP r) i
  let beyond := RP (graphP r) (lpreP r (mgKbP r i))
  let κ := (projectFirst NB _).comp ((optionGetD chainEntryBits (0, 0, false)).comp cr)
  let w : Program ((ℕ × RTree) × I) (ℕ × RTree) (prodBitEncoding vtreeBits eI) vtreeBits := entProgram _
  let w1 := (projectFirst NB rtreeBits).comp w
  let w2 := (projectSecond NB rtreeBits).comp w
  recordP (graphP r)
    (mapWithProgram (vertexTreesP r) (ifProgram (eqP w1 (inProgram phi))
      (w1.fanout (vacAtP.comp (w2.fanout ((inProgram k).fanout ((inProgram κQ).fanout (inProgram pQ)))))) w))
    (stretchesP r)
    (ifProgram ((optionIsSome _).comp cr)
      (mapWithProgram (facesP r) (vtRenameFaceP (inProgram κ) (inProgram κQ) (inProgram pQ) (entProgram faceBits)))
      (mapWithProgram (facesP r) (vtInsertFaceP (inProgram r) (inProgram phi) (inProgram beyond) (inProgram κQ) (inProgram pQ) (entProgram faceBits))))
    (appP (programP r) (vtNodesP M (lengthProgram (programP r)) cr)) (exprsP r) (formsP r) (qP r)

theorem vacTreesP_run (j : I) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (vacTreesP r i M).run j = (r.run j).vacTrees (i.run j) (M.run j) := by
  have hc := vtCrossP_run r i j hj
  have hk : (keyBoundP r).run j = (r.run j).vacFreshKey := by rw [keyBoundP_run, Record.vacFreshKey_eq_keyBound]
  unfold Record.vacTrees
  simp only [vacTreesP, recordP_run, graphP_run, stretchesP_run, exprsP_run, formsP_run, qProgram_run, appP_run,
    programP_run, vtNodesP_run, lengthProgram_run, hc]
  congr 1
  · simp only [mapWithProgram_run, vertexTreesP_run]
    apply List.map_congr_left; intro v _
    simp only [ifProgram_run, eqP_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, FP_run,
      graphP_run, Program.fanout_run, vacAtP_run, mbCnameP_run, mgKbP_run r i j hj, hk, vtNodeP_run, lengthProgram_run,
      programP_run, hc]
    by_cases hv : v.1 = (r.run j).graph.F (i.run j)
    · simp [hv, DartCode.vacPhi, Record.vacCorner, DartCode.vacKb, DartCode.mgKb]
    · simp [hv, DartCode.vacPhi]
  · simp only [ifProgram_run, Program.comp_run, optionIsSome_run, hc]
    rcases e : (r.run j).vacCross (i.run j) with _ | ⟨κ₀, p₀, b₀⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, mapWithProgram_run, facesP_run]
      apply List.map_congr_left; intro f _
      rw [vtInsertFaceP_run (inProgram r) (inProgram (FP (graphP r) i)) (inProgram (RP (graphP r) (lpreP r (mgKbP r i)))) _ _
        (entProgram faceBits) (f, j) (i.run j) (by simp [DartCode.vacPhi])
        (by simp only [inProgram_run, RP_run, graphP_run, lpreP_run r _ j hj, mgKbP_run r i j hj, DartCode.vacBeyond,
          DartCode.vacKb, DartCode.mgKb]; rfl)]
      simp only [inProgram_run, entProgram_run, hk, vtNodeP_run, lengthProgram_run, programP_run, hc, e]
    · simp only [Option.isSome_some, ite_true, mapWithProgram_run, facesP_run]
      apply List.map_congr_left; intro f _
      simp only [vtRenameFaceP_run, inProgram_run, entProgram_run, Program.comp_run, projectFirst_run, optionGetD_run, hc, e,
        Option.getD_some, hk, vtNodeP_run, lengthProgram_run, programP_run]

end Record

end SymPlGH.Paper.Section14Record
