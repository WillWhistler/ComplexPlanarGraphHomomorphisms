module

public import SymPlGH.Paper.Section14RecordProgramMergeBase
public import SymPlGH.Paper.Section14RecordProgramShadedJuxt
public import SymPlGH.Paper.Section14RecordProgramShadedFaceSteps
public import SymPlGH.Paper.Section14RecordProgramPushAll
public import SymPlGH.Paper.Section14RecordProgramOpsM2Rot
public import SymPlGH.Paper.Section14RecordMoveShadedFacesPreValue

/-!
# The content of the merged face by machines (proof of Theorem 14.10, `The diagram`)

The rotation of a content by the letters of a list of items in one rotation (`rotByP`), the juxtaposition of two
contents (the juxtaposition of the shaded bigon, `mgJuxt_eq_sbJuxt`) and the closing (`mgClose_eq_sbClose`), and the
five steps of the content of the merged face (`mgContentP`); with the record after the merge (`mergeOpP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run revProgram revProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  notP notP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem mgJuxt_eq_sbJuxt (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fB fD : ℕ) :
    r.mgJuxt ops fB fD = r.sbJuxt ops fB fD := rfl

theorem mgClose_eq_sbClose (r : Record) (fi pos p : ℕ) (inv : Bool) : r.mgClose fi pos p inv = r.sbClose fi pos p inv :=
  rfl

theorem itemPair_eq_wlpItemPair (r : Record) (it : RItem) : r.itemPair it = r.wlpItemPair it := rfl

section Machines

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {J : Type} {eJ : BitEncoding J}

/-- The letters of the strings of a list of items with passages. -/
def pairsLenP (ws : Program J WordProgram eJ programBits) (l : Program J (List (ℕ × Bool)) eJ piecesBits) :
    Program J ℕ eJ NB :=
  naturalListSum.comp (mapWithProgram l (getDP ((projectFirst NB BB).comp (entProgram _))
    (inProgram (SymPlGH.Record.Direct.CoreProg.wordLensProgram.comp ws)) 0))

theorem pairsLenP_run (ws : Program J WordProgram eJ programBits) (l : Program J (List (ℕ × Bool)) eJ piecesBits)
    (j : J) : (pairsLenP ws l).run j = (itemsString (ws.run j) (l.run j)).length := by
  have e : ∀ l : List (ℕ × Bool), (itemsString (ws.run j) l).length =
      ((l.map (·.1)).map fun p => ((ws.run j).word p).length).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [itemsString, length_crossWord] at ih ⊢; rw [ih]
  rw [e]
  simp [pairsLenP, Program.comp_run, SymPlGH.Record.Direct.CoreProg.wordLensProgram_run, word_length, Function.comp_def]

/-- **The content of the face `fi` rotated by the letters of the items `l`** (`Record.rotBy`). -/
def rotByP (r : Program J Record eJ recordData) (fi : Program J ℕ eJ NB) (l : Program J (List (ℕ × Bool)) eJ piecesBits) :
    Program J Record eJ recordData :=
  let pa := pushAllP (programP r) (mapWithProgram (revProgram l) (((projectFirst NB BB).comp (entProgram _)).fanout
    (notP ((projectSecond NB BB).comp (entProgram _)))))
  ifProgram ((optionIsSome NB).comp ((projectFirst (optionBitEncoding NB) programBits).comp pa))
    (M.rot.rotFaceP (withProgramP r ((projectSecond (optionBitEncoding NB) programBits).comp pa)) fi
      ((optionGetD NB 0).comp ((projectFirst (optionBitEncoding NB) programBits).comp pa)) (pairsLenP (programP r) l))
    r

theorem rotByP_run (r : Program J Record eJ recordData) (fi : Program J ℕ eJ NB)
    (l : Program J (List (ℕ × Bool)) eJ piecesBits) (j : J) :
    (rotByP M r fi l).run j = (r.run j).rotBy ops (fi.run j) (l.run j) := by
  unfold Record.rotBy Record.dualPairs
  have hpa : (pushAllP (programP r) (mapWithProgram (revProgram l) (((projectFirst NB BB).comp (entProgram _)).fanout
      (notP ((projectSecond NB BB).comp (entProgram _)))))).run j =
      pushAll (r.run j).program (((l.run j).map fun x => (x.1, !x.2)).reverse) := by
    rw [pushAllP_run]; simp [List.map_reverse]
  simp only [rotByP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, hpa]
  rcases h : pushAll (r.run j).program (((l.run j).map fun x => (x.1, !x.2)).reverse) with ⟨_ | p, ws⟩
  · simp [h]
  · simp only [h, Option.isSome_some, if_true]
    rw [RotMachines.rotFaceP_run]
    simp only [withProgramP_run, Program.comp_run, Function.comp_apply, projectSecond_run, hpa, h,
      optionGetD_run, projectFirst_run, Option.getD_some, pairsLenP_run, programP_run]
    have h' : pushAll (r.run j).program ((l.run j).reverse.map fun x => (x.1, !x.2)) = (some p, ws) := by
      rw [List.map_reverse]; exact h
    simp only [h', Option.isSome_some, ite_true]

end Machines

section Parts

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)
  (vis : Program I Bool eI BB)

/-- The root crossing of the visit (`Record.mgRoot`). -/
def mgRootP : Program I (Option (ℕ × ℕ × Bool)) eI (optionBitEncoding chainEntryBits) :=
  ifProgram vis (rootCrossP (mgTreeXP r i)) (constant _ _ none)

@[simp] theorem mgRootP_run (j : I) : (mgRootP r i vis).run j = (r.run j).mgRoot (i.run j) (vis.run j) := by
  unfold Record.mgRoot
  simp only [mgRootP, ifProgram_run, rootCrossP_run, mgTreeXP_run, constant_run]

/-- The face beyond and the disk. -/
def mgFBP : Program I (List ℕ × List (List RItem) × ℕ) eI faceBits := getDP (faceIdxP r (mgKzP r i)) (facesP r) ([], [], 0)
def mgFDP : Program I (List ℕ × List (List RItem) × ℕ) eI faceBits := getDP (faceIdxP r i) (facesP r) ([], [], 0)
/-- The place of the dart of `P` and its entry. -/
def mgJP : Program I ℕ eI NB := SymPlGH.Record.Direct.CoreProg.idxOfProgram (mgKzP r i) (faceDartsP (mgFBP r i))
def mgEntryP : Program I (List RItem) eI (listBitEncoding ritemBits) := getDP (mgJP r i) (faceEntriesP (mgFBP r i)) []
def mgN₀P : Program I ℕ eI NB := lengthProgram (mbStretchItemsP r (RP (graphP r) (mgKzP r i)))
/-- The key of the crossing of `P` and whether there is one. -/
def mgPKeyP : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  pKeyP ((optionIsSome _).comp (mgRootP r i vis)) (mbCnameP r (mgKzP r i)) (mgTreeXP r i)
def mgHasPP : Program I Bool eI BB := (optionIsSome NB).comp (mgPKeyP r i vis)
def mgOneP : Program I ℕ eI NB := ifProgram (mgHasPP r i vis) (natProgram 1) (natProgram 0)
/-- The parts `U`, `S`, `V` of the reading beyond. -/
def mgUP : Program I (List RItem) eI (listBitEncoding ritemBits) :=
  appP (SymPlGH.Record.Direct.CoreProg.flattenProgram (revProgram (SymPlGH.Record.Direct.CoreProg.dropP
      (addP (mgJP r i) (natProgram 1)) (faceEntriesP (mgFBP r i)))))
    (SymPlGH.Record.Direct.CoreProg.takeP (mgN₀P r i) (mgEntryP r i))
def mgSP : Program I (List RItem) eI (listBitEncoding ritemBits) :=
  SymPlGH.Record.Direct.CoreProg.takeP (mgOneP r i vis)
    (SymPlGH.Record.Direct.CoreProg.dropP (mgN₀P r i) (mgEntryP r i))
def mgVP : Program I (List RItem) eI (listBitEncoding ritemBits) :=
  appP (SymPlGH.Record.Direct.CoreProg.dropP (mgOneP r i vis)
      (SymPlGH.Record.Direct.CoreProg.dropP (mgN₀P r i) (mgEntryP r i)))
    (SymPlGH.Record.Direct.CoreProg.flattenProgram (revProgram (SymPlGH.Record.Direct.CoreProg.takeP (mgJP r i)
      (faceEntriesP (mgFBP r i)))))

/-- The items of the disk before the near side of the crossing of `P`. -/
def mgDiskPreP : Program I (List RItem) eI (listBitEncoding ritemBits) :=
  let rd := SymPlGH.Record.Direct.CoreProg.flattenProgram (revProgram (faceEntriesP (mgFDP r i)))
  let κ := (optionGetD NB 0).comp (mgPKeyP r i vis)
  ifProgram (mgHasPP r i vis)
    (SymPlGH.Record.Direct.CoreProg.takeP (SymPlGH.Record.Direct.CoreProg.idxOfProgram (natProgram 1)
      (mapWithProgram rd (ifProgram (SymPlGH.Record.Direct.CoreProg.eqP (itKeyP (entProgram ritemBits)) (inProgram κ)) (natProgram 1) (natProgram 0))))
      rd)
    (constant _ _ [])

/-- The items with their passages. -/
def mgPairsP (l : Program I (List RItem) eI (listBitEncoding ritemBits)) : Program I (List (ℕ × Bool)) eI piecesBits :=
  mapWithProgram l (itemPairP (inProgram r) (entProgram ritemBits))

@[simp] theorem mgPairsP_run (l : Program I (List RItem) eI (listBitEncoding ritemBits)) (j : I) :
    (mgPairsP r l).run j = (l.run j).map (r.run j).itemPair := by
  simp [mgPairsP, itemPairP_run, itemPair_eq_wlpItemPair]

end Parts

theorem mcTakeWhile_eq_take {α : Type} (p : α → Bool) : ∀ l : List α, l.takeWhile p = l.take (l.findIdx fun a => !p a)
  | [] => rfl
  | a :: l => by
    by_cases h : p a <;> simp [List.takeWhile_cons, List.findIdx_cons, h, mcTakeWhile_eq_take p l]

section PartsRun

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)
  (vis : Program I Bool eI BB) (j : I) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1)

include h

theorem mgFBP_run : (mgFBP r i).run j = (r.run j).mgFB (i.run j) := by
  simp [mgFBP, Record.mgFB, mgKzP_run r i j h]
theorem mgFDP_run : (mgFDP r i).run j = (r.run j).mgFD (i.run j) := by
  simp [mgFDP, Record.mgFD]
theorem mgJP_run : (mgJP r i).run j = (r.run j).mgJ (i.run j) := by
  simp [mgJP, Record.mgJ, mgFBP_run r i j h, mgKzP_run r i j h]
theorem mgEntryP_run : (mgEntryP r i).run j = (r.run j).mgEntry (i.run j) := by
  simp [mgEntryP, Record.mgEntry, mgJP_run r i j h, mgFBP_run r i j h]
theorem mgN₀P_run : (mgN₀P r i).run j = (r.run j).mgN₀ (i.run j) := by
  simp [mgN₀P, Record.mgN₀, mgKzP_run r i j h]
theorem mgPKeyP_run : (mgPKeyP r i vis).run j = (r.run j).mgPKey (i.run j) (vis.run j) := by
  simp [mgPKeyP, Record.mgPKey, pKeyP_run, mgKzP_run r i j h, Record.mgKzN]
theorem mgHasPP_run : (mgHasPP r i vis).run j = (r.run j).mgHasP (i.run j) (vis.run j) := by
  simp [mgHasPP, Record.mgHasP, mgPKeyP_run r i vis j h]
theorem mgUP_run : (mgUP r i).run j = (r.run j).mgU (i.run j) := by
  simp [mgUP, Record.mgU, mgJP_run r i j h, mgFBP_run r i j h, mgN₀P_run r i j h, mgEntryP_run r i j h,
    List.flatten_reverse]
theorem mgSP_run : (mgSP r i vis).run j = (r.run j).mgS (i.run j) (vis.run j) := by
  simp only [mgSP, mgOneP, Record.mgS, SymPlGH.Record.Direct.CoreProg.takeP_run,
    SymPlGH.Record.Direct.CoreProg.dropP_run, ifProgram_run, mgHasPP_run r i vis j h, natProgram_run, mgN₀P_run r i j h,
    mgEntryP_run r i j h]
theorem mgVP_run : (mgVP r i vis).run j = (r.run j).mgV (i.run j) (vis.run j) := by
  simp only [mgVP, mgOneP, Record.mgV, appP_run, SymPlGH.Record.Direct.CoreProg.takeP_run,
    SymPlGH.Record.Direct.CoreProg.dropP_run, ifProgram_run, mgHasPP_run r i vis j h, natProgram_run, mgN₀P_run r i j h,
    mgEntryP_run r i j h, SymPlGH.Record.Direct.CoreProg.flattenProgram_run, revProgram_run, faceEntriesP_run,
    mgFBP_run r i j h, mgJP_run r i j h]

theorem mgDiskPreP_run : (mgDiskPreP r i vis).run j = (r.run j).mgDiskPre (i.run j) (vis.run j) := by
  unfold Record.mgDiskPre
  simp only [mgDiskPreP, ifProgram_run, mgHasPP_run r i vis j h, Record.mgHasP]
  rcases e : (r.run j).mgPKey (i.run j) (vis.run j) with _ | κ
  · simp
  · simp only [Option.isSome_some, if_true]
    rw [mcTakeWhile_eq_take, findIdx_eq_idxOf_ones]
    simp [mgPKeyP_run r i vis j h, e, mgFDP_run r i j h, Record.faceReading, itKeyP_run]

end PartsRun

/-! ## The content of the merged face -/

section Content

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)
  (vis : Program I Bool eI BB)

/-- The first two steps: the rotations of the face beyond and of the disk. -/
def mgR₂P : Program I Record eI recordData :=
  rotByP M (rotByP M r (faceIdxP r (mgKzP r i)) (mgPairsP r (appP (mgUP r i) (mgSP r i vis)))) (faceIdxP r i)
    (mgPairsP r (mgDiskPreP r i vis))

/-- The third and fourth steps: the juxtaposition, then the closing of `S` when it is one item. -/
def mgR₄P : Program I Record eI recordData :=
  let r₃ := sbJuxtP M (mgR₂P M r i vis) (faceIdxP r (mgKzP r i)) (faceIdxP r i)
  let it := getDP (natProgram 0) (mgSP r i vis) ⟨0, none, 0⟩
  ifProgram (isNatProgram (lengthProgram (mgSP r i vis)) 1)
    (closeStepFP.comp (r₃.fanout ((faceIdxP r (mgKzP r i)).fanout
      ((pairsLenP (programP r) (mgPairsP r (appP (mgVP r i vis) (mgUP r i)))).fanout ((itNodeP it).fanout
        ((projectSecond NB BB).comp (itemPairP r (ritemP (itKeyP it) (constant _ _ (some true)) (itNodeP it)))))))))
    r₃

/-- **The content of the merged face** (`Record.mgContent`). -/
def mgContentP : Program I Record eI recordData :=
  rotByP M (mgR₄P M r i vis) (faceIdxP r (mgKzP r i)) (mgPairsP r (mgVP r i vis))

/-- **The record after the merge** (`Record.mergeOp`). -/
def mergeOpP : Program I Record eI recordData := mgBaseP (mgContentP M r i vis) i (mgRootP r i vis)

end Content

/-! ## The run of the content -/

theorem rotFace_graph' (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi p k : ℕ) :
    (r.rotFace ops fi p k).graph = r.graph := by
  unfold Record.rotFace; split <;> simp [Record.setForm, Record.setContent, Record.pushExprs_eq]

theorem rotBy_graph (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi : ℕ) (l : List (ℕ × Bool)) :
    (r.rotBy ops fi l).graph = r.graph := by
  unfold Record.rotBy; split
  · rw [rotFace_graph']
  · rfl

theorem sbJuxt_graph' (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fB fD : ℕ) :
    (r.sbJuxt ops fB fD).graph = r.graph := by
  unfold Record.sbJuxt; split <;> simp [Record.pushExprs_eq]

theorem sbClose_graph' (r : Record) (fi pos p : ℕ) (dual : Bool) : (r.sbClose fi pos p dual).graph = r.graph := by
  unfold Record.sbClose; cases dual <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split <;>
    simp [Record.setForm, Record.setContent, Record.pushExprs_eq]

theorem mgContent_graph (ops : KitFormOps K Kt letters bank Gen) (r : Record) (i : ℕ) (vis : Bool) :
    (r.mgContent i vis ops).graph = r.graph := by
  unfold Record.mgContent
  simp only [rotBy_graph]
  split
  · rw [mgClose_eq_sbClose, sbClose_graph', mgJuxt_eq_sbJuxt, sbJuxt_graph', rotBy_graph, rotBy_graph]
  · rw [mgJuxt_eq_sbJuxt, sbJuxt_graph', rotBy_graph, rotBy_graph]

section ContentRun

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)
  (vis : Program I Bool eI BB) (j : I) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1)

include h

theorem mgContentP_run : (mgContentP M r i vis).run j = (r.run j).mgContent (i.run j) (vis.run j) ops := by
  unfold Record.mgContent
  simp only [mgContentP, rotByP_run, mgPairsP_run, mgVP_run r i vis j h, faceIdxP_run, mgKzP_run r i j h]
  congr 1
  simp only [mgR₄P, ifProgram_run, isNatProgram_run, lengthProgram_run, mgSP_run r i vis j h, mgR₂P, sbJuxtP_run, rotByP_run,
    mgPairsP_run, appP_run, mgUP_run r i j h, mgDiskPreP_run r i vis j h, faceIdxP_run, mgKzP_run r i j h,
    ← mgJuxt_eq_sbJuxt]
  rcases e : (r.run j).mgS (i.run j) (vis.run j) with _ | ⟨it, _ | ⟨it', rest⟩⟩
  · simp
  · simp only [List.length_singleton, decide_true, if_true, Program.comp_run, Function.comp_apply,
      Program.fanout_run, closeStepFP_run, sbJuxtP_run, rotByP_run, mgPairsP_run, appP_run, mgUP_run r i j h,
      mgSP_run r i vis j h, e, mgDiskPreP_run r i vis j h, faceIdxP_run, mgKzP_run r i j h, pairsLenP_run,
      programP_run, mgVP_run r i vis j h, itNodeP_run, getDP_run, natProgram_run, projectSecond_run, itemPairP_run,
      ritemP_run, itKeyP_run, constant_run, ← mgJuxt_eq_sbJuxt, ← mgClose_eq_sbClose, List.getD_cons_zero]
    rfl
  · simp

theorem mergeOpP_run : (mergeOpP M r i vis).run j = (r.run j).mergeOp (i.run j) (vis.run j) ops := by
  unfold Record.mergeOp
  have hs : ((mgContentP M r i vis).run j).graph.count ≤ ((mgContentP M r i vis).run j).graph.left.length + 1 := by
    rw [mgContentP_run M r i vis j h, mgContent_graph]; exact h
  rw [mergeOpP, mgBaseP_run _ _ _ j hs, mgContentP_run M r i vis j h, mgRootP_run]

end ContentRun

end SymPlGH.Paper.Section14Record
