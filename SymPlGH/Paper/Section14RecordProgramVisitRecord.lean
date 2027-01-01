module

public import SymPlGH.Paper.Section14RecordProgramVisitSteps

/-!
# The host visit by a machine (proof of Theorem 14.10, `The diagram`)

The elementary steps of the contents of all faces (`visitStepsP`) folded over the record the contents start from give
the record after the visit (`visitRecordP_run`); with the data of the visit read from the record
(`wbVisitMachines`) and the test of the stack, the host visit on records (`Record.visitRec`) is computed on every
record of the shape of the run (`visitRecP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram
  flatMapWithProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run)

section Builders

variable {J : Type} {eJ : BitEncoding J}

/-- The step rotating the content of the face `fi` by the item `it`. -/
def rotSP (fi : Program J ℕ eJ NB) (it : Program J Item eJ itemBits) : Program J VStep eJ vStepBits :=
  (constant _ BB false).fanout ((fi.fanout it).fanout (constant _ _ (0, 0, 0)))
/-- The step placing the cup of `P` in the content of the face `fi` at the letter `pos`. -/
def cupSP (P fi pos : Program J ℕ eJ NB) : Program J VStep eJ vStepBits :=
  (constant _ BB true).fanout ((constant _ faceItemBits (0, .node 0 false)).fanout (P.fanout (fi.fanout pos)))

@[simp] theorem rotSP_run (fi : Program J ℕ eJ NB) (it : Program J Item eJ itemBits) (j : J) :
    (rotSP fi it).run j = vRotS (fi.run j) (it.run j) := rfl
@[simp] theorem cupSP_run (P fi pos : Program J ℕ eJ NB) (j : J) :
    (cupSP P fi pos).run j = vCupS (P.run j) (fi.run j) (pos.run j) := rfl

end Builders

namespace VisitMachines

variable {J : Type} {eJ : BitEncoding J} {r : Program J Record eJ recordData} {V : J → WBVisitKeys}
  (W : VisitMachines r V)

/-- **The elementary steps of the content of the face `fi`** (`WBVisitKeys.contentSteps`). -/
def contentStepsP (fi : Program J ℕ eJ NB) : Program J (List VStep) eJ (listBitEncoding vStepBits) :=
  let f := getDP fi (facesP r) ([], [], 0)
  let C := W.faceCupsP f
  let O := faceReadingP f
  let N := faceReadingP (W.faceAfterP f)
  appP (appP (mapWithProgram (takeP (W.shiftP C O N) O) (rotSP (inProgram fi) (itemOfP (inProgram r) (entProgram ritemBits))))
      (mapWithProgram (cupPositionsP r C (startReadingP C N)) (cupSP (inProgram W.PQ) (inProgram fi) (entProgram NB))))
    (ifProgram (wrapsP C N) (singleProgram (rotSP fi (slNodeItemP (W.PQ.fanout (constant _ BB false))))) (constant _ _ []))

theorem contentStepsP_run (fi : Program J ℕ eJ NB) (j : J)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.contentStepsP fi).run j = (V j).contentSteps (r.run j) (fi.run j) := by
  unfold WBVisitKeys.contentSteps
  simp only [contentStepsP, appP_run, mapWithProgram_run, takeP_run, W.shiftP_run _ _ _ j hj, W.faceCupsP_run _ j hj,
    faceReadingP_run, W.faceAfterP_run _ j hj, getDP_run, facesP_run, cupPositionsP_run, startReadingP_run,
    ifProgram_run, wrapsP_run, singleProgram_run, rotSP_run, slNodeItemP_run, Program.fanout_run, W.PQ_run, constant_run,
    List.map_map]
  congr 2
  · apply List.map_congr_left
    intro it _
    simp [itemOfP_run]
  · apply List.map_congr_left
    intro p _
    simp [W.PQ_run]

/-- **The elementary steps of the contents of all faces.** -/
def visitStepsP : Program J (List VStep) eJ (listBitEncoding vStepBits) :=
  flatMapWithProgram (indicesP (facesP r)) ((W.liftV (A := ℕ) (eA := NB)).contentStepsP (entProgram NB))

theorem visitStepsP_run (j : J) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    W.visitStepsP.run j = (List.range (r.run j).faces.length).flatMap ((V j).contentSteps (r.run j)) := by
  simp only [visitStepsP, flatMapWithProgram_run, indicesP_run, facesP_run]
  apply List.flatMap_congr
  intro fi _
  exact (W.liftV (A := ℕ) (eA := NB)).contentStepsP_run (entProgram NB) (fi, j) hj

/-- **The record after the visit** (`WBVisitKeys.visitRecord`), by a machine. -/
def visitRecordP {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt letters bank Gen} (M : RotMachines ops) (Wb : ℕ) : Program J Record eJ recordData :=
  (M.vStepsFoldP Wb).comp (W.visitStartP.fanout W.visitStepsP)

theorem visitRecordP_run {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} (M : RotMachines ops) {Wb : ℕ}
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) (j : J)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.visitRecordP M Wb).run j = (V j).visitRecord (r.run j) ops := by
  rw [WBVisitKeys.visitRecord_eq_foldl]
  simp only [visitRecordP, Program.comp_run, Program.fanout_run, M.vStepsFoldP_run hW hR, W.visitStartP_run j hj,
    W.visitStepsP_run j hj]
  rfl

end VisitMachines

/-! ## The data of the visit read from the record -/

section Visit

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)

/-- **The machines of the data of the visit at the dart `i`** (`Record.wbVisitKeys`). -/
def wbVisitMachines : VisitMachines r (fun j => (r.run j).wbVisitKeys (i.run j)) where
  host := hostP r i
  kb := mgKbP r i
  kQ := (projectFirst NB (prodBitEncoding NB NB)).comp ((projectSecond NB _).comp (visitKeysP r i))
  PQ := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (visitKeysP r i)))
  b := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (visitKeysP r i)))
  host_run j hj := hostP_run r i j hj _ (by rw [wbVisitKeys_eq]; split_ifs <;> rfl)
  kb_run j hj := by
    rw [mgKbP_run r i j hj]
    unfold WBVisitKeys.kb DartCode.mgKb
    rw [wbVisitKeys_eq]; split_ifs <;> rfl
  kQ_run j := by
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, visitKeysP_run, WBVisitKeys.tuple]
  PQ_run j := by
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, visitKeysP_run, WBVisitKeys.tuple]
  b_run j := by
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, visitKeysP_run, WBVisitKeys.tuple]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The host visit on records** (`Record.visitRec`), by a machine. -/
def visitRecP {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
    (M : RotMachines ops) (Wb : ℕ) : Program I Record eI recordData :=
  ifProgram (hasQP r i) ((wbVisitMachines r i).visitRecordP M Wb) r

theorem visitRecP_run {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
    (M : RotMachines ops) {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (j : I) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (visitRecP r i M Wb).run j = (r.run j).visitRec ops (i.run j) := by
  unfold Record.visitRec
  simp only [visitRecP, ifProgram_run, hasQP_run]
  split_ifs
  · exact (wbVisitMachines r i).visitRecordP_run M hW hR j hj
  · rfl

end Visit

end SymPlGH.Paper.Section14Record
