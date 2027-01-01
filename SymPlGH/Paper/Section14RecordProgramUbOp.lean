module

public import SymPlGH.Paper.Section14RecordProgramVisitRecord
public import SymPlGH.Paper.Section14RecordProgramMergeClose
public import SymPlGH.Paper.Section14RecordProgramWBClearRec
public import SymPlGH.Paper.Section14RecordMoveWBClearGraph
public import SymPlGH.Paper.Section14RecordProgramNormRec
public import SymPlGH.Paper.Section14RecordProgramLeafOpRun
public import SymPlGH.Paper.Section14RecordMoveWBAssembly
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvBase

/-!
# The unshaded bigon by a machine (proof of Theorem 14.10)

The unshaded bigon on records (`ubOp`) with the clearing (`Record.wbClearRec`), the vacuum step (`Record.vacRec`), the
host visit (`Record.visitRec`), the merge with the dead root closed (`Record.mergeCloseRoot`) and the normal form of
the trees (`normRec`) is computed by a machine guarded by the shape of the run (`shapedUbOpP_run`): every stage after
the clearing keeps the dart code (`vacFull_graph`, `visitRec_graph`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

/-! ## The dart code is kept -/

section Graph

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem vacDiskStep_graph (uTag pA fi : ℕ) (fm : BVForm) (r : Record) :
    (vacDiskStep ops uTag pA fi fm r).graph = r.graph := by
  simp [vacDiskStep, Record.pushExprs_eq_with, Record.vacPushWords, Record.vacSetContent, Record.vacSetForm]

theorem vacRotStep_graph (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    (vacRotStep ops r₀ Y rf).1.graph = rf.1.graph := by
  unfold vacRotStep
  split_ifs <;> simp [Record.pushExprs_eq_with, Record.vacPushWords]

theorem vacJuxtStep_graph (N pA : ℕ) (rf : Record × BVForm) : (vacJuxtStep ops N pA rf).1.graph = rf.1.graph := by
  simp [vacJuxtStep, Record.pushExprs_eq_with, Record.vacPushWords, Record.pushExpr]

theorem vacBeyondStep_graph (r₀ : Record) (N pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem) (r : Record) :
    (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r).graph = r.graph := by
  unfold vacBeyondStep
  simp only [Record.vacSetContent, Record.vacSetForm, vacRotStep_graph, vacJuxtStep_graph]

/-- **The vacuum step keeps the dart code.** -/
theorem vacFull_graph (r : Record) (i : ℕ) : (r.vacFull ops i).graph = r.graph := by
  unfold Record.vacFull
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rw [vacDiskStep_graph]; rfl
      · rw [vacBeyondStep_graph, vacDiskStep_graph]; rfl

end Graph

theorem visitRec_graph {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) (r : Record)
    (i : ℕ) : (r.visitRec ops i).graph = r.graph := by
  unfold Record.visitRec
  split_ifs
  · exact WBVisitKeys.visitRecord_graph _ _ ops
  · rfl

/-! ## The machine -/

section Machine

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {scale : ℕ → ℕ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  (M : LeafMachines ops scale) (Wb : ℕ)

/-- The dart of `L` of the unshaded bigon (`ubDart`), by a machine. -/
def ubDartP {I : Type} {eI : BitEncoding I} (g : Program I DartCode eI dartBits) (d : Program I ℕ eI NB) :
    Program I ℕ eI NB :=
  ifProgram (getDP d (dcShoreP g) false) (FP g d) d

theorem ubDartP_run {I : Type} {eI : BitEncoding I} (g : Program I DartCode eI dartBits) (d : Program I ℕ eI NB)
    (j : I) : (ubDartP g d).run j = ubDart (g.run j) (d.run j) := by
  unfold ubDart
  simp only [ubDartP, ifProgram_run, getDP_run, dcShoreP_run, FP_run]
  cases (g.run j).shore.getD (d.run j) false <;> rfl

/-- The term of the unshaded bigon: the vacuum step, the host visit and the merge, at the dart `i`. -/
def ubTermP {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB) :
    Program I Record eI recordData :=
  let v := vacFullP M r i
  mergeCloseRootP M (visitRecP v i M.rot Wb) i (hasQP v i)

theorem ubTermP_run (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB) (j : I)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (ubTermP M Wb r i).run j =
      (((r.run j).vacRec ops (i.run j)).visitRec ops (i.run j)).mergeCloseRoot ops (i.run j)
        (((r.run j).vacRec ops (i.run j)).hasQ (i.run j)) := by
  have hv : (vacFullP M r i).run j = (r.run j).vacRec ops (i.run j) := vacFullP_run M r i j hj
  have hvj : ((vacFullP M r i).run j).graph.count ≤ ((vacFullP M r i).run j).graph.left.length + 1 := by
    rw [hv, Record.vacRec, vacFull_graph]; exact hj
  have hw : (visitRecP (vacFullP M r i) i M.rot Wb).run j = ((r.run j).vacRec ops (i.run j)).visitRec ops (i.run j) := by
    rw [visitRecP_run _ _ M.rot hW hR j hvj, hv]
  have hwj : ((visitRecP (vacFullP M r i) i M.rot Wb).run j).graph.count ≤
      ((visitRecP (vacFullP M r i) i M.rot Wb).run j).graph.left.length + 1 := by
    rw [hw, visitRec_graph, Record.vacRec, vacFull_graph]; exact hj
  simp only [ubTermP]
  rw [mergeCloseRootP_run M _ i _ j hwj, hw, hasQP_run, hv]

/-- **The unshaded bigon on records**, with the clearing, the term and the normal form, by a machine. -/
def ubOpP : Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  let r : Program MoveIn Record moveInBits recordData := projectFirst recordData NB
  let d : Program MoveIn ℕ moveInBits NB := projectSecond recordData NB
  let i := ubDartP (graphP r) d
  (optionSome recordData).comp (normRecP (ubTermP M Wb (wbClearRecP M.rot r i) i))

/-- **The machine of the unshaded bigon guarded by the shape.** -/
def shapedUbOpP : Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram (opShapeP (projectFirst recordData NB)) (ubOpP M Wb) (constant _ _ none)

/-- **The machine computes the guarded unshaded bigon on every input.** -/
theorem shapedUbOpP_run (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (r : Record) (d : ℕ) :
    (shapedUbOpP M Wb).run (r, d) =
      shapedOp (ubOp (Record.wbClearRec ops)
        (fun r₀ i => let v := r₀.vacRec ops i; (v.visitRec ops i).mergeCloseRoot ops i (v.hasQ i)) normRec) r d := by
  unfold shapedUbOpP shapedOp
  simp only [ifProgram_run, opShapeP_run, Program.comp_run, projectFirst_run, constant_run]
  split_ifs with h
  · have hs : r.graph.count ≤ r.graph.left.length + 1 := of_decide_eq_true h
    have hi : (ubDartP (graphP (projectFirst recordData NB)) (projectSecond recordData NB)).run (r, d) =
        ubDart r.graph d := by
      rw [ubDartP_run]; rfl
    have hc : (wbClearRecP M.rot (projectFirst recordData NB)
        (ubDartP (graphP (projectFirst recordData NB)) (projectSecond recordData NB))).run (r, d) =
        r.wbClearRec ops (ubDart r.graph d) := by
      rw [wbClearRecP_run M.rot _ _ (r, d) hs, hi]; rfl
    have hcj : ((wbClearRecP M.rot (projectFirst recordData NB)
        (ubDartP (graphP (projectFirst recordData NB)) (projectSecond recordData NB))).run (r, d)).graph.count ≤
        ((wbClearRecP M.rot (projectFirst recordData NB)
        (ubDartP (graphP (projectFirst recordData NB)) (projectSecond recordData NB))).run (r, d)).graph.left.length + 1 := by
      rw [hc, Record.wbClearRec_graph]; exact hs
    simp only [ubOpP, Program.comp_run, optionSome_run, normRecP_run]
    rw [ubTermP_run M Wb hW hR _ _ (r, d) hcj, hc, hi]
    rfl
  · rfl

end Machine

end SymPlGH.Paper.Section14Record
