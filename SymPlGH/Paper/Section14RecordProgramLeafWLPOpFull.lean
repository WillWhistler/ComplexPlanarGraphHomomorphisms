module

public import SymPlGH.Paper.Section14RecordProgramLeafWLPDead
public import SymPlGH.Paper.Section14RecordProgramSubdivide
public import SymPlGH.Paper.Section14RecordProgramOpsM2Rot
public import SymPlGH.Paper.Section14RecordMoveWLPAssembly
public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts
public import SymPlGH.Paper.Section14RecordMoveSizeNorm

/-!
# The machine of the unshaded doubled leaf on records (Lemma 14.11, proof of Lemma 14.23)

`shapedWlpOpP` computes `shapedOp (wlpOp ops (leafEmission ops cT dT) normRec)` on every input
(`shapedWlpOpP_run`): the clearing of the hub (`clearVertexP`); in the residual configuration (`wlpResidualP`) the
subdivision of the edge of `φ P_z` (`subdivideP`), the move with the normal form of the trees (`wlpDeadStepP`), the
contraction of the second new vertex (`m2OpShapedP`) and the normal form; otherwise the move with the normal form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run memP memP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  notP notP_run ltP ltP_run isNatProgram isNatProgram_run)
open LeafOp (slRP slDP slRP_run slDP_run)
open M2 (m2OpShapedP rotStageP_run dP m2RotStage_graph m2AfterRotP_run)
open SymPlGH.Record.Direct.CoreProg (listMaxProgram listMaxProgram_run)

/-! ## Facts on records -/

theorem DartCode.leafGraph_shape (c : DartCode) (d : ℕ) :
    (c.leafGraph d).count ≤ (c.leafGraph d).left.length + 1 := by
  simp [DartCode.leafGraph, DartCode.restrict]

theorem wlpStep_graph {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (lk : LeafEmission) (r r' : Record) (d : ℕ)
    (h : wlpStep ops lk r d = some r') : r'.graph = r.graph.leafGraph d := by
  unfold wlpStep at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    rw [← h]

theorem subdivide_shape (r : Record) (j c : ℕ) :
    (r.subdivide j c).graph.count ≤ (r.subdivide j c).graph.left.length + 1 := by
  simp [Record.subdivide, Record.subGraph]

/-! ## The contraction on a record of the shape -/

theorem m2OpShapedP_run {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} (M : RotMachines ops) (r : Record) (d : ℕ)
    (h : r.graph.count ≤ r.graph.left.length + 1) : (m2OpShapedP M).run (r, d) = m2Op ops r d := by
  simp only [m2OpShapedP, Program.comp_run, Function.comp_apply, Program.fanout_run, rotStageP_run, dP,
    projectSecond_run, projectFirst_run]
  have hs : (m2RotStage ops r d, d).1.graph.count ≤ (m2RotStage ops r d, d).1.graph.left.length + 1 := by
    simp only [m2RotStage_graph]; exact h
  rw [m2AfterRotP_run _ hs]
  rfl

/-! ## The machines on a cleared record -/

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace WlpOp

/-- **The residual configuration** (`Record.wlpResidual`). -/
def wlpResidualP : Program MoveIn Bool moveInBits BB :=
  let f0 := getDP (natProgram 0) (facesP slRP) ([], [], 0)
  cdAndP (ltP (natProgram 0) (lengthProgram (facesP slRP))) (cdAndP (memP ki (faceDartsP f0))
    (cdAndP (isNatProgram (lengthProgram (faceDartsP f0)) 2) (notP (shoreAtP slRP ki))))

theorem wlpResidualP_run (x : MoveIn) (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    wlpResidualP.run x = x.1.wlpResidual x.2 := by
  unfold Record.wlpResidual
  simp only [wlpResidualP, cdAndP_run, ltP_run, natProgram_run, lengthProgram_run, facesP_run, slRP_run, memP_run,
    ki_run x hs, faceDartsP_run, getDP_run, isNatProgram_run, notP_run, shoreAtP_run]
  rcases x.1.faces with _ | ⟨outer, rest⟩
  · simp
  · simp only [List.length_cons, Nat.zero_lt_succ, decide_true, Bool.true_and, List.getD_cons_zero]
    by_cases h1 : x.1.graph.leafKi x.2 ∈ outer.1 <;> by_cases h2 : outer.1.length = 2 <;>
      cases h3 : x.1.graph.shore.getD (x.1.graph.leafKi x.2) false <;> simp [h1, h2, h3]

/-- **The record with the edge of `φ P_z` subdivided**, with the dart. -/
def subInP : Program MoveIn MoveIn moveInBits moveInBits :=
  (subdivideP slRP (LP (graphP slRP) (RP (graphP slRP) ki))
    (addP (listMaxProgram (cornerNamesListP slRP)) (natProgram (markOne + markTwo + 1)))).fanout slDP

theorem subInP_run (x : MoveIn) (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    subInP.run x = (x.1.wlpSub x.2, x.2) := by
  simp only [subInP, Program.fanout_run, slDP_run]
  rw [subdivideP_run _ _ _ x (by simpa using hs)]
  simp only [slRP_run, LP_run, RP_run, graphP_run, ki_run x hs, addP_run, listMaxProgram_run, cornerNamesListP_run,
    natProgram_run, Record.wlpSub, Record.wlpSubDart, Record.subFresh]
  congr 2

/-- The dart `q₂` of the second new vertex after the move. -/
def subZP : Program MoveIn ℕ moveInBits NB :=
  leafRankP ((projectFirst recordData NB).comp subInP) slDP (addP (countP (graphP slRP)) (natProgram 3))

theorem subZP_run (x : MoveIn) (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    subZP.run x = x.1.wlpSubZ x.2 := by
  simp only [subZP, leafRankP_run, Program.comp_run, Function.comp_apply, subInP_run x hs, projectFirst_run,
    slDP_run, addP_run, countP_run, graphP_run, slRP_run, natProgram_run, Record.wlpSubZ]

end WlpOp

/-! ## The move -/

open WlpOp in
/-- The move with the normal form on the subdivided record. -/
def wlpResStepP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  (wlpDeadStepP M cTP dTP).comp subInP

open WlpOp in
/-- The contraction of the second new vertex after the move. -/
def wlpResM2P {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram ((optionIsSome _).comp (wlpResStepP M cTP dTP))
    ((m2OpShapedP M.rot).comp (((optionGetD recordData emptyRecord).comp (wlpResStepP M cTP dTP)).fanout subZP))
    (constant _ _ none)

open WlpOp in
/-- **The move at an unshaded doubled leaf on a cleared record**: in the residual configuration the subdivision, the
move with the normal form, the contraction of the second new vertex and the normal form; otherwise the move with the
normal form. -/
def wlpCoreP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram wlpResidualP
    (ifProgram ((optionIsSome _).comp (wlpResM2P M cTP dTP))
      ((optionSome recordData).comp (normRecP ((optionGetD recordData emptyRecord).comp (wlpResM2P M cTP dTP))))
      (constant _ _ none))
    (wlpDeadStepP M cTP dTP)

section CoreRun

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
  (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (cT : ℕ → ℕ)
  (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ) (hd : ∀ s m, dTP.run (s, m) = dT s m) (x : MoveIn)
  (hs : x.1.graph.count ≤ x.1.graph.left.length + 1)

include hc hd hs in
theorem wlpResStepP_run : (wlpResStepP M cTP dTP).run x =
    (wlpStep ops (leafEmission ops cT dT) (x.1.wlpSub x.2) x.2).map
      (fun r' => normRec (wlpDead (x.1.wlpSub x.2) x.2 r')) := by
  simp only [wlpResStepP, Program.comp_run, Function.comp_apply]
  rw [WlpOp.subInP_run x hs, wlpDeadStepP_run M cTP dTP cT hc dT hd _ (subdivide_shape _ _ _), Option.map_map]
  rfl

include hc hd hs in
theorem wlpResM2P_run : (wlpResM2P M cTP dTP).run x =
    (wlpResidualOp ops (leafEmission ops cT dT) normRec x.1 x.2) := by
  unfold wlpResidualOp
  simp only [wlpResM2P, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run,
    wlpResStepP_run M cTP dTP cT hc dT hd x hs, constant_run, Program.fanout_run, optionGetD_run,
    WlpOp.subZP_run x hs]
  rcases h : wlpStep ops (leafEmission ops cT dT) (x.1.wlpSub x.2) x.2 with _ | r'
  · simp
  · have hg : (normRec (wlpDead (x.1.wlpSub x.2) x.2 r')).graph.count ≤
        (normRec (wlpDead (x.1.wlpSub x.2) x.2 r')).graph.left.length + 1 := by
      rw [normRec_graph, wlpDead_fields.1, wlpStep_graph _ _ _ _ _ h]
      exact DartCode.leafGraph_shape _ _
    simp only [Option.map_some, Option.isSome_some, if_true, Option.getD_some, Option.bind_some]
    exact m2OpShapedP_run M.rot _ _ hg

include hc hd hs in
theorem wlpCoreP_run :
    (wlpCoreP M cTP dTP).run x = if x.1.wlpResidual x.2 then
      (wlpResidualOp ops (leafEmission ops cT dT) normRec x.1 x.2).map normRec
      else ((wlpStep ops (leafEmission ops cT dT) x.1 x.2).map (wlpDead x.1 x.2)).map normRec := by
  simp only [wlpCoreP, ifProgram_run, WlpOp.wlpResidualP_run x hs]
  by_cases hr : x.1.wlpResidual x.2 = true
  · rw [if_pos hr, if_pos hr]
    simp only [Program.comp_run, Function.comp_apply, optionIsSome_run, wlpResM2P_run M cTP dTP cT hc dT hd x hs,
      optionSome_run, normRecP_run, optionGetD_run, constant_run]
    rcases wlpResidualOp ops (leafEmission ops cT dT) normRec x.1 x.2 with _ | r₂ <;> simp
  · rw [if_neg hr, if_neg hr]
    exact wlpDeadStepP_run M cTP dTP cT hc dT hd x hs

end CoreRun

/-- **The machine of the unshaded doubled leaf on records, guarded by the shape**: the clearing of the hub, then the
move. -/
def shapedWlpOpP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram (opShapeP slRP) ((wlpCoreP M cTP dTP).comp
      ((clearVertexP slRP (RP (graphP slRP) (LP (graphP slRP) slDP))).fanout slDP))
    (constant _ _ none)

/-- **The machine computes the unshaded doubled leaf on records** (`wlpOp`), guarded by the shape, on every input. -/
theorem shapedWlpOpP_run {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (cT : ℕ → ℕ)
    (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ) (hd : ∀ s m, dTP.run (s, m) = dT s m) (r : Record) (d : ℕ) :
    (shapedWlpOpP M cTP dTP).run (r, d) = shapedOp (wlpOp ops (leafEmission ops cT dT) normRec) r d := by
  unfold shapedWlpOpP shapedOp
  simp only [ifProgram_run, opShapeP_run, slRP_run, constant_run]
  split_ifs with hh
  · have hs : r.graph.count ≤ r.graph.left.length + 1 := of_decide_eq_true hh
    simp only [Program.comp_run, Function.comp_apply, Program.fanout_run, slDP_run]
    rw [clearVertexP_run _ _ (r, d) (by simpa using hs)]
    simp only [slRP_run, RP_run, LP_run, graphP_run, slDP_run]
    rw [wlpCoreP_run M cTP dTP cT hc dT hd _ (by simpa [Record.clearVertex_graph] using hs)]
    rfl
  · rfl

end SymPlGH.Paper.Section14Record
