module

public import SymPlGH.Paper.Section14RecordProgramLeafWLPOpRun
public import SymPlGH.Paper.Section14RecordProgramNormRec
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf

/-!
# The machine of the unshaded doubled leaf with an empty leaf tree (Lemma 14.11, proof of Lemma 14.23)

When the tree of the leaf vertex is an empty equality tensor, the record after the move leaves it out of the
stretches (`wlpDead`). The tree is empty exactly when its tokens are `0, 0` (`RTree.isEmptyEq_code`), and the
stretches without it are read as those of the move (`stretchesDeadW_run`). With the normal form of the trees
(`normRecP`), `wlpDeadStepP` computes `((wlpStep ops lk r d).map (wlpDead r d)).map normRec` on every record of the
shape of the run (`wlpDeadStepP_run`), and guarded by the shape on every input (`shapedWlpDeadP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run)
open LeafOp (slRP slDP slRP_run slDP_run)

/-! ## The empty equality tensor -/

theorem RTree.isEmptyEq_code (t : RTree) : t.isEmptyEq = decide (t.code = [0, 0]) := by
  rcases t with ⟨_ | ⟨u, cs⟩⟩ | _ | _ | _ <;> simp [RTree.isEmptyEq, RTree.code, RForest.code, RForest.length]

theorem decide_eq_zero_zero (c : List ℕ) :
    decide (c = [0, 0]) = (decide (c.length = 2) && (decide (c.getD 0 1 = 0) && decide (c.getD 1 1 = 0))) := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨e, l⟩⟩⟩ <;> simp

/-- Both tests hold. -/
def wdAndP {J : Type} {eJ : BitEncoding J} (x y : Program J Bool eJ BB) : Program J Bool eJ BB :=
  ifProgram x y (constant _ BB false)

@[simp] theorem wdAndP_run {J : Type} {eJ : BitEncoding J} (x y : Program J Bool eJ BB) (j : J) :
    (wdAndP x y).run j = (x.run j && y.run j) := by
  simp only [wdAndP, ifProgram_run, constant_run]; cases x.run j <;> rfl

/-- **The test of an empty equality tensor**, on the tokens of the tree. -/
def wdEmptyEqP {J : Type} {eJ : BitEncoding J} (t : Program J RTree eJ rtreeBits) : Program J Bool eJ BB :=
  wdAndP (eqP (lengthProgram (rtreeCodeP t)) (natProgram 2))
    (wdAndP (eqP (getDP (natProgram 0) (rtreeCodeP t) 1) (natProgram 0)) (eqP (getDP (natProgram 1) (rtreeCodeP t) 1) (natProgram 0)))

@[simp] theorem wdEmptyEqP_run {J : Type} {eJ : BitEncoding J} (t : Program J RTree eJ rtreeBits) (j : J) :
    (wdEmptyEqP t).run j = (t.run j).isEmptyEq := by
  rw [RTree.isEmptyEq_code, decide_eq_zero_zero]
  simp [wdEmptyEqP]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace WlpOp

/-- **The stretches after the move with the empty leaf tree left out** (`Record.leafStretchesDead`). -/
def stretchesDeadW : Program MoveIn (List (ℕ × List (Bool × RTree))) moveInBits (listBitEncoding stretchBits) :=
  let i : Program (ℕ × MoveIn) ℕ (prodBitEncoding NB moveInBits) NB := entProgram NB
  mapWithProgram (filterWithProgram (shapeDartsP slRP)
      (ifProgram (leafKeepP (inProgram slRP) (inProgram slDP) i) (shadedAtP (graphP (inProgram slRP)) i) (constant _ BB false)))
    ((leafRankP (inProgram slRP) (inProgram slDP) i).fanout (ifProgram (eqP i (inProgram (RP (graphP slRP) ki)))
      (appP (stretchOfP (inProgram slRP) i) (inProgram (appP (stretchOfP slRP (RP (graphP slRP) slDP))
        (stretchOfP slRP (LP (graphP slRP) slDP))))) (stretchOfP (inProgram slRP) i)))

variable (x : MoveIn)

theorem stretchesDeadW_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    stretchesDeadW.run x = x.1.leafStretchesDead x.2 := by
  have hm : min x.1.graph.count (x.1.graph.left.length + 1) = x.1.graph.count := Nat.min_eq_left hs
  simp only [stretchesDeadW, mapWithProgram_run, filterWithProgram_run, shapeDartsP_run, slRP_run, hm, ifProgram_run,
    leafKeepP_run, inProgram_run, entProgram_run, slDP_run, shadedAtP_run, graphP_run, constant_run, Record.leafStretchesDead]
  congr 1
  · funext i
    simp only [Program.fanout_run, leafRankP_run, inProgram_run, entProgram_run, slRP_run, slDP_run, ifProgram_run, eqP_run, RP_run,
      LP_run, graphP_run, ki_run x hs, appP_run, stretchOfP_run, Record.stretchAt, Record.stretchOf,
      decide_eq_true_eq]
  · apply List.filter_congr; intro i _; cases x.1.graph.leafKeep x.2 i <;> rfl

/-- **The record after the move with an empty leaf tree left out**, from the record `r'` after the move. -/
def wlpDeadP (r' : Program MoveIn Record moveInBits recordData) : Program MoveIn Record moveInBits recordData :=
  ifProgram (wdEmptyEqP (treeAtDart slDP))
    (recordP (graphP r') (vertexTreesP r') stretchesDeadW (facesP r') (programP r') (exprsP r') (formsP r') (qP r'))
    r'

theorem wlpDeadP_run (r' : Program MoveIn Record moveInBits recordData)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (wlpDeadP r').run x = wlpDead x.1 x.2 (r'.run x) := by
  unfold wlpDeadP wlpDead
  simp only [ifProgram_run, wdEmptyEqP_run, treeAtDart_run, slDP_run]
  split
  · simp only [recordP_run, graphP_run, vertexTreesP_run, stretchesDeadW_run x hs, facesP_run, programP_run,
      exprsP_run, formsP_run, qProgram_run]
  · rfl

end WlpOp

open WlpOp in
/-- **The machine of the move at an unshaded doubled leaf**, the empty leaf tree left out, then the normal form of
the trees. -/
def wlpDeadStepP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram ((optionIsSome _).comp split) ((optionSome recordData).comp (normRecP (wlpDeadP (recordAfter M cTP dTP))))
    (constant _ _ none)

open WlpOp in
/-- **The machine computes the move with the empty leaf tree left out and the normal form** on every record of the
shape of the run. -/
theorem wlpDeadStepP_run {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (cT : ℕ → ℕ)
    (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ) (hd : ∀ s m, dTP.run (s, m) = dT s m) (x : MoveIn)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (wlpDeadStepP M cTP dTP).run x =
      ((wlpStep ops (leafEmission ops cT dT) x.1 x.2).map (wlpDead x.1 x.2)).map normRec := by
  rw [← wlpStepP_run M cTP dTP cT hc dT hd x hs]
  simp only [wlpDeadStepP, wlpStepP, ifProgram_run, Program.comp_run, Function.comp_apply, optionSome_run, constant_run,
    normRecP_run, wlpDeadP_run _ _ hs]
  split_ifs <;> simp_all

/-- **The machine of the unshaded doubled leaf with the empty leaf tree left out, guarded by the shape.** -/
def shapedWlpDeadP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram (opShapeP slRP) (wlpDeadStepP M cTP dTP) (constant _ _ none)

/-- **The machine computes the guarded move on every input.** -/
theorem shapedWlpDeadP_run {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (cT : ℕ → ℕ)
    (hc : ∀ m, cTP.run m = cT m) (dT : Bool → ℕ → ℕ) (hd : ∀ s m, dTP.run (s, m) = dT s m) (r : Record) (d : ℕ) :
    (shapedWlpDeadP M cTP dTP).run (r, d) =
      shapedOp (fun r d => ((wlpStep ops (leafEmission ops cT dT) r d).map (wlpDead r d)).map normRec) r d := by
  unfold shapedWlpDeadP shapedOp
  simp only [ifProgram_run, opShapeP_run, slRP_run, constant_run]
  split_ifs with hh
  · exact wlpDeadStepP_run M cTP dTP cT hc dT hd (r, d) (of_decide_eq_true hh)
  · rfl

end SymPlGH.Paper.Section14Record
