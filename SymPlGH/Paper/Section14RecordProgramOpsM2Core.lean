module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Cups

/-!
# The contraction with its cups by a machine (Lemma 14.8 on records)

`m2CoreRecP` writes the record of the contraction at a dart with its cups (`m2Core`): the dart code after the
contraction, the merged vertex tree at `ra` with the other vertex trees renumbered by rank, the stretches of the
surviving shaded darts (the moved interval at the end of the stretch of `a`), the faces after the contraction, the
program of the normal form, the expressions with the two chains of cups, and the forms. It computes `m2Core` on every
record of the shape `opShape` (`m2CoreRecP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run takeP takeP_run memP memP_run eqP eqP_run
  mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  subP subP_run isNatProgram isNatProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg renaming consP → econsP, consP_run → econsP_run

namespace M2

/-! ## The vertex trees -/

/-- A datum of the record and the dart, read with a vertex tree. -/
abbrev upV {X : Type} {eX : BitEncoding X} (p : Program M2In X rdBits eX) :
    Program ((ℕ × RTree) × M2In) X (prodBitEncoding vtreeBits rdBits) eX :=
  inProgram (eA := vtreeBits) p

/-- The merged tree in normal form. -/
def nfTreeP : Program M2In RTree rdBits rtreeBits := (projectFirst rtreeBits _).comp nfProgram

theorem nfTreeP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    nfTreeP.run x = (x.1.m2Nf x.2).1 := by
  simp only [nfTreeP, Program.comp_run, Function.comp_apply, projectFirst_run, nfProgram_run, psP_run, K₀P_run, wyP_run,
    txP_run x h, tx'P_run]
  rfl

/-- **The vertex trees after the contraction**: the merged tree at `ra`, then the trees of the vertices other than
those of `b`, `z` and `R (L z)`, renumbered by rank. -/
def vtreesP : Program M2In (List (ℕ × RTree)) rdBits (listBitEncoding vtreeBits) :=
  let v : Program ((ℕ × RTree) × M2In) (ℕ × RTree) (prodBitEncoding vtreeBits rdBits) vtreeBits := entProgram vtreeBits
  let v1 := (projectFirst NB rtreeBits).comp v
  let none' := constant (prodBitEncoding vtreeBits rdBits) (listBitEncoding vtreeBits) []
  econsP ((rank4P (fun p => p) raProgram).fanout nfTreeP)
    (flatMapWithProgram (vertexTreesP m2rP)
      (ifProgram (memP (upV bP) (orbitLP (upV gP) v1)) none'
        (ifProgram (eqP v1 (upV m2zSP)) none'
          (ifProgram (memP (upV rcP) (orbitLP (upV gP) v1)) none'
            (singleProgram ((rank4P upV v1).fanout ((projectSecond NB rtreeBits).comp v)))))))

theorem vtreesP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    vtreesP.run x = (rankBelow (x.1.graph.m2Keep (x.1.m2z x.2)) (x.1.m2Ra x.2), (x.1.m2Nf x.2).1) ::
      ((x.1.vertexTrees.filter fun v => !(x.1.atVertex v.1 (x.1.graph.R (x.1.m2z x.2)) || v.1 == x.1.m2z x.2 ||
        x.1.atVertex v.1 (x.1.graph.R (x.1.graph.L (x.1.m2z x.2))))).map fun v =>
          (rankBelow (x.1.graph.m2Keep (x.1.m2z x.2)) v.1, v.2)) := by
  simp only [vtreesP, econsP_run, Program.fanout_run, nfTreeP_run x h, flatMapWithProgram_run, vertexTreesP_run, m2rP,
    projectFirst_run]
  congr 1
  · simp only [rank4P, rankP_run, raProgram_run x h, m2zSP_run, LP_run, gP, graphP_run, m2rP, projectFirst_run, bP_run,
      rcP_run]
    all_goals rfl
  · induction x.1.vertexTrees with
    | nil => rfl
    | cons v l ih =>
        rw [List.flatMap_cons, ih, List.filter_cons]
        simp only [ifProgram_run, memP_run, upV, inProgram_run, orbitLP_run, gP, graphP_run, m2rP, projectFirst_run,
          Program.comp_run, Function.comp_apply, entProgram_run, bP_run, rcP_run, eqP_run, m2zSP_run, singleProgram_run,
          Program.fanout_run, projectSecond_run, constant_run, atVertex_eq, rank4P, rankP_run, LP_run]
        by_cases h1 : x.1.graph.R (x.1.m2z x.2) ∈ x.1.graph.orbit x.1.graph.L v.1 <;>
          by_cases h2 : v.1 = x.1.m2z x.2 <;>
          by_cases h3 : x.1.graph.R (x.1.graph.L (x.1.m2z x.2)) ∈ x.1.graph.orbit x.1.graph.L v.1 <;>
          simp [h1, h2, h3] <;> rfl

/-! ## The stretches -/

/-- **The stretches after the contraction**: those of the surviving shaded darts renumbered by rank, the moved
interval at the end of the stretch of `a`. -/
def stretchesNewP : Program M2In (List (ℕ × List (Bool × RTree))) rdBits (listBitEncoding stretchBits) :=
  let i : Program (ℕ × M2In) ℕ (prodBitEncoding NB rdBits) NB := entProgram NB
  flatMapWithProgram keptDartsP (ifProgram (shadedAtP (upI gP) i)
    (singleProgram ((rank4P upI i).fanout (appP (stretchOfP (upI m2rP) i)
      (ifProgram (eqP i (upI aP)) (upI FzP) (constant _ (listBitEncoding (prodBitEncoding BB rtreeBits)) [])))))
    (constant _ (listBitEncoding stretchBits) []))

theorem stretchesNewP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    stretchesNewP.run x = ((List.range x.1.graph.count).filter fun i => x.1.graph.m2Keep (x.1.m2z x.2) i &&
      x.1.graph.shadedAt i).map fun i => (rankBelow (x.1.graph.m2Keep (x.1.m2z x.2)) i,
        x.1.stretchOf i ++ if i = x.1.graph.R (x.1.m2Ra x.2) then x.1.m2Fz x.2 else []) := by
  have ha : aP.run x = x.1.graph.R (x.1.m2Ra x.2) := by
    simp only [aP, RP_run, gP, graphP_run, m2rP, projectFirst_run, raProgram_run x h]; rfl
  simp only [stretchesNewP, flatMapWithProgram_run, keptDartsP_run x h]
  rw [show (fun i => x.1.graph.m2Keep (x.1.m2z x.2) i && x.1.graph.shadedAt i) =
    (fun i => x.1.graph.shadedAt i && x.1.graph.m2Keep (x.1.m2z x.2) i) from funext fun i => Bool.and_comm _ _,
    ← List.filter_filter]
  induction (List.range x.1.graph.count).filter (x.1.graph.m2Keep (x.1.m2z x.2)) with
  | nil => rfl
  | cons i l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      simp only [ifProgram_run, shadedAtP_run, upI, inProgram_run, gP, graphP_run, m2rP, projectFirst_run, entProgram_run,
        singleProgram_run, Program.fanout_run, appP_run, stretchOfP_run, eqP_run, ha, FzP_run, constant_run, rank4P,
        rankP_run, m2zSP_run, LP_run, bP_run, rcP_run, decide_eq_true_eq]
      by_cases hs : x.1.graph.shadedAt i <;>
        simp only [hs, if_true, if_false, Bool.false_eq_true, List.filter_cons, List.map_cons, List.singleton_append,
          List.nil_append]
      · rfl

/-! ## The expressions and the forms -/

/-- The letter of the cups. -/
def posProgram : Program M2In ℕ rdBits NB := cupPosFP.comp (cupFaceP.fanout (Program.identity rdBits))

theorem posP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) : posProgram.run x = x.1.m2Pos x.2 := by
  simp only [posProgram, Program.comp_run, Function.comp_apply, Program.fanout_run, Program.identity_run,
    cupFaceP_run x h]
  rw [cupPosFP_run _ _ h]
  rfl

/-- **The nested cups of the pieces** on the node `a`, the further ones written from `n` (`cupChain`). -/
def chainP (a n : Program M2In ℕ rdBits NB) : Program M2In (List ENode) rdBits (listBitEncoding enodeBits) :=
  let j : Program (ℕ × M2In) ℕ (prodBitEncoding NB rdBits) NB := entProgram NB
  let p := getDP j (upI pnP) 0
  let a' := ifProgram (isNatProgram j 0) (upI a) (subP (addP (upI n) j) (natProgram 1))
  let i' := addP (upI posProgram) (sumP (mapWithProgram (takeP j (upI pnP)) (getDP (entProgram NB) (inProgram (upI lensP)) 0)))
  mapWithProgram (indicesP pnP) (enodeP ((natProgram 3).fanout ((consP p (consP a' (singleProgram i'))).fanout
    ((constant _ LNB []).fanout ((constant _ LNB []).fanout (constant _ (optionBitEncoding rtreeBits) none)))))
    (fun y => .placeCup (p.run y) (a'.run y) (i'.run y)) fun _ => rfl)

theorem chainP_run (a n : Program M2In ℕ rdBits NB) (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (chainP a n).run x = cupChain (x.1.m2Nf x.2).2.1.1 (x.1.m2Pn x.2) (a.run x) (x.1.m2Pos x.2) (n.run x) := by
  rw [cupChain_eq]
  simp only [chainP, mapWithProgram_run, indicesP_run, enodeP_run, getDP_run, entProgram_run, upI, inProgram_run, ifProgram_run,
    isNatProgram_run, subP_run, addP_run, natProgram_run, posP_run x h, sumP_run, takeP_run, lensP_run x h, pnP_run,
    word_length, decide_eq_true_eq]
  rfl

/-- The expressions before the contraction. -/
def n₀P : Program M2In ℕ rdBits NB := lengthProgram (exprsP m2rP)
/-- The expressions before the second chain of cups. -/
def n₁P : Program M2In ℕ rdBits NB := addP n₀P (lengthProgram pnP)

/-- **The expressions after the contraction**: the two chains of cups, in the content and in the map of the form. -/
def exprsNewP : Program M2In (List ENode) rdBits (listBitEncoding enodeBits) :=
  appP (appP (exprsP m2rP) (chainP cupContentP n₀P)) (chainP (M2Close.clFMapP cupFormP) n₁P)

theorem exprsNewP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    exprsNewP.run x = x.1.exprs ++ cupChain (x.1.m2Nf x.2).2.1.1 (x.1.m2Pn x.2) (x.1.m2CupFace x.2).2.2
      (x.1.m2Pos x.2) x.1.exprs.length ++ cupChain (x.1.m2Nf x.2).2.1.1 (x.1.m2Pn x.2) (x.1.m2Form x.2).map
      (x.1.m2Pos x.2) (x.1.exprs.length + (x.1.m2Pn x.2).length) := by
  simp only [exprsNewP, appP_run, exprsP_run, m2rP, projectFirst_run, chainP_run _ _ x h, cupContentP_run x h,
    M2Close.clFMapP_run, cupFormP_run x h, n₁P, n₀P, addP_run, lengthProgram_run, pnP_run]
  rfl

/-- The top of a chain of cups on `a` written from `n` (`cupChainTop`). -/
def chainTopP (a n : Program M2In ℕ rdBits NB) : Program M2In ℕ rdBits NB :=
  ifProgram (isNatProgram (lengthProgram pnP) 0) a (subP (addP n (lengthProgram pnP)) (natProgram 1))

theorem chainTopP_run (a n : Program M2In ℕ rdBits NB) (x : M2In) :
    (chainTopP a n).run x = cupChainTop (x.1.m2Pn x.2) (a.run x) (n.run x) := by
  simp only [chainTopP, ifProgram_run, isNatProgram_run, lengthProgram_run, subP_run, addP_run, natProgram_run, cupChainTop, pnP_run,
    Record.m2Pn, Record.m2Fz,
    List.length_eq_zero_iff, decide_eq_true_eq]
  rfl

/-- **The forms after the contraction**: the form of the content of the face of `ra` replaced by the form of the
tops of the two chains. -/
def formsNewP : Program M2In (List BVForm) rdBits (listBitEncoding bvformBits) :=
  ifProgram (isNatProgram (lengthProgram pnP) 0) (formsP m2rP)
    (appP (formsWithoutP cupContentP (formsP m2rP))
      (singleProgram (M2Close.clMkFormP (chainTopP cupContentP n₀P) (M2Close.clFRightP cupFormP) (M2Close.clFLeftP cupFormP)
        (chainTopP (M2Close.clFMapP cupFormP) n₁P))))

theorem formsNewP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    formsNewP.run x = if x.1.m2Pn x.2 = [] then x.1.forms else
      x.1.forms.filter (fun fm => fm.node ≠ (x.1.m2CupFace x.2).2.2) ++
        [⟨cupChainTop (x.1.m2Pn x.2) (x.1.m2CupFace x.2).2.2 x.1.exprs.length, (x.1.m2Form x.2).right,
          (x.1.m2Form x.2).left, cupChainTop (x.1.m2Pn x.2) (x.1.m2Form x.2).map
            (x.1.exprs.length + (x.1.m2Pn x.2).length)⟩] := by
  simp only [formsNewP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsP_run, m2rP, projectFirst_run, appP_run,
    formsWithoutP_run, singleProgram_run, M2Close.clMkFormP_run, chainTopP_run, cupContentP_run x h, M2Close.clFRightP_run,
    M2Close.clFLeftP_run, M2Close.clFMapP_run, cupFormP_run x h, n₁P, n₀P, addP_run, exprsP_run, pnP_run,
    List.length_eq_zero_iff, decide_eq_true_eq]
  rfl

/-! ## The record -/

/-- **The record of the contraction with its cups, by a machine.** -/
def m2CoreRecP : Program M2In Record rdBits recordData :=
  recordP m2CodeP vtreesP stretchesNewP (mapWithProgram (facesP m2rP) m2FaceP) nfProgP exprsNewP formsNewP (qP m2rP)

/-- **The machine computes the contraction with its cups** on every record of the shape. -/
theorem m2CoreRecP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    m2Core x.1 x.2 = some (m2CoreRecP.run x) := by
  have hf : (mapWithProgram (facesP m2rP) m2FaceP).run x = x.1.faces.map (m2FaceOf x.1 x.2) := by
    simp only [mapWithProgram_run, facesP_run, m2rP, projectFirst_run]
    exact List.map_congr_left fun f _ => m2FaceP_run f x h
  rw [m2CoreRecP, recordP_run, m2CodeP_run x h, vtreesP_run x h, stretchesNewP_run x h, hf, nfProgP_run x h,
    exprsNewP_run x h, formsNewP_run x h, qProgram_run]
  rfl

/-! ## The scalars of the closing and the contraction after the rotation -/

/-- **Whether the cups are closed** (`Record.m2Dead`). -/
def deadP : Program M2In Bool rdBits BB :=
  SymPlGH.Record.Direct.CoreProg.bandProgram (isEmptyEqP txP)
    (SymPlGH.Evaluation.Odd.Record.EvenProg.notP (isNatProgram (lengthProgram pnP) 0))

theorem deadP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) : deadP.run x = x.1.m2Dead x.2 := by
  simp only [deadP, SymPlGH.Record.Direct.CoreProg.bandProgram_run, isEmptyEqP_run, txP_run x h,
    SymPlGH.Evaluation.Odd.Record.EvenProg.notP_run, isNatProgram_run, lengthProgram_run, pnP_run, Record.m2Dead, Record.m2Tx,
    Record.m2Ra, Record.m2Pn, Record.m2Fz, List.length_eq_zero_iff]
  by_cases hp : pieceNodes x.1.program (intervalPieces (x.1.m2Interval (x.1.m2z x.2))) = [] <;> simp [hp]

/-- **The content of the face of `ra` after its cups** (`Record.m2CupTop`). -/
def cupTopP : Program M2In ℕ rdBits NB := chainTopP cupContentP n₀P

theorem cupTopP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    cupTopP.run x = x.1.m2CupTop x.2 := by
  simp only [cupTopP, chainTopP_run, cupContentP_run x h, n₀P, lengthProgram_run, exprsP_run, m2rP, projectFirst_run,
    Record.m2CupTop]

/-- The node of the string of the pieces. -/
def yP : Program M2In ℕ rdBits NB := (projectSecond programBits NB).comp wyP

@[simp] theorem yP_run (x : M2In) : yP.run x = (x.1.m2Wy x.2).2 := by
  simp only [yP, Program.comp_run, Function.comp_apply, projectSecond_run, wyP_run]; rfl

/-- **The letter where the closing starts** (`Record.m2CloseAt`). -/
def closeAtP : Program M2In ℕ rdBits NB := addP posProgram (getDP yP lensP 0)

theorem closeAtP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    closeAtP.run x = x.1.m2CloseAt x.2 := by
  simp only [closeAtP, addP_run, posP_run x h, getDP_run, yP_run, lensP_run x h, Record.m2CloseAt, word_length]

/-- **The contraction with its cups and then the closing, by a machine** (the contraction after the rotation). -/
def m2AfterRotP : Program M2In (Option Record) rdBits (optionBitEncoding recordData) :=
  (optionSome recordData).comp (M2Close.m2CloseP.comp ((deadP.fanout (cupTopP.fanout (closeAtP.fanout yP))).fanout
    m2CoreRecP))

/-- **The machine computes the contraction after the rotation** on every record of the shape. -/
theorem m2AfterRotP_run (x : M2In) (h : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    m2AfterRotP.run x = (m2Core x.1 x.2).map (m2CloseStage (x.1.m2Dead x.2) (x.1.m2CupTop x.2) (x.1.m2CloseAt x.2)
      (x.1.m2Wy x.2).2) := by
  rw [m2CoreRecP_run x h]
  simp only [m2AfterRotP, Program.comp_run, Function.comp_apply, Program.fanout_run, Option.map_some]
  rw [deadP_run x h, cupTopP_run x h, closeAtP_run x h, yP_run, M2Close.m2CloseP_run]
  rfl

end M2

end SymPlGH.Paper.Section14Record
