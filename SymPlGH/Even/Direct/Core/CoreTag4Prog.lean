module

public import SymPlGH.Even.Direct.Core.CoreTag4Gather

/-!
# The move of a white petal whose hub has degree at least four as one program

Lemmas 14.11, 14.20, 14.23 and 14.34. The move of a white leaf petal at a hub of degree at least
four (`ReplayTable.tag4State`) reads the live
map at three darts (`t4Ctx`): `a = pair d`, the corner `dv = rot d` of the leaf and `b = face dv`. On a state with a
ledger, a table and these darts it is one program (`tag4HP`): the swept front (`t4MFP`), and when the petal is not
bare, the bundled drawing (`t4MLP`), its interior (`t4OP`, `t4IOP`), the fusion of the interior and its factor on the
bank of the shore (`t4FactorProgram`), then the fold of the gathered interior (`t4FoldProgram`) or the loop leaving around the
transparent interior (`t4ClearProgram`), with the events of the move (`t4EventsProgram`), the born wire of a fold and the ledger
times the ledgers of the scale of the fusion and of the vacuum decoder at a fold. When the table holds the drawing data
and the fusion of the interior takes its disk, with tables and ledgers of the folded extraction, its run is the move
and a ledger whose value is the value of the ledger of the state times the scale of the move (`tag4HP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB optCase optCase_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run getDP getDP_run notP notP_run)

/-- **The darts the move of tag 4 at the white petal `d` reads**: `a = pair d`, the corner `dv = rot d` of the leaf and
`b = face dv`, the last read twice, in the slots of the darts the move of tag 1 reads. -/
def t4Ctx (M : LiveMap) (d : ℕ) : T1Ctx :=
  (dartCtx M (M.pair d), dartCtx M (M.rot d), dartCtx M (M.face (M.rot d)), dartCtx M (M.face (M.rot d)))

section Stages

variable (tab : FuseTables) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  (lt : ScaleLedgers G k) (C : CoreLabels) (pl : List ℕ)

/-- The other legs `Ob` of the hub COPY node after the root of `b`. -/
def t4ObProgram : Program (T1In G k) (List ℕ) (t1InB G k) nsB :=
  dropP (natProgram 1) (rotateAtProgram (t1Root (dcI t1Bx)) (t1Legs (dcV t1Bx)))

/-- The clearing chain of the stem of `b` through the other hub legs (`tag4Chain`). -/
def t4TbProgram : Program (T1In G k) (List (ℕ × ℕ × ℕ)) (t1InB G k) tripsB := clearChainProgram t1B (natProgram 2) t4ObProgram (natProgram 0)

/-- The pairs of ribbons merged by the contraction of the stem of the corner of the leaf. -/
def t4PairsProgram : Program (T1In G k) (List (ℕ × ℕ)) (t1InB G k) ribB :=
  stemPairsProgram.comp ((t1HostIn (dcI t1E)).fanout ((hostNameProgram (dcN t1E)).fanout (t1Stem (dcI t1E))))

/-- The renaming of the contraction (`mergeRename`). -/
def t4RhoP : RenProgram (T1In G k) (t1InB G k) := mergeRenameProgram.comp ((entProgram NB).fanout (inProgram t4PairsProgram))

/-- The host interval of the move (`tag4Leaves`). -/
def t4FsProgram : Program (T1In G k) (List FringeLeaf) (t1InB G k) fLsB :=
  appP (t1Fringe (dcI t1D)) (mapWithProgram (t1Fringe (dcI t1E)) (renameAllProgram (liftRenP t4RhoP) (entProgram fLB)))

/-- The renaming of the passed old ribbons (`tag4Rename`). -/
def t4SigmaP : RenProgram (T1In G k) (t1InB G k) :=
  sweepNameProgram (inProgram t1B) (natProgram 0)
    (addP (natProgram 3) (oldIndexProgram (inProgram (pathOldProgram (appP (t1Fringe (dcI t1D)) (t1Fringe (dcI t1E))))) (entProgram NB)))

/-- The drawing of the front after the contraction of the stem of the leaf (`tag4Merged`). -/
def t4M₂P : Program (T1In G k) Macro (t1InB G k) MB :=
  mergeStemProgram C (permCopyPC C (extendEmptyProgram.comp t1M) (t1Legs (dcV t1Bx)) (consP (t1Root (dcI t1Bx)) t4ObProgram))
    (notP (dcS t1D)) (t1Root (dcI t1E)) (t1HostIn (dcI t1E)) (hostNameProgram (dcN t1E)) (t1Stem (dcI t1E))

/-- The host ribbon read by the corner of `b`, renamed by the contraction. -/
def t4BxProgram : Program (T1In G k) ℕ (t1InB G k) NB := renAtProgram t4RhoP (t1HostIn (dcI t1Bx))

/-- **The swept front** (`ReplayTable.tag4WriteSwept`). -/
def t4MFP : Program (T1In G k) Macro (t1InB G k) MB :=
  petalConnectProgram C (t4M₂P C) (dcS t1D) (t1Root (dcI t1D)) (t1Stem (dcI t1D)) (t1HostIn (dcI t1D))
    (hostNameProgram (dcN t1D)) t4FsProgram t4BxProgram (t1Root (dcI t1Bx)) t4ObProgram (t1Stem (dcI t1Bx)) (hostNameProgram (dcN t1Bx)) t4SigmaP
    (t1Sw 0 0) (t1Sw 0 1) (t1Sw 0 2) t4TbProgram (t1Sw 2 0) (chainOutProgram (t1Sw 2 0) t4TbProgram) t1E₀

/-- The drawing after the pass of `P_i` over the host interval (`ReplayTable.tag4Passed`). -/
def t4PassedProgram : Program (T1In G k) Macro (t1InB G k) MB :=
  passOptRP C (passInPC (t4M₂P C) (dcS t1D) t4FsProgram (linkEndProgram (t1Root (dcI t1D)) (t1Stem (dcI t1D)))
    (t1HostIn (dcI t1D)) t4BxProgram (hostNameProgram (dcN t1D)) (t1Sw 0 0) (t1Sw 0 1) (t1Sw 0 2) t1E₀) t4SigmaP

/-- The leg of the loop at the hub (`tag4LoopLeg`). -/
def t4LLP : Program (T1In G k) ℕ (t1InB G k) NB := petalLoopLegProgram (t1Root (dcI t1D)) (t1Stem (dcI t1Bx)) t4TbProgram

/-- The chain of strips of the loop (`tag4LoopLinks`). -/
def t4LinksProgram : Program (T1In G k) (List StripLink) (t1InB G k) linksB :=
  petalLoopLinksProgram (t1Root (dcI t1D)) (t1Stem (dcI t1D)) t4FsProgram (t1Stem (dcI t1Bx)) t4TbProgram (t1Sw 0 0) (t1Sw 0 1)
    (t1Sw 0 2) (t1Sw 2 0)

/-- **The swept front with the chain of the loop bundled** (`ReplayTable.tag4WriteLoop`). -/
def t4MLP : Program (T1In G k) Macro (t1InB G k) MB :=
  (bundleChainStepProgram C).comp ((t4MFP C).fanout ((dcS t1D).fanout (t4LLP.fanout (t4LinksProgram.fanout
    ((t1Sw 4 0).fanout ((t1Sw 4 1).fanout t1E₀))))))

/-- The interior of the petal (`ReplayTable.tag4Interior`). -/
def t4OP : Program (T1In G k) (List MacroVertex) (t1InB G k) VsB :=
  bigonInteriorProgram (nonPhysProgram pl (nodesP (t4MLP C))) (t1Sw 4 1) (t1Sw 4 1)

/-- The internal ribbons of the interior (`ReplayTable.tag4IO`). -/
def t4IOP : Program (T1In G k) (List ℕ) (t1InB G k) nsB := bigonIOP (t4OP C pl) (t1Sw 4 1) (t1Sw 4 1)

/-- The input of the fusion of the interior through the outer ribbon of the loop. -/
def t4FuseInProgram : Program (T1In G k) FuseIn (t1InB G k) fuseInB :=
  loopFuseInProgram (t4MLP C) (t4OP C pl) (t4IOP C pl) (t1Sw 4 1)

/-- The fusion of the interior. -/
def t4OutProgram : Program (T1In G k) (FuseOut G k) (t1InB G k) (fuseOutB G k) := (fuseP tab lt).comp (t4FuseInProgram C pl)

/-- **The factor of the fused interior on the bank of the shore** (`ReplayTable.tag4Factor`). -/
def t4FactorProgram : Program (T1In G k) (Option ℕ) (t1InB G k) optNB :=
  ifProgram (dcS t1D) ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (t4OutProgram tab lt C pl))))
    ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      (t4OutProgram tab lt C pl)))))

/-- The ledger of the scale of the fusion of the interior. -/
def t4FuseLedProgram : Program (T1In G k) (ScalarLedger G k) (t1InB G k) (scalarLedgerBits G k) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (t4OutProgram tab lt C pl))))

/-- The legs of the hub COPY node after the loop passage besides the ends of the loop (`tag4OtherLegs`). -/
def t4OthersProgram : Program (T1In G k) (List ℕ) (t1InB G k) nsB :=
  (dropLastFramedList NB).comp (clearOthersProgram (t1Stem (dcI t1Bx)) t4ObProgram t4TbProgram)

/-- The host ribbon read by the corner of `P_j` after the loop passage (`tag4LoopIn`). -/
def t4LoopInProgram : Program (T1In G k) ℕ (t1InB G k) NB := passInProgram t4FsProgram (t1HostIn (dcI t1D)) (hostNameProgram (dcN t1D))

/-- **The events of the move of a petal that is not bare** (`ReplayTable.tag4Events`). -/
def t4EventsProgram : Program (T1In G k) (List WiringEvent) (t1InB G k) (listBitEncoding wiringEventBits) :=
  appP (appP (ifProgram (isNilProgram t4FsProgram) (constant _ _ [])
      (passEventsProgram (evCtxProgram (t4M₂P C) t1B (natProgram 1) (natProgram 3)) t4SigmaP t4FsProgram (t1Sw 0 1) (t1Sw 0 2)))
    (clearStepEventsProgram (t4PassedProgram C) t1B (natProgram 2) t4ObProgram (t1Stem (dcI t1Bx))))
    (clearEventsProgram (evCtxProgram (t4MFP C) t1B (natProgram 4) (natProgram 2)) t4LinksProgram (constant _ tripsB []) (t1Sw 4 0) (t1Sw 4 1))

/-- Whether the petal is bare (`Tag4Bare`). -/
def t4BareProgram : Program (T1In G k) Bool (t1InB G k) BB :=
  ifProgram (isNilProgram (t1Fringe (dcI t1D))) (ifProgram (isNilProgram (t1Fringe (dcI t1E))) (ifProgram (isNilProgram (t1Stem (dcI t1D)))
    (isNilProgram (t1Stem (dcI t1Bx))) (constant _ BB false)) (constant _ BB false)) (constant _ BB false)

/-- **The move at a fold** of the vacuum `ω` of the factor: the fold of the gathered interior, the events, the born
wire reading the current letter of `ω`, and the ledger times the ledgers of the scale of the fusion and of the vacuum
decoder of `ω`. -/
def t4FoldProgram : Program (ℕ × T1In G k) (MacroState × ScalarLedger G k) (prodBitEncoding NB (t1InB G k))
    (prodBitEncoding MSB (scalarLedgerBits G k)) :=
  let ω : Program (ℕ × T1In G k) ℕ (prodBitEncoding NB (t1InB G k)) NB := entProgram NB
  let x := inProgram (eA := NB) (t4FuseInProgram C pl)
  let s := inProgram (eA := NB) (dcS (t1D (G := G) (k := k)))
  let r := inProgram (eA := NB) (t1Sw (G := G) (k := k) 6 0)
  let owner := gatherOwnerLP tab lt x (inProgram (eA := NB) (t1Sw (G := G) (k := k) 4 1)) s ω r
  let written := petalFoldDP C (gatherWriteLP tab lt x s ω r) s (lookupDP ω (constant _ _ tab.vacDecoder) (natProgram 0))
    ω (linkEndProgram (inProgram (eA := NB) t4LLP) (inProgram (eA := NB) t4LinksProgram))
    (linkEndProgram (inProgram (eA := NB) (t1Root (dcI t1Bx))) (inProgram (eA := NB) (t1Stem (dcI t1Bx)))) (inProgram (eA := NB) t4LLP)
    (inProgram (eA := NB) (t1Sw 4 1)) (inProgram (eA := NB) (t1Sw 4 0)) r (inProgram (eA := NB) t4LoopInProgram)
    (inProgram (eA := NB) (hostNameProgram (dcN t1Bx))) (inProgram (eA := NB) (t1Sw 5 0)) (inProgram (eA := NB) (t1Sw 5 1))
    (inProgram (eA := NB) (t1Sw 5 2)) (inProgram (eA := NB) t4OthersProgram) (constant _ nsB []) (constant _ nsB []) (singleProgram owner)
  let born : Program (ℕ × T1In G k) (List (ℕ × Word)) (prodBitEncoding NB (t1InB G k)) bornB :=
    singleProgram (r.fanout (singleProgram ((vacLetterProgram tab ω).fanout (constant _ BB true))))
  (afterBornProgram (inProgram (eA := NB) t1S) written (inProgram (eA := NB) (t4EventsProgram C)) born).fanout
    (ledMulProgram (ledMulProgram (inProgram (eA := NB) t1Led) (inProgram (eA := NB) (t4FuseLedProgram tab lt C pl)))
      (lookupDP ω (constant _ _ lt.vac) (constant _ _ 1)))

/-- **The move at a clear petal**: the loop leaving around the transparent interior, the events, no born wire, the
ledger kept. -/
def t4ClearProgram : Program (T1In G k) (MacroState × ScalarLedger G k) (t1InB G k)
    (prodBitEncoding MSB (scalarLedgerBits G k)) :=
  (afterBornProgram t1S (petalClearProgram C (t4MLP C) (dcS t1D) (linkEndProgram t4LLP t4LinksProgram)
      (linkEndProgram (t1Root (dcI t1Bx)) (t1Stem (dcI t1Bx))) t4LLP (t1Sw 4 1) (t1Sw 4 0) t4OthersProgram (constant _ nsB [])
      (t4IOP C pl) (t4OP C pl)) (t4EventsProgram C) (constant _ bornB [])).fanout t1Led

/-- **The move at a bare petal**: the swept front, no events, no born wire, the ledger kept. -/
def t4BareStProgram : Program (T1In G k) (MacroState × ScalarLedger G k) (t1InB G k)
    (prodBitEncoding MSB (scalarLedgerBits G k)) :=
  (afterBornProgram t1S (t4MFP C) (constant _ _ []) (constant _ bornB [])).fanout t1Led

/-- **The move of a white petal whose hub has degree at least four, as one program.** -/
def tag4HP : Program (T1In G k) (MacroState × ScalarLedger G k) (t1InB G k)
    (prodBitEncoding MSB (scalarLedgerBits G k)) :=
  ifProgram t4BareProgram (t4BareStProgram C) (optCase (t4FactorProgram tab lt C pl) 0 (t4FoldProgram tab lt C pl) (t4ClearProgram C pl))

end Stages

end SymPlGH.Record.Direct.CoreProg
