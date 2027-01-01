module

public import SymPlGH.Paper.Section14PlusDiscFamilyReadCap

/-! Token programs for the readout with no absorbed crossings (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB TB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run appP appP_run
  addP addP_run)

open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}
    (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits) (s : Program I Bool eI BB)

variable (k p : Program I ℕ eI NB) (e : Program I (CExpr P.R.signature) eI compressBits)

/-- The front consists of the readout wire. Its length is available without evaluating the word program. -/
def sReadDisc0TP : Program I (TD P) eI (TDB P) :=
  let a := sReadCapPieceP CP ws s k p e
  let X := detWireP CP s k
  let f := lengthProgram X
  let l := sdtokP (constant eI NB 1) (singleProgram (sDetPortP CP ws s))
    (constant eI _ none) (pieceLocalsP a) f
  let w := sdtokP (P := P) (constant eI NB 8) (singleProgram (sLetsP CP ws X))
    (constant eI _ none) (constant eI _ []) (constant eI NB 0)
  (consP l (appP (atomToksP a)
    (consP w (singleProgram (constant eI (dtokBits P) tokBodyNil))))).fanout f

theorem sReadDisc0TP_run (x : I) :
    (sReadDisc0TP CP ws s k p e).run x =
      tdOf Cat (ws.run x) (sReadDisc0 Cat (ws.run x) (s.run x) (k.run x) (p.run x) (e.run x)) := by
  simp [sReadDisc0TP, sDetPortP_run, constant_run, singleProgram_run, consP_run, appP_run,
    lengthProgram_run, tdOf, sReadDisc0, Disc.stoks, Body.stoks, sFrontLen, sBodyFrontLen, sWLen,
    spellW_sLets_wl, tokBodyNil, sTermLocals_atom]


end SymPlGH.Paper.Section14Record
