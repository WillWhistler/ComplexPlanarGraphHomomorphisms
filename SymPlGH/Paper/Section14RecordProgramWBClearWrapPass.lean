module

public import SymPlGH.Paper.Section14RecordProgramWBClearRelist
public import SymPlGH.Paper.Section14RecordMoveWBClearRec

/-!
# The passes of the clearing of a white bigon by machines (proof of Theorem 14.10, `Clearing`)

The wrapped pass (`wrapPassRecP`): the face listed from its last dart, the pass, the node for the dual of the string
of the items of `a`, and the rotated content given its form. The pass at the face of a dart, either listing
(`passAutoP`), and the first and the last pass of the clearing (`wbPassFirstP`, `wbPassLastP`). Each computes its
record function on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run takeP takeP_run
  dropP dropP_run eqP eqP_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run bandProgram bandProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  subP subP_run isNatProgram isNatProgram_run notP notP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
variable {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  (M : RotMachines ops)
variable {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (k fi : Program J ℕ eJ NB)

/-! ## The data of a pass on programs -/

/-- The moved stretch of the pass at `k`. -/
def passFzGP : Program J (List (Bool × RTree)) eJ (listBitEncoding (prodBitEncoding BB rtreeBits)) :=
  stretchOfP r (LP (graphP r) k)

/-- The items of the moved stretch. -/
def passMovedGP : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  flattenProgram ((mapFramedList (ritemsP.comp (projectSecond BB rtreeBits))).comp (passFzGP r k))

/-- The string of the moved stretch. -/
def passWyGP : Program J (WordProgram × ℕ) eJ (prodBitEncoding programBits NB) :=
  writePiecesP (programP r) (flattenProgram ((mapFramedList (piecesP.comp (projectSecond BB rtreeBits))).comp (passFzGP r k)))

/-- The dart `a = R (L k)`. -/
def passAGP : Program J ℕ eJ NB := RP (graphP r) (LP (graphP r) k)

@[simp] theorem passFzGP_run (y : J) : (passFzGP r k).run y = (r.run y).passFz (k.run y) := by
  simp [passFzGP, Record.passFz]

@[simp] theorem passMovedGP_run (y : J) : (passMovedGP r k).run y = (r.run y).passMoved (k.run y) := by
  simp only [passMovedGP, flattenProgram_run, Program.comp_run, Function.comp_apply, mapFramedList_run, passFzGP_run,
    M2.progComp_fun, projectSecond_run, ritemsP_run, Record.passMoved, intervalItems, List.flatMap_def]

@[simp] theorem passWyGP_run (y : J) : (passWyGP r k).run y = (r.run y).passWy (k.run y) := by
  simp only [passWyGP, writePiecesP_run, programP_run, flattenProgram_run, Program.comp_run, Function.comp_apply,
    mapFramedList_run, passFzGP_run, M2.progComp_fun, projectSecond_run, piecesP_run, Record.passWy,
    intervalPieces, List.flatMap_def]

@[simp] theorem passAGP_run (y : J) : (passAGP r k).run y = (r.run y).passA (k.run y) := by
  simp [passAGP, Record.passA]

/-! ## The wrapped pass -/

/-- The dart from which the face `fi` is listed for the pass (`Record.wrapJ`). -/
def wrapJP : Program J ℕ eJ NB := subP (lengthProgram (faceDartsP (faceGetP r fi))) (natProgram 1)

@[simp] theorem wrapJP_run (y : J) : (wrapJP r fi).run y = (r.run y).wrapJ (fi.run y) := by
  simp [wrapJP, Record.wrapJ]

/-- The record after the change of listing and the pass (`Record.wrapMid`). -/
def wrapMidP : Program J Record eJ recordData := passRecGP (relistPlainP r fi (wrapJP r fi)) k

@[simp] theorem wrapMidP_run (y : J) : (wrapMidP r k fi).run y = (r.run y).wrapMid (k.run y) (fi.run y) := by
  simp [wrapMidP, Record.wrapMid]

/-- The dual pieces of the items of `a` after the moved stretch (`Record.wrapXs`). -/
def wrapXsP : Program J (List (ℕ × Bool)) eJ piecesBits :=
  dualPairsP r (dropP (lengthProgram (passMovedGP r k)) (relistFrontP r fi (wrapJP r fi)))

@[simp] theorem wrapXsP_run (y : J) : (wrapXsP r k fi).run y = (r.run y).wrapXs (k.run y) (fi.run y) := by
  simp [wrapXsP, Record.wrapXs]

/-- The program with the node for the dual string, and the node (`Record.wrapFd`). -/
def wrapFdP : Program J (WordProgram × ℕ) eJ (prodBitEncoding programBits NB) :=
  frontDualP (programP (wrapMidP r k fi)) ((projectSecond programBits NB).comp (passWyGP r k)) (wrapXsP r k fi)

@[simp] theorem wrapFdP_run (y : J) : (wrapFdP r k fi).run y = (r.run y).wrapFd (k.run y) (fi.run y) := by
  simp [wrapFdP, Record.wrapFd]

/-- **The wrapped pass of the deleted corner at `k`** at the face `fi` (`Record.wrapPassRec`), by a machine. -/
def wrapPassRecP : Program J Record eJ recordData :=
  wrapFixP M (pushWordsP (wrapMidP r k fi)
      (dropP (lengthProgram (programP (wrapMidP r k fi))) ((projectFirst programBits NB).comp (wrapFdP r k fi))))
    (wrapOldFormP r fi) (lengthProgram (exprsP r)) ((projectSecond programBits NB).comp (wrapFdP r k fi))

@[simp] theorem wrapPassRecP_run (y : J) :
    (wrapPassRecP M r k fi).run y = (r.run y).wrapPassRec (k.run y) (fi.run y) ops := by
  simp [wrapPassRecP, Record.wrapPassRec]

/-! ## The pass at the face of a dart -/

/-- A list of darts begins with `a`. -/
def headIsP (l : Program J (List ℕ) eJ LNB) (a : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  bandProgram (notP (isNatProgram (lengthProgram l) 0)) (eqP (getDP (natProgram 0) l 0) a)

@[simp] theorem headIsP_run (l : Program J (List ℕ) eJ LNB) (a : Program J ℕ eJ NB) (y : J) :
    (headIsP l a).run y = decide ((l.run y).head? = some (a.run y)) := by
  simp only [headIsP, bandProgram_run, notP_run, isNatProgram_run, lengthProgram_run, eqP_run, getDP_run, natProgram_run]
  cases l.run y <;> simp

/-- The index of the face of a dart (`Record.diskIdx`). -/
def diskIdxP (i : Program J ℕ eJ NB) : Program J ℕ eJ NB := faceOfP r i

@[simp] theorem diskIdxP_run (i : Program J ℕ eJ NB) (y : J) :
    (diskIdxP r i).run y = (r.run y).diskIdx (i.run y) := by
  rw [diskIdxP, faceOfP_run]; rfl

variable (i : Program J ℕ eJ NB)

/-- **The pass of the corner `k` at the face of `i`**, either listing (`Record.passAuto`), by a machine. -/
def passAutoP : Program J Record eJ recordData :=
  ifProgram (headIsP (faceDartsP (faceGetP r (diskIdxP r i))) (passAGP r k)) (passRecGP r k)
    (wrapPassRecP M r k (diskIdxP r i))

@[simp] theorem passAutoP_run (y : J) :
    (passAutoP M r k i).run y = (r.run y).passAuto ops (k.run y) (i.run y) := by
  unfold Record.passAuto
  by_cases h : ((r.run y).faceGet ((r.run y).diskIdx (i.run y))).1.head? = some ((r.run y).passA (k.run y))
  · simp [passAutoP, h]
  · simp [passAutoP, h]

/-- **The first pass at the face of `i`** (`Record.wbPassFirst`), by a machine. -/
def wbPassFirstP : Program J Record eJ recordData :=
  ifProgram (isNatProgram (lengthProgram (passFzGP r k)) 0) r (passAutoP M r k i)

@[simp] theorem wbPassFirstP_run (y : J) :
    (wbPassFirstP M r k i).run y = Record.wbPassFirst ops (r.run y) (k.run y) (i.run y) := by
  unfold Record.wbPassFirst
  by_cases h : (r.run y).passFz (k.run y) = []
  · simp [wbPassFirstP, h]
  · simp [wbPassFirstP, h]

/-- **The last pass at the face of `i`** (`Record.wbPassLast`), by a machine. -/
def wbPassLastP : Program J Record eJ recordData :=
  ifProgram (isNatProgram (lengthProgram (passFzGP r k)) 0)
    (ifProgram (headIsP (faceDartsP (faceGetP r (diskIdxP r i)))
        (RP (graphP r) (LP (graphP r) k))) r
      (relistAutoP M r (diskIdxP r i) (wrapJP r (diskIdxP r i))))
    (passAutoP M r k i)

@[simp] theorem wbPassLastP_run (y : J) :
    (wbPassLastP M r k i).run y = Record.wbPassLast ops (r.run y) (k.run y) (i.run y) := by
  unfold Record.wbPassLast
  by_cases h : (r.run y).passFz (k.run y) = []
  · by_cases h' : ((r.run y).faceGet ((r.run y).diskIdx (i.run y))).1.head? = some ((r.run y).passA (k.run y))
    · simp [wbPassLastP, h, h', Record.passA]
    · have h'' : ¬ ((r.run y).faceGet ((r.run y).diskIdx (i.run y))).1.head? =
          some ((r.run y).graph.R ((r.run y).graph.L (k.run y))) := h'
      simp [wbPassLastP, h, h', h'', Record.passA]
  · simp [wbPassLastP, h]

end SymPlGH.Paper.Section14Record
