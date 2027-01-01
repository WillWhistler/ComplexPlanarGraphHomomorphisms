module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramPorts

/-!
# The crossings of the colour wires as programs (Section 14.10)

The tokens of a compressed expression built from computed ports are printed by programs of the same shape
(`compT`, `tensT`, `idT`, `cupT`, `capT`, `tableT`): the crossing of a colour wire with one port and its inverse
(`crossPTP`, `crossPinvTP`), the crossings of the colour letters (`crossLeft1TP`, `crossRight1TP`), and with a list of
ports (`crossLeftTP`, `crossRightTP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run)

section Shapes

variable {X : Type} {eX : BitEncoding X}

/-- The tokens of a composite. -/
def compT (a b : Program X (List CToken) eX TB) : Program X (List CToken) eX TB :=
  appP (appP a b) (constant eX TB [compTok])

/-- The tokens of a tensor product. -/
def tensT (a b : Program X (List CToken) eX TB) : Program X (List CToken) eX TB :=
  appP (appP a b) (constant eX TB [tensTok])

/-- The tokens of an identity. -/
def idT (p : Program X (ℕ × Bool) eX PB) : Program X (List CToken) eX TB := singleProgram (tokOn 3 p)

/-- The tokens of a cup. -/
def cupT (p : Program X (ℕ × Bool) eX PB) : Program X (List CToken) eX TB := singleProgram (tokOn 4 p)

/-- The tokens of a cap. -/
def capT (p : Program X (ℕ × Bool) eX PB) : Program X (List CToken) eX TB := singleProgram (tokOn 5 p)

/-- The tokens of a crossing. -/
def tableT (l : ℕ) (p q : Program X (ℕ × Bool) eX PB) : Program X (List CToken) eX TB :=
  singleProgram ((constant eX NB 2).fanout ((constant eX NB l).fanout (p.fanout q)))

@[simp] theorem compT_run (a b : Program X (List CToken) eX TB) (x : X) :
    (compT a b).run x = a.run x ++ b.run x ++ [compTok] := by simp [compT, constant_run]
@[simp] theorem tensT_run (a b : Program X (List CToken) eX TB) (x : X) :
    (tensT a b).run x = a.run x ++ b.run x ++ [tensTok] := by simp [tensT, constant_run]
@[simp] theorem idT_run (p : Program X (ℕ × Bool) eX PB) (x : X) : (idT p).run x = [idTok (p.run x)] := by
  simp [idT]
@[simp] theorem cupT_run (p : Program X (ℕ × Bool) eX PB) (x : X) : (cupT p).run x = [cupTok (p.run x)] := by
  simp [cupT]
@[simp] theorem capT_run (p : Program X (ℕ × Bool) eX PB) (x : X) : (capT p).run x = [capTok (p.run x)] := by
  simp [capT]
@[simp] theorem tableT_run (l : ℕ) (p q : Program X (ℕ × Bool) eX PB) (x : X) :
    (tableT l p q).run x = [(2, l, p.run x, q.run x)] := by simp [tableT, constant_run]

/-- A port of a computed node with a fixed reading. -/
def portP (q : Program X ℕ eX NB) (b : Bool) : Program X (ℕ × Bool) eX PB := q.fanout (constant eX BB b)

@[simp] theorem portP_run (q : Program X ℕ eX NB) (b : Bool) (x : X) : (portP q b).run x = (q.run x, b) := by
  simp [portP, constant_run]

/-- A Boolean as a number. -/
def toNatP (b : Program X Bool eX BB) : Program X ℕ eX NB := ifProgram b (natProgram 1) (natProgram 0)

@[simp] theorem toNatP_run (b : Program X Bool eX BB) (x : X) : (toNatP b).run x = (b.run x).toNat := by
  unfold toNatP; cases h : b.run x <;> simp [ifProgram_run, h, natProgram_run]

end Shapes

section Cross

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {X : Type} {eX : BitEncoding X}
  (ws : Program X WordProgram eX programBits)

/-- The address of the concatenation of a port with a colour letter. -/
def catAddrP (q : Program X ℕ eX NB) (b : Program X Bool eX BB) (s c after : Bool) : Program X ℕ eX NB :=
  addP (addP (addP (natMulProgram (natProgram 2) (addP (addP (emptyAddrP CP ws) (natProgram 1)) (natProgram Cat.letters.length)))
    (natMulProgram (natProgram 16) q)) (natMulProgram (natProgram 8) (toNatP b))) (natProgram (2 * colourIndex s c + after.toNat))

@[simp] theorem catAddrP_run (q : Program X ℕ eX NB) (b : Program X Bool eX BB) (s c after : Bool) (x : X) :
    (catAddrP CP ws q b s c after).run x = Cat.catAddr (ws.run x) (q.run x) (b.run x) s c after := by
  simp [catAddrP, natProgram_run, PlusCatalogue.catAddr, PlusCatalogue.n1, PlusCatalogue.emptyAddr]
  ring

/-- The leaf port of a colour letter. -/
def colourPortP (s c : Bool) : Program X (ℕ × Bool) eX PB :=
  portP (leafAddrP CP ws (constant eX PB (Cat.colourLetter s c))) false

@[simp] theorem colourPortP_run (s c : Bool) (x : X) :
    (colourPortP CP ws s c).run x = Cat.colourPort (ws.run x) s c := by
  simp [colourPortP, PlusCatalogue.colourPort, constant_run]

variable (p : Program X (ℕ × Bool) eX PB)

/-- **The crossing of a colour letter with a port.** -/
def crossPTP (s c : Bool) : Program X (List CToken) eX TB :=
  tableT Cat.crossLabel (portP (catAddrP CP ws ((projectFirst NB BB).comp p) ((projectSecond NB BB).comp p) s c true)
    false) (portP (catAddrP CP ws ((projectFirst NB BB).comp p) ((projectSecond NB BB).comp p) s c false) false)

@[simp] theorem crossPTP_run (s c : Bool) (x : X) :
    (crossPTP CP ws p s c).run x = (Cat.crossProgram (ws.run x) s c (p.run x)).tokens := by
  simp [crossPTP, PlusCatalogue.crossProgram, CExpr.tokens]

/-- **The inverse crossing of a colour letter with a port.** -/
def crossPinvTP (s c : Bool) : Program X (List CToken) eX TB :=
  compT (tensT (cupT p) (tensT (idT (colourPortP CP ws s c)) (idT p)))
    (compT (tensT (idT p) (tensT (crossPTP CP ws (dualPortP p) s c) (idT p)))
      (tensT (idT p) (tensT (idT (colourPortP CP ws s c)) (capT p))))

@[simp] theorem crossPinvTP_run (s c : Bool) (x : X) :
    (crossPinvTP CP ws p s c).run x = (Cat.crossPinv (ws.run x) s c (p.run x)).tokens := by
  simp [crossPinvTP, PlusCatalogue.crossPinv, CExpr.tokens]

/-- **The crossing of a colour letter from the right of a port.** -/
def crossLeft1TP (s c : Bool) : Program X (List CToken) eX TB := crossPTP CP ws p s c

@[simp] theorem crossLeft1TP_run (s c : Bool) (x : X) :
    (crossLeft1TP CP ws p s c).run x = (Cat.crossLeft1 (ws.run x) s c (p.run x)).tokens := by
  simp [crossLeft1TP, PlusCatalogue.crossLeft1]

/-- **The crossing of a colour letter from the left of a port.** -/
def crossRight1TP (s c : Bool) : Program X (List CToken) eX TB := crossPinvTP CP ws p s c

@[simp] theorem crossRight1TP_run (s c : Bool) (x : X) :
    (crossRight1TP CP ws p s c).run x = (Cat.crossRight1 (ws.run x) s c (p.run x)).tokens := by
  simp [crossRight1TP, PlusCatalogue.crossRight1]

end Cross

end SymPlGH.Paper.Section14Record
