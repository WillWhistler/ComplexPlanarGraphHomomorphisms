module

public import SymPlGH.Even.Direct.Core.CoreFuseLoop
public import SymPlGH.Even.Direct.Core.CoreWriterOps

/-!
# The context of the fusion, its tables and its recipes as programs

Lemmas 14.20, 14.23 and 14.37 (Section 14): the payloads of the fusion are read off the
context of the fusion (`FCtx`) and the tables (`FuseTables`, `ScaleLedgers`). The accessors of the context are
programs on the context (`keyAddrProgram`, `crossAddrProgram`, `entryOfProgram`, `emptyAtProgram`, `ctxAddressProgram`, `paProgram`, `rowAddrProgram`, the
addresses of the fusion `letterAddrProgram`, `transCutProgram`, `transWordProgram`, `prodWordP`, and the transport `trProgram`), the tables
are fixed lookups (`vacLetterProgram`, `vacOfProgram`, `prodLP`, `prodAP`, `vacShoreProgram`, `strandOfProgram`, `adjointOfProgram`), and the
recipes of the fusion are programs on their parts (`idsEP`, `bendEP`, `bendInEP`, `bendOutEP`, `rotPastEP`,
`capAtEP`, `tauELP`, `currentSplitEP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run tableAddr tableAddrProgram tableAddrProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run optCaseE
  optCaseE_run addP addP_run isNatProgram isNatProgram_run)

/-! ## Encodings -/

/-- The encoding of an optional number. -/
abbrev optNB : BitEncoding (Option ℕ) := optionBitEncoding NB

/-- The encoding of a code of a key. -/
abbrev keyCodeB : BitEncoding KeyCode := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The encoding of a crossing entry with its address. -/
abbrev entryB : BitEncoding (ℕ × (ℕ × Bool)) := prodBitEncoding NB PortB

/-- **The encoding of the context of a fusion.** -/
abbrev fCtxBits : BitEncoding FCtx :=
  prodBitEncoding NB (prodBitEncoding (listBitEncoding keyCodeB) (prodBitEncoding nsB
    (prodBitEncoding (listBitEncoding entryB) (prodBitEncoding tabsLB (prodBitEncoding ribB nsB)))))

section Ledgers

variable (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ)

/-- **The encoding of a payload with the ledger of its scale.** -/
abbrev payLB : BitEncoding (PayL G k) :=
  prodBitEncoding exprBits (prodBitEncoding optNB (prodBitEncoding optNB (scalarLedgerBits G k)))

/-- The encoding of a node with its payload. -/
abbrev nodeLB : BitEncoding (NodeL G k) := prodBitEncoding (listBitEncoding PortB) (payLB G k)

/-- The encoding of a list of nodes. -/
abbrev nodesLB : BitEncoding (List (NodeL G k)) := listBitEncoding (nodeLB G k)

end Ledgers

/-! ## Lookups with keys of any encoding -/

section Lookup

variable {I : Type} {eI : BitEncoding I}

/-- **The first value of a key in a table**, or the default when the key is absent, for keys of any encoding. -/
def lookupGP {Kt V : Type} [BEq Kt] [LawfulBEq Kt] {eK : BitEncoding Kt} {eV : BitEncoding V}
    (k : Program I Kt eI eK) (tbl : Program I (List (Kt × V)) eI (listBitEncoding (prodBitEncoding eK eV)))
    (d : Program I V eI eV) : Program I V eI eV :=
  optCaseE ((firstOptionalValueForKey eK eV).comp (k.fanout (((mapFramedList (projectFirst eK eV)).comp tbl).fanout
    ((mapFramedList (projectSecond eK eV)).comp tbl)))) (projectFirst eV eI) d

/-- Running the program `lookupGP k tbl d` on `i` returns `((tbl.run i).lookup (k.run i)).getD
(d.run i)`. -/
@[simp] theorem lookupGP_run {Kt V : Type} [BEq Kt] [LawfulBEq Kt] {eK : BitEncoding Kt} {eV : BitEncoding V}
    (k : Program I Kt eI eK) (tbl : Program I (List (Kt × V)) eI (listBitEncoding (prodBitEncoding eK eV)))
    (d : Program I V eI eV) (i : I) :
    (lookupGP k tbl d).run i = ((tbl.run i).lookup (k.run i)).getD (d.run i) := by
  have h1 : (projectFirst eK eV).run = Prod.fst := funext fun _ => rfl
  have h2 : (projectSecond eK eV).run = Prod.snd := funext fun _ => rfl
  simp only [lookupGP, optCaseE_run, Program.comp_run, Program.fanout_run, mapFramedList_run,
    firstOptionalValueForKey_run, h1, h2, ← lookup_eq_getElem?_idxOf]
  cases (tbl.run i).lookup (k.run i) <;> rfl

end Lookup

/-! ## The accessors of the context -/

section Ctx

variable {I : Type} {eI : BitEncoding I} (c : Program I FCtx eI fCtxBits)

/-- The length of the program. -/
def ctxLenProgram : Program I ℕ eI NB := (projectFirst NB _).comp c

/-- The codes of the keys. -/
def ctxCodesProgram : Program I (List KeyCode) eI (listBitEncoding keyCodeB) :=
  (projectFirst _ _).comp ((projectSecond NB _).comp c)

/-- The addresses of the words of the keys. -/
def ctxAddrsProgram : Program I (List ℕ) eI nsB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond NB _).comp c))

/-- The crossing entries with their addresses. -/
def ctxEntriesProgram : Program I (List (ℕ × (ℕ × Bool))) eI (listBitEncoding entryB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond NB _).comp c)))

/-- The tables of the transports through the words. -/
def ctxTabsProgram : Program I (List (Tab × Tab)) eI tabsLB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond NB _).comp c))))

/-- The ribbon table. -/
def ctxRibsProgram : Program I (List (ℕ × ℕ)) eI ribB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond NB _).comp c)))))

/-- The lengths of the words of the program with its atoms. -/
def ctxLensProgram : Program I (List ℕ) eI nsB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond NB _).comp c)))))

/-- Running the program `ctxLenProgram c` on `i` returns `(c.run i).1`. -/
@[simp] theorem ctxLenProgram_run (i : I) : (ctxLenProgram c).run i = (c.run i).1 := rfl
/-- Running the program `ctxCodesProgram c` on `i` returns `(c.run i).2.1`. -/
@[simp] theorem ctxCodesProgram_run (i : I) : (ctxCodesProgram c).run i = (c.run i).2.1 := rfl
/-- Running the program `ctxAddrsProgram c` on `i` returns `(c.run i).2.2.1`. -/
@[simp] theorem ctxAddrsProgram_run (i : I) : (ctxAddrsProgram c).run i = (c.run i).2.2.1 := rfl
/-- Running the program `ctxEntriesProgram c` on `i` returns `(c.run i).2.2.2.1`. -/
@[simp] theorem ctxEntriesProgram_run (i : I) : (ctxEntriesProgram c).run i = (c.run i).2.2.2.1 := rfl
/-- Running the program `ctxTabsProgram c` on `i` returns `(c.run i).2.2.2.2.1`. -/
@[simp] theorem ctxTabsProgram_run (i : I) : (ctxTabsProgram c).run i = (c.run i).2.2.2.2.1 := rfl
/-- Running the program `ctxRibsProgram c` on `i` returns `(c.run i).2.2.2.2.2.1`. -/
@[simp] theorem ctxRibsProgram_run (i : I) : (ctxRibsProgram c).run i = (c.run i).2.2.2.2.2.1 := rfl
/-- Running the program `ctxLensProgram c` on `i` returns `(c.run i).2.2.2.2.2.2`. -/
@[simp] theorem ctxLensProgram_run (i : I) : (ctxLensProgram c).run i = (c.run i).2.2.2.2.2.2 := rfl

/-- A code of a key from its four fields. -/
def keyCodeP (a b d e : Program I ℕ eI NB) : Program I KeyCode eI keyCodeB := a.fanout (b.fanout (d.fanout e))

/-- Running the program `keyCodeP a b d e` on `i` returns `(a.run i, b.run i, d.run i, e.run i)`. -/
@[simp] theorem keyCodeP_run (a b d e : Program I ℕ eI NB) (i : I) :
    (keyCodeP a b d e).run i = (a.run i, b.run i, d.run i, e.run i) := rfl

/-- **The address of the word of a key code.** -/
def keyAddrProgram (kc : Program I KeyCode eI keyCodeB) : Program I ℕ eI NB :=
  getDP ((firstIndexFramedList keyCodeB).comp (kc.fanout (ctxCodesProgram c))) (ctxAddrsProgram c) 0

/-- Running the program `keyAddrProgram c kc` on `i` returns `(c.run i).keyAddr (kc.run i)`. -/
@[simp] theorem keyAddrProgram_run (kc : Program I KeyCode eI keyCodeB) (i : I) :
    (keyAddrProgram c kc).run i = (c.run i).keyAddr (kc.run i) := by
  simp only [keyAddrProgram, getDP_run, Program.comp_run, Program.fanout_run, firstIndexFramedList_run, ctxCodesProgram_run,
    ctxAddrsProgram_run]
  rfl

/-- The first field of a port. -/
def portFstProgram (q : Program I (ℕ × Bool) eI PortB) : Program I ℕ eI NB := (projectFirst NB BB).comp q

/-- The second field of a port. -/
def portSndProgram (q : Program I (ℕ × Bool) eI PortB) : Program I Bool eI BB := (projectSecond NB BB).comp q

/-- Running the program `portFstProgram q` on `i` returns `(q.run i).1`. -/
@[simp] theorem portFstProgram_run (q : Program I (ℕ × Bool) eI PortB) (i : I) : (portFstProgram q).run i = (q.run i).1 := rfl
/-- Running the program `portSndProgram q` on `i` returns `(q.run i).2`. -/
@[simp] theorem portSndProgram_run (q : Program I (ℕ × Bool) eI PortB) (i : I) : (portSndProgram q).run i = (q.run i).2 := rfl

/-- **The address of the word of a crossing entry.** -/
def crossAddrProgram (e : Program I (ℕ × Bool) eI PortB) : Program I ℕ eI NB :=
  ifProgram (portSndProgram e) (keyAddrProgram c (keyCodeP (natProgram 0) (portFstProgram e) (natProgram 0) (natProgram 0))) (portFstProgram e)

/-- Running the program `crossAddrProgram c e` on `i` returns `(c.run i).crossAddr (e.run i)`. -/
@[simp] theorem crossAddrProgram_run (e : Program I (ℕ × Bool) eI PortB) (i : I) :
    (crossAddrProgram c e).run i = (c.run i).crossAddr (e.run i) := by
  simp only [crossAddrProgram, ifProgram_run, portSndProgram_run, keyAddrProgram_run, keyCodeP_run, natProgram_run, portFstProgram_run]
  rfl

/-- **The crossing entry of an address.** -/
def entryOfProgram (x : Program I ℕ eI NB) : Program I (ℕ × Bool) eI PortB :=
  lookupDP x (ctxEntriesProgram c) (constant eI PortB (0, false))

/-- Running the program `entryOfProgram c x` on `i` returns `(c.run i).entryOf (x.run i)`. -/
@[simp] theorem entryOfProgram_run (x : Program I ℕ eI NB) (i : I) : (entryOfProgram c x).run i = (c.run i).entryOf (x.run i) := by
  simp only [entryOfProgram, lookupDP_run, ctxEntriesProgram_run, constant_run]
  rfl

/-- **Whether the word of the entry of an address is empty.** -/
def emptyAtProgram (x : Program I ℕ eI NB) : Program I Bool eI BB :=
  isNatProgram (getDP (portFstProgram (entryOfProgram c x)) (ctxLensProgram c) 0) 0

/-- Running the program `emptyAtProgram c x` on `i` returns `(c.run i).emptyAt (x.run i)`. -/
@[simp] theorem emptyAtProgram_run (x : Program I ℕ eI NB) (i : I) :
    (emptyAtProgram c x).run i = (c.run i).emptyAt (x.run i) := by
  simp only [emptyAtProgram, isNatProgram_run, getDP_run, portFstProgram_run, entryOfProgram_run, ctxLensProgram_run]
  rfl

/-- **The address of the word of a ribbon.** -/
def ctxAddressProgram (e : Program I ℕ eI NB) : Program I ℕ eI NB := tableAddrProgram.comp (e.fanout (ctxRibsProgram c))

/-- Running the program `ctxAddressProgram c e` on `i` returns `(c.run i).address (e.run i)`. -/
@[simp] theorem ctxAddressProgram_run (e : Program I ℕ eI NB) (i : I) :
    (ctxAddressProgram c e).run i = (c.run i).address (e.run i) := by
  simp only [ctxAddressProgram, Program.comp_run, Program.fanout_run, tableAddrProgram_run, ctxRibsProgram_run]
  rfl

/-- **The address of the word of a port.** -/
def paProgram (q : Program I (ℕ × Bool) eI PortB) : Program I ℕ eI NB :=
  crossAddrProgram c ((ctxAddressProgram c (portFstProgram q)).fanout (portSndProgram q))

/-- Running the program `paProgram c q` on `i` returns `(c.run i).pa (q.run i)`. -/
@[simp] theorem paProgram_run (q : Program I (ℕ × Bool) eI PortB) (i : I) : (paProgram c q).run i = (c.run i).pa (q.run i) := by
  simp only [paProgram, crossAddrProgram_run, Program.fanout_run, ctxAddressProgram_run, portFstProgram_run, portSndProgram_run]
  rfl

/-- **The address of the word of a row.** -/
def rowAddrProgram (j : Program I ℕ eI NB) : Program I ℕ eI NB := keyAddrProgram c (keyCodeP (natProgram 4) j (natProgram 0) (natProgram 0))

/-- Running the program `rowAddrProgram c j` on `i` returns `(c.run i).rowAddr (j.run i)`. -/
@[simp] theorem rowAddrProgram_run (j : Program I ℕ eI NB) (i : I) : (rowAddrProgram c j).run i = (c.run i).rowAddr (j.run i) := by
  simp only [rowAddrProgram, keyAddrProgram_run, keyCodeP_run, natProgram_run]
  rfl

/-- The address of the atom of a current. -/
def atomAddrProgram (vl : List ℕ) (M : Program I ℕ eI NB) : Program I ℕ eI NB :=
  addP (ctxLenProgram c) (ifProgram (memP M (constant eI nsB vl)) (addP (idxOfProgram M (constant eI nsB vl)) (natProgram 1)) (natProgram 0))

/-- Running the program `atomAddrProgram c vl M` on `i` returns `atomAddr (c.run i).1 vl (M.run i)`. -/
@[simp] theorem atomAddrProgram_run (vl : List ℕ) (M : Program I ℕ eI NB) (i : I) :
    (atomAddrProgram c vl M).run i = atomAddr (c.run i).1 vl (M.run i) := by
  simp only [atomAddrProgram, addP_run, ifProgram_run, memP_run, idxOfProgram_run, natProgram_run, constant_run, ctxLenProgram_run]
  unfold atomAddr
  by_cases h : M.run i ∈ vl
  · simp [h]
  · simp [h]

/-- The flag of a crossing entry as a number. -/
def bitNP (b : Program I Bool eI BB) : Program I ℕ eI NB := ifProgram b (natProgram 1) (natProgram 0)

/-- Running the program `bitNP b` on `i` returns `bitN (b.run i)`. -/
@[simp] theorem bitNP_run (b : Program I Bool eI BB) (i : I) : (bitNP b).run i = bitN (b.run i) := by
  simp only [bitNP, ifProgram_run, natProgram_run, bitN]

/-- **The address of the one-letter word of a current** (`FuseAddrs.letter`). -/
def letterAddrProgram (vl : List ℕ) (M : Program I ℕ eI NB) (b : Program I Bool eI BB) : Program I ℕ eI NB :=
  ifProgram b (keyAddrProgram c (keyCodeP (natProgram 0) (atomAddrProgram c vl M) (natProgram 0) (natProgram 0))) (atomAddrProgram c vl M)

/-- Running the program `letterAddrProgram c vl M b` on `i` returns `((c.run i).addrs vl).letter (M.run i)
(b.run i)`. -/
@[simp] theorem letterAddrProgram_run (vl : List ℕ) (M : Program I ℕ eI NB) (b : Program I Bool eI BB) (i : I) :
    (letterAddrProgram c vl M b).run i = ((c.run i).addrs vl).letter (M.run i) (b.run i) := by
  simp only [letterAddrProgram, ifProgram_run, keyAddrProgram_run, keyCodeP_run, natProgram_run, atomAddrProgram_run]
  rfl

/-- **The address of the cut of the transport of a current across the word at `x`** (`FuseAddrs.transCut`). -/
def transCutProgram (x M : Program I ℕ eI NB) : Program I ℕ eI NB :=
  keyAddrProgram c (keyCodeP (natProgram 1) (portFstProgram (entryOfProgram c x)) (bitNP (portSndProgram (entryOfProgram c x))) M)

/-- Running the program `transCutProgram c x M` on `i` returns `((c.run i).addrs vl).transCut (x.run i)
(M.run i)`. -/
theorem transCutProgram_run (vl : List ℕ) (x M : Program I ℕ eI NB) (i : I) :
    (transCutProgram c x M).run i = ((c.run i).addrs vl).transCut (x.run i) (M.run i) := by
  simp only [transCutProgram, keyAddrProgram_run, keyCodeP_run, natProgram_run, portFstProgram_run, portSndProgram_run, bitNP_run, entryOfProgram_run]
  rfl

/-- **The address of the transport word of a current across the word at `x`** (`FuseAddrs.transWord`). -/
def transWordProgram (x M : Program I ℕ eI NB) : Program I ℕ eI NB :=
  keyAddrProgram c (keyCodeP (natProgram 2) (portFstProgram (entryOfProgram c x)) (bitNP (portSndProgram (entryOfProgram c x))) M)

/-- Running the program `transWordProgram c x M` on `i` returns `((c.run i).addrs vl).transWord (x.run i)
(M.run i)`. -/
theorem transWordProgram_run (vl : List ℕ) (x M : Program I ℕ eI NB) (i : I) :
    (transWordProgram c x M).run i = ((c.run i).addrs vl).transWord (x.run i) (M.run i) := by
  simp only [transWordProgram, keyAddrProgram_run, keyCodeP_run, natProgram_run, portFstProgram_run, portSndProgram_run, bitNP_run, entryOfProgram_run]
  rfl

/-- **The address of the product word of two currents** (`FuseAddrs.prodWord`). -/
def prodWordP (L R : Program I ℕ eI NB) : Program I ℕ eI NB := keyAddrProgram c (keyCodeP (natProgram 3) L R (natProgram 0))

/-- Running the program `prodWordP c L R` on `i` returns `((c.run i).addrs vl).prodWord (L.run i)
(R.run i)`. -/
theorem prodWordP_run (vl : List ℕ) (L R : Program I ℕ eI NB) (i : I) :
    (prodWordP c L R).run i = ((c.run i).addrs vl).prodWord (L.run i) (R.run i) := by
  simp only [prodWordP, keyAddrProgram_run, keyCodeP_run, natProgram_run]
  rfl

/-- **The current after the word of a crossing entry**, read off the tables (`FCtx.tr`). -/
def trProgram (tab : FuseTables) (e : Program I (ℕ × Bool) eI PortB) (M : Program I ℕ eI NB) : Program I ℕ eI NB :=
  getDP (getDP (idxOfProgram M (constant eI nsB tab.currents))
    (ifProgram (portSndProgram e) ((projectSecond tabB tabB).comp (getDP (portFstProgram e) (ctxTabsProgram c) tab.wrap.idTabs))
      ((projectFirst tabB tabB).comp (getDP (portFstProgram e) (ctxTabsProgram c) tab.wrap.idTabs))) 0)
    (constant eI nsB tab.currents) 0

/-- Running the program `trProgram c tab e M` on `i` returns `(c.run i).tr tab (e.run i) (M.run i)`. -/
@[simp] theorem trProgram_run (tab : FuseTables) (e : Program I (ℕ × Bool) eI PortB) (M : Program I ℕ eI NB) (i : I) :
    (trProgram c tab e M).run i = (c.run i).tr tab (e.run i) (M.run i) := by
  simp only [trProgram, getDP_run, idxOfProgram_run, constant_run, ifProgram_run, portSndProgram_run, portFstProgram_run, ctxTabsProgram_run,
    Program.comp_run]
  rfl

end Ctx

/-! ## The tables -/

section Tables

variable (tab : FuseTables) {I : Type} {eI : BitEncoding I}

/-- **The current of a vacuum** (`FuseTables.letterOf`). -/
def vacLetterProgram (ω : Program I ℕ eI NB) : Program I ℕ eI NB :=
  lookupDP ω (constant eI (listBitEncoding (prodBitEncoding NB NB)) tab.vacLetter) (natProgram 0)

/-- Running the program `vacLetterProgram tab ω` on `i` returns `tab.letterOf (ω.run i)`. -/
@[simp] theorem vacLetterProgram_run (ω : Program I ℕ eI NB) (i : I) : (vacLetterProgram tab ω).run i = tab.letterOf (ω.run i) := by
  simp [vacLetterProgram, FuseTables.letterOf]

/-- **The vacuum of a current** (`FuseTables.vacOf`). -/
def vacOfProgram (M : Program I ℕ eI NB) : Program I ℕ eI NB :=
  lookupDP M (constant eI (listBitEncoding (prodBitEncoding NB NB)) tab.vacuumOf) (natProgram 0)

/-- Running the program `vacOfProgram tab M` on `i` returns `tab.vacOf (M.run i)`. -/
@[simp] theorem vacOfProgram_run (M : Program I ℕ eI NB) (i : I) : (vacOfProgram tab M).run i = tab.vacOf (M.run i) := by
  simp [vacOfProgram, FuseTables.vacOf]

/-- **The product current of two currents** (`FuseTables.prodL`). -/
def prodLP (L R : Program I ℕ eI NB) : Program I ℕ eI NB :=
  lookupGP (eK := prodBitEncoding NB NB) (L.fanout R)
    (constant eI (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)) tab.productLetter) (natProgram 0)

/-- Running the program `prodLP tab L R` on `i` returns `tab.prodL (L.run i) (R.run i)`. -/
@[simp] theorem prodLP_run (L R : Program I ℕ eI NB) (i : I) :
    (prodLP tab L R).run i = tab.prodL (L.run i) (R.run i) := by
  simp [prodLP, FuseTables.prodL]

/-- **The label of the adjoint product of two currents** (`FuseTables.prodA`). -/
def prodAP (L R : Program I ℕ eI NB) : Program I ℕ eI NB :=
  lookupGP (eK := prodBitEncoding NB NB) (L.fanout R)
    (constant eI (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)) tab.productAdjoint) (natProgram 0)

/-- Running the program `prodAP tab L R` on `i` returns `tab.prodA (L.run i) (R.run i)`. -/
@[simp] theorem prodAP_run (L R : Program I ℕ eI NB) (i : I) :
    (prodAP tab L R).run i = tab.prodA (L.run i) (R.run i) := by
  simp [prodAP, FuseTables.prodA]

/-- **The shore of a vacuum** (`vacShore`). -/
def vacShoreProgram (ω : Program I ℕ eI NB) : Program I Bool eI BB := memP ω (constant eI nsB tab.vacT)

/-- Running the program `vacShoreProgram tab ω` on `i` returns `vacShore tab (ω.run i)`. -/
@[simp] theorem vacShoreProgram_run (ω : Program I ℕ eI NB) (i : I) : (vacShoreProgram tab ω).run i = vacShore tab (ω.run i) := by
  simp only [vacShoreProgram, vacShore, memP_run, constant_run]
  exact decide_eq_decide.mpr Iff.rfl

end Tables

section LedgerTables

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)
  {I : Type} {eI : BitEncoding I}

/-- **The ledger of the strand scale of a current at a shore** (`ScaleLedgers.strandOf`). -/
def strandOfProgram (s : Program I Bool eI BB) (M : Program I ℕ eI NB) :
    Program I (ScalarLedger G k) eI (scalarLedgerBits G k) :=
  lookupGP (eK := prodBitEncoding BB NB) (s.fanout M)
    (constant eI (listBitEncoding (prodBitEncoding (prodBitEncoding BB NB) (scalarLedgerBits G k))) lt.strand)
    (constant eI (scalarLedgerBits G k) 1)

/-- Running the program `strandOfProgram lt s M` on `i` returns `lt.strandOf (s.run i) (M.run i)`. -/
@[simp] theorem strandOfProgram_run (s : Program I Bool eI BB) (M : Program I ℕ eI NB) (i : I) :
    (strandOfProgram lt s M).run i = lt.strandOf (s.run i) (M.run i) := by
  simp [strandOfProgram, ScaleLedgers.strandOf]

/-- **The ledger of the adjoint product scale of two currents** (`ScaleLedgers.adjointOf`). -/
def adjointOfProgram (L R : Program I ℕ eI NB) : Program I (ScalarLedger G k) eI (scalarLedgerBits G k) :=
  lookupGP (eK := prodBitEncoding NB NB) (L.fanout R)
    (constant eI (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) (scalarLedgerBits G k))) lt.adjoint)
    (constant eI (scalarLedgerBits G k) 1)

/-- Running the program `adjointOfProgram lt L R` on `i` returns `lt.adjointOf (L.run i) (R.run i)`. -/
@[simp] theorem adjointOfProgram_run (L R : Program I ℕ eI NB) (i : I) :
    (adjointOfProgram lt L R).run i = lt.adjointOf (L.run i) (R.run i) := by
  simp [adjointOfProgram, ScaleLedgers.adjointOf]

/-- The product of two ledgers. -/
def ledMulProgram (a b : Program I (ScalarLedger G k) eI (scalarLedgerBits G k)) :
    Program I (ScalarLedger G k) eI (scalarLedgerBits G k) :=
  multiplyLedgerProgram.comp (a.fanout b)

/-- Running the program `ledMulProgram a b` on `i` returns `a.run i * b.run i`. -/
@[simp] theorem ledMulProgram_run (a b : Program I (ScalarLedger G k) eI (scalarLedgerBits G k)) (i : I) :
    (ledMulProgram a b).run i = a.run i * b.run i := by
  simp [ledMulProgram]

/-- The inverse of a ledger. -/
def ledInvProgram (a : Program I (ScalarLedger G k) eI (scalarLedgerBits G k)) :
    Program I (ScalarLedger G k) eI (scalarLedgerBits G k) :=
  divideLedgerProgram.comp ((constant eI (scalarLedgerBits G k) 1).fanout a)

/-- Running the program `ledInvProgram a` on `i` returns `(a.run i)⁻¹`. -/
@[simp] theorem ledInvProgram_run (a : Program I (ScalarLedger G k) eI (scalarLedgerBits G k)) (i : I) :
    (ledInvProgram a).run i = (a.run i)⁻¹ := by
  simp [ledInvProgram]

end LedgerTables

/-! ## The recipes of the fusion -/

/-- The serialization of the identities on `as` is one token `(1, a, 0, 0)` per address `a`, then
    the token `(1, e₀, 0, 0)`, then one token `(5, 0, 0, 0)` per address. -/
theorem serialize_idsE (e₀ : ℕ) : ∀ as : List ℕ,
    (idsE e₀ as).serialize = as.map (fun a => ((1, a, 0, 0) : Token)) ++ [(1, e₀, 0, 0)] ++
      List.replicate as.length (5, 0, 0, 0)
  | [] => rfl
  | a :: as => by
    simp only [idsE, Expr.serialize, serialize_idsE e₀ as, List.map_cons, List.length_cons, List.replicate_succ']
    simp

section Recipes

variable {I : Type} {eI : BitEncoding I}

/-- **The identity of a list of words** (`idsE`). -/
def idsEP (e₀ : Program I ℕ eI NB) (as : Program I (List ℕ) eI nsB) : Program I Expr eI exprBits :=
  exprOfTokensProgram (appP (appP (mapWithProgram as (tokP (natProgram 1) (entProgram NB) (natProgram 0) (natProgram 0)))
      (singleProgram (tokP (natProgram 1) e₀ (natProgram 0) (natProgram 0))))
    (mapWithProgram as (constant _ tokenBits ((5, 0, 0, 0) : Token))))
    (fun i => idsE (e₀.run i) (as.run i)) fun i => by
      rw [serialize_idsE]
      simp [List.map_const']

/-- Running the program `idsEP e₀ as` on `i` returns `idsE (e₀.run i) (as.run i)`. -/
@[simp] theorem idsEP_run (e₀ : Program I ℕ eI NB) (as : Program I (List ℕ) eI nsB) (i : I) :
    (idsEP e₀ as).run i = idsE (e₀.run i) (as.run i) := rfl

/-- **A state bent into a map** (`bendE`). -/
def bendEP (e₀ s₁ : Program I ℕ eI NB) (is os : Program I (List ℕ) eI nsB) (β : Program I Expr eI exprBits) :
    Program I Expr eI exprBits :=
  exprCompProgram (exprTensorProgram (idsEP e₀ is) β) (exprTensorProgram (exprCapProgram s₁) (idsEP e₀ os))

/-- Running the program `bendEP e₀ s₁ is os β` on `i` returns `bendE (e₀.run i) (s₁.run i) (is.run
i) (os.run i) (β.run i)`. -/
@[simp] theorem bendEP_run (e₀ s₁ : Program I ℕ eI NB) (is os : Program I (List ℕ) eI nsB)
    (β : Program I Expr eI exprBits) (i : I) :
    (bendEP e₀ s₁ is os β).run i = bendE (e₀.run i) (s₁.run i) (is.run i) (os.run i) (β.run i) := rfl

/-- **The last input letter of a map bent to the end of its output** (`bendInE`). -/
def bendInEP (e₀ c d : Program I ℕ eI NB) (us : Program I (List ℕ) eI nsB) (g : Program I Expr eI exprBits) :
    Program I Expr eI exprBits :=
  exprCompProgram (exprTensorProgram (idsEP e₀ us) (exprCupProgram c)) (exprTensorProgram g (exprIdProgram d))

/-- Running the program `bendInEP e₀ c d us g` on `i` returns `bendInE (e₀.run i) (c.run i) (d.run
i) (us.run i) (g.run i)`. -/
@[simp] theorem bendInEP_run (e₀ c d : Program I ℕ eI NB) (us : Program I (List ℕ) eI nsB)
    (g : Program I Expr eI exprBits) (i : I) :
    (bendInEP e₀ c d us g).run i = bendInE (e₀.run i) (c.run i) (d.run i) (us.run i) (g.run i) := rfl

/-- **The first output letter of a map bent to the front of its input** (`bendOutE`). -/
def bendOutEP (e₀ c d : Program I ℕ eI NB) (vs : Program I (List ℕ) eI nsB) (f : Program I Expr eI exprBits) :
    Program I Expr eI exprBits :=
  exprCompProgram (exprTensorProgram (exprIdProgram d) f) (exprTensorProgram (exprCapProgram c) (idsEP e₀ vs))

/-- Running the program `bendOutEP e₀ c d vs f` on `i` returns `bendOutE (e₀.run i) (c.run i) (d.run
i) (vs.run i) (f.run i)`. -/
@[simp] theorem bendOutEP_run (e₀ c d : Program I ℕ eI NB) (vs : Program I (List ℕ) eI nsB)
    (f : Program I Expr eI exprBits) (i : I) :
    (bendOutEP e₀ c d vs f).run i = bendOutE (e₀.run i) (c.run i) (d.run i) (vs.run i) (f.run i) := rfl

/-- **The rotation of the first output word of a map past its input** (`rotPastE`). -/
def rotPastEP (e₀ a a' : Program I ℕ eI NB) (us rs : Program I (List ℕ) eI nsB) (T J : Program I Expr eI exprBits) :
    Program I Expr eI exprBits :=
  exprCompProgram (exprCompProgram (exprCompProgram (exprTensorProgram (idsEP e₀ us) (exprCupProgram a')) (exprTensorProgram T (exprIdProgram a)))
      (exprTensorProgram (exprIdProgram a') (exprTensorProgram J (exprIdProgram a))))
    (exprTensorProgram (exprCapProgram a) (exprTensorProgram (idsEP e₀ rs) (exprIdProgram a)))

/-- Running the program `rotPastEP e₀ a a' us rs T J` on `i` returns the value of `rotPastE` given
in the statement. -/
@[simp] theorem rotPastEP_run (e₀ a a' : Program I ℕ eI NB) (us rs : Program I (List ℕ) eI nsB)
    (T J : Program I Expr eI exprBits) (i : I) :
    (rotPastEP e₀ a a' us rs T J).run i =
      rotPastE (e₀.run i) (a.run i) (a'.run i) (us.run i) (rs.run i) (T.run i) (J.run i) := rfl

/-- **A cap of two adjacent ports of a node** (`capAtE`). -/
def capAtEP (e₀ a' : Program I ℕ eI NB) (ls rs : Program I (List ℕ) eI nsB) (J : Program I Expr eI exprBits) :
    Program I Expr eI exprBits :=
  exprCompProgram J (exprTensorProgram (idsEP e₀ ls) (exprTensorProgram (exprCapProgram a') (idsEP e₀ rs)))

/-- Running the program `capAtEP e₀ a' ls rs J` on `i` returns `capAtE (e₀.run i) (a'.run i) (ls.run
i) (rs.run i) (J.run i)`. -/
@[simp] theorem capAtEP_run (e₀ a' : Program I ℕ eI NB) (ls rs : Program I (List ℕ) eI nsB)
    (J : Program I Expr eI exprBits) (i : I) :
    (capAtEP e₀ a' ls rs J).run i = capAtE (e₀.run i) (a'.run i) (ls.run i) (rs.run i) (J.run i) := rfl

/-- A list of two numbers. -/
def pairListP (x y : Program I ℕ eI NB) : Program I (List ℕ) eI nsB := appP (singleProgram x) (singleProgram y)

/-- Running the program `pairListP x y` on `i` returns `[x.run i, y.run i]`. -/
@[simp] theorem pairListP_run (x y : Program I ℕ eI NB) (i : I) : (pairListP x y).run i = [x.run i, y.run i] := by
  simp [pairListP]

/-- **The bent transport of a current** (`tauEL`). -/
def tauELP (tab : FuseTables) (e₀ x a b c' m c'' m' : Program I ℕ eI NB) : Program I Expr eI exprBits :=
  bendOutEP e₀ c'' m' (pairListP x m) (bendInEP e₀ c' m (singleProgram x) (exprCouponProgram (natProgram tab.transportLabel) a b))

/-- Running the program `tauELP tab e₀ x a b c' m c'' m'` on `i` returns the value of `tauEL` given
in the statement. -/
@[simp] theorem tauELP_run (tab : FuseTables) (e₀ x a b c' m c'' m' : Program I ℕ eI NB) (i : I) :
    (tauELP tab e₀ x a b c' m c'' m').run i =
      tauEL tab (e₀.run i) (x.run i) (a.run i) (b.run i) (c'.run i) (m.run i) (c''.run i) (m'.run i) := by
  simp [tauELP, tauEL]

/-- **The splitting of a current** (`currentSplitE`). -/
def currentSplitEP (e₀ c s₁ pw l r lab : Program I ℕ eI NB) : Program I Expr eI exprBits :=
  bendEP e₀ s₁ (singleProgram c) (pairListP l r) (exprCouponProgram lab e₀ pw)

/-- Running the program `currentSplitEP e₀ c s₁ pw l r lab` on `i` returns the value of
`ReplayTable.currentSplitE` given in the statement. -/
@[simp] theorem currentSplitEP_run (e₀ c s₁ pw l r lab : Program I ℕ eI NB) (i : I) :
    (currentSplitEP e₀ c s₁ pw l r lab).run i =
      ReplayTable.currentSplitE (e₀.run i) (c.run i) (s₁.run i) (pw.run i) (l.run i) (r.run i) (lab.run i) := by
  simp [currentSplitEP, ReplayTable.currentSplitE]

end Recipes

end SymPlGH.Record.Direct.CoreProg
