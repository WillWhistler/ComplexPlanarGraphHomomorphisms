module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivValueListP
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesProg
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoExprParts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripValP

/-!
# The values of the input nodes of the transports, printed (Section 14.10, Lemma 14.46; Lemma
14.37)

The value of an input node of a transport of the evaluation expression (`Record.privInVal`) is a program on the
address, the record and the text tuple (`privInValP`): the word node of the block of the address and the port of its
table are read off the tokens of the evaluation expression, the left node of the concatenation at that port and its
length off the erased decorated program with the copies, the leaf of the word node of `D⁺` at the same site off the
site map (`privSiteP`), and the values off the full context (`srcValMP`, `srcValYP`). It prints the value at every
record whose parts are printed (`privInValP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB WPB ifProgram ifProgram_run optCase optCase_run wordNodeCodeProgram
  wordNodeCodeProgram_run eraseProgram eraseProgram_run CodeB)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run subP subP_run tokensP
  tokensP_run ltP ltP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL dlL : ℕ → Bool)
  {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (varOf : ℕ → ℕ)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)
  (p0cP : Program Record DecoProgram recordData decoProgramBits)
  (evP : Program Record (CExpr P.R.signature) recordData compressBits)
  (privWT pubWT : Program Record (List (ℕ × ℕ × CToken × CToken)) recordData (listBitEncoding WTTB))
  (fc : Program (Record × List (Fin d)) (FC G (RT.Perms ⋊[actHom hτ.act hτ.mul] G))
    (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))) (fcB G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)))
  (nP : Program Record ℕ recordData NB)

set_option hygiene false in
local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G
set_option hygiene false in
local notation "ZB" => prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d)))
set_option hygiene false in
local notation "SZB" => prodBitEncoding wTB (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))

/-- The record of an address with a text tuple. -/
def inRecP : Program (ℕ × (Record × List (Fin d))) Record ZB recordData :=
  (projectFirst recordData (listBitEncoding (finBitEncoding d))).comp
    (projectSecond NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))

@[simp] theorem inRecP_run (h : ℕ) (r : Record) (y : List (Fin d)) : (inRecP (d := d)).run (h, (r, y)) = r := rfl

/-- The erased decorated program with the copies, at an address with a text tuple. -/
def inEP : Program (ℕ × (Record × List (Fin d))) WordProgram ZB WPB := eraseProgram.comp (p0cP.comp inRecP)

/-- The offset in the block of the input nodes, at an address with a text tuple. -/
def inIP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB :=
  subP (projectFirst NB _) ((lengthProgram p0cP).comp inRecP)

/-- The word node of the block of an address. -/
def inUP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB :=
  (projectFirst NB NB).comp (naturalDivMod.comp ((inIP p0cP).fanout (natProgram 5)))

/-- The node of the block of an address. -/
def inJP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB :=
  (projectSecond NB NB).comp (naturalDivMod.comp ((inIP p0cP).fanout (natProgram 5)))

/-- The port of the table at the word node of the block of an address. -/
def inPortP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB :=
  optCase (findP ((wordToksP (tokensP.comp evP)).comp inRecP)
      (eqNatP ((projectFirst NB _).comp (projectFirst wTB ZB)) ((inUP p0cP).comp (projectSecond wTB ZB))) dfltW)
    dfltW ((projectFirst NB BB).comp ((projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
      ((projectSecond NB _).comp ((projectSecond NB _).comp (projectFirst wTB ZB)))))))
    (natProgram 0)

/-- The code of the node at the port of the table. -/
def inCgP : Program (ℕ × (Record × List (Fin d))) (ℕ × ℕ × ℕ) ZB CodeB :=
  wordNodeCodeProgram.comp (getDP (inPortP p0cP evP) (inEP p0cP) WordNode.empty)

/-- The left node of the concatenation at the port of the table. -/
def inXP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB :=
  (projectFirst NB NB).comp ((projectSecond NB _).comp (inCgP p0cP evP))

/-- The length of the left word of the concatenation at the port of the table. -/
def inNP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB :=
  getDP (inXP p0cP evP) (wordLensProgram.comp (inEP p0cP)) 0

/-- The code of the left node. -/
def inCxP : Program (ℕ × (Record × List (Fin d))) (ℕ × ℕ × ℕ) ZB CodeB :=
  wordNodeCodeProgram.comp (getDP (inXP p0cP evP) (inEP p0cP) WordNode.empty)

/-- The flattened node read by the left node. -/
def inQP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB :=
  ifProgram (ltP (inXP p0cP evP) (nP.comp inRecP)) (inXP p0cP evP)
    (ifProgram (isNatProgram ((projectFirst NB _).comp (inCxP p0cP evP)) 4)
      ((projectFirst NB NB).comp ((projectSecond NB _).comp (inCxP p0cP evP))) (inXP p0cP evP))

/-- Whether the left node reads the flattened node through its dual. -/
def inBP : Program (ℕ × (Record × List (Fin d))) Bool ZB BB :=
  ifProgram (ltP (inXP p0cP evP) (nP.comp inRecP)) (constant _ BB false)
    (isNatProgram ((projectFirst NB _).comp (inCxP p0cP evP)) 4)

/-- The full context at an address with a text tuple. -/
def inFcP := fc.comp (projectSecond NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding d))))

@[simp] theorem inFcP_run (h : ℕ) (r : Record) (y : List (Fin d)) :
    (inFcP TL hτ fc).run (h, (r, y)) = fc.run (r, y) := rfl

/-- The code of the node of `D⁺` read by the left node. -/
def inQcP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB :=
  (projectFirst NB _).comp (wordNodeCodeProgram.comp
    (getDP (inQP p0cP evP nP) ((projectFirst _ _).comp (fCc (inFcP TL hτ fc))) WordNode.empty))

/-- The value of the chain to the source letter `kP` at the leaf of the site. -/
def inMP (kP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB) :
    Program ((ℕ × ℕ × CToken) × (ℕ × (Record × List (Fin d)))) VG SZB (valB VG) :=
  srcValMP (fSr ((inFcP TL hτ fc).comp (projectSecond wTB ZB))) TL hτ letterP letter_run
    (((projectFirst NB _).comp ((projectSecond NB _).comp (projectFirst wTB ZB))).fanout (kP.comp (projectSecond wTB ZB)))
    ((inFcP TL hτ fc).comp (projectSecond wTB ZB))

/-- The member of the direct occurrence of the port read by the left node, at the leaf of the site. -/
def inYP : Program ((ℕ × ℕ × CToken) × (ℕ × (Record × List (Fin d)))) VG SZB (valB VG) :=
  srcValYP TL hτ letterP letter_run ((projectFirst NB _).comp ((projectSecond NB _).comp (projectFirst wTB ZB)))
    (((inQP p0cP evP nP).comp (projectSecond wTB ZB)).fanout ((inBP p0cP evP nP).comp (projectSecond wTB ZB)))
    ((inFcP TL hτ fc).comp (projectSecond wTB ZB))

/-- The decorations of the letter of the left node, read in the decorated program with the copies. -/
def inDecosP : Program (ℕ × (Record × List (Fin d))) (List ℕ) ZB (listBitEncoding NB) :=
  (projectSecond (prodBitEncoding NB NB) (listBitEncoding NB)).comp ((projectSecond PB _).comp
    (decoLetterP (p0cP.comp inRecP) (inXP p0cP evP) (natProgram 0)))

/-- **The value of a name of a flattened node at the travelling word**: the member of the direct occurrence of its
port times the product of the values of the decorations of the letter of the left node. -/
def inYDP (dvP : Program (Record × List (Fin d)) (List VG) (prodBitEncoding recordData
      (listBitEncoding (finBitEncoding d))) (listBitEncoding (valB VG))) :
    Program ((ℕ × ℕ × CToken) × (ℕ × (Record × List (Fin d)))) VG SZB (valB VG) :=
  (mulFinP (V := VG)).comp ((inYP TL hτ letterP letter_run p0cP evP fc nP).fanout
    ((decoProdP TL hτ (dvP.comp (projectSecond NB _)) (inDecosP p0cP evP)).comp (projectSecond wTB ZB)))

theorem inYDP_run (dvP : Program (Record × List (Fin d)) (List VG) (prodBitEncoding recordData
      (listBitEncoding (finBitEncoding d))) (listBitEncoding (valB VG))) (a : ℕ × ℕ × CToken)
    (z : ℕ × (Record × List (Fin d))) :
    (inYDP TL hτ letterP letter_run p0cP evP fc nP dvP).run (a, z) =
      (inYP TL hτ letterP letter_run p0cP evP fc nP).run (a, z) *
        (decoProdP TL hτ (dvP.comp (projectSecond NB _)) (inDecosP p0cP evP)).run z := by
  unfold inYDP
  rw [Program.comp_run, mulFinP_run, Program.fanout_run, Program.comp_run, projectSecond_run]

/-- **The value of an input node of a transport** (`Record.privInVal`), as a program on the address, the record and
the text tuple. -/
def privInValP (dvP : Program (Record × List (Fin d)) (List VG) (prodBitEncoding recordData
      (listBitEncoding (finBitEncoding d))) (listBitEncoding (valB VG))) :
    Program (ℕ × (Record × List (Fin d))) VG ZB (valB VG) :=
  let sec : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB → Program ((ℕ × ℕ × CToken) × (ℕ × (Record × List (Fin d))))
      ℕ SZB NB := fun p => p.comp (projectSecond wTB ZB)
  optCase ((privSiteP privWT pubWT).comp (((inUP p0cP).fanout ((natProgram 0).fanout
      (constant _ ctokenBits (0, 0, (0, false), (0, false))))).fanout inRecP)) dfltW
    (ifProgram (isNatProgram (sec ((projectFirst NB _).comp (inCgP p0cP evP))) 3)
      (ifProgram (isNatProgram (sec (inJP p0cP)) 3) (inMP TL hτ letterP letter_run fc (inNP p0cP evP))
        (ifProgram (isNatProgram (sec (inJP p0cP)) 1)
          (ifProgram (isNatProgram (sec (inNP p0cP evP)) 1)
            (ifProgram (isNatProgram (sec (inQcP TL hτ p0cP evP fc nP)) 1) (inMP TL hτ letterP letter_run fc (natProgram 0))
              (ifProgram (isNatProgram (sec (inQcP TL hτ p0cP evP fc nP)) 2)
                (inMP TL hτ letterP letter_run fc (natProgram 0))
                (inYDP TL hτ letterP letter_run p0cP evP fc nP dvP)))
            (ifProgram (isNatProgram (sec (inQcP TL hτ p0cP evP fc nP)) 1) (constant _ _ 1)
              (ifProgram (isNatProgram (sec (inQcP TL hτ p0cP evP fc nP)) 2) (constant _ _ 1)
                (inYP TL hτ letterP letter_run p0cP evP fc nP))))
          (constant _ _ 1)))
      (constant _ _ 1))
    (constant _ _ 1)

/-! ## The run equation -/

section Run

variable (r : Record) (y : List (Fin d)) (h : ℕ)
  (hp0c : p0cP.run r = Record.privP0C Cat Ev wl K starts slL dlL varOf r)
  (hev : evP.run r = (Record.evalWith Cat Ev K starts r).2)
  (hfc : fc.run (r, y) = Record.fullCtx Cat K TL hτ code r y)
  (hn0 : nP.run r = Cat.n0 r.program)

include hp0c in
theorem inIP_run : (inIP p0cP).run (h, (r, y)) = h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length := by
  simp [inRecP_run, inIP, subP_run, Program.comp_run, lengthProgram_run, projectFirst_run, projectSecond_run, hp0c]

include hp0c in
theorem inUP_run :
    (inUP p0cP).run (h, (r, y)) = (h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) / 5 := by
  simp only [inRecP_run, inEP, inUP, Program.comp_run, Program.fanout_run, naturalDivMod_run, natProgram_run, projectFirst_run]
  rw [inIP_run Cat Ev wl K starts slL dlL varOf p0cP r y h hp0c]

include hp0c in
theorem inJP_run :
    (inJP p0cP).run (h, (r, y)) = (h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) % 5 := by
  simp only [inRecP_run, inEP, inJP, Program.comp_run, Program.fanout_run, naturalDivMod_run, natProgram_run, projectSecond_run]
  rw [inIP_run Cat Ev wl K starts slL dlL varOf p0cP r y h hp0c]

include hp0c hev in
theorem inPortP_run :
    (inPortP p0cP evP).run (h, (r, y)) = Record.privInPort Cat Ev K starts r
      ((h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) / 5) := by
  unfold inPortP Record.privInPort
  rw [optCase_run, findP_run]
  simp only [inRecP_run, inEP, Program.comp_run, wordToksP_run, tokensP_run, hev, eqNatP_run, projectFirst_run, projectSecond_run,
    inUP, inIP, subP_run, lengthProgram_run, naturalDivMod_run, natProgram_run, Program.fanout_run, hp0c]
  cases (wordToksFrom (Record.evalWith Cat Ev K starts r).2.tokens 0 0).find?
      (fun a => decide (a.1 = (h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) / 5)) with
  | none => simp [natProgram_run]
  | some e => simp [projectFirst_run, projectSecond_run]

include hp0c hev in
theorem inCgP_run :
    (inCgP p0cP evP).run (h, (r, y)) = SymPlGH.Record.Direct.wordNodeCode
      ((eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).getD (Record.privInPort Cat Ev K starts r
        ((h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) / 5)) .empty) := by
  simp only [inRecP_run, inEP, inCgP, Program.comp_run, getDP_run, wordNodeCodeProgram_run, eraseProgram_run, projectFirst_run,
    projectSecond_run, hp0c, inPortP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev]

set_option hygiene false in
local notation "𝐄𝐂" => eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)
set_option hygiene false in
local notation "𝐂𝐆" => SymPlGH.Record.Direct.wordNodeCode ((𝐄𝐂).getD (Record.privInPort Cat Ev K starts r
  ((h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) / 5)) .empty)
set_option hygiene false in
local notation "𝐂𝐗" => SymPlGH.Record.Direct.wordNodeCode ((𝐄𝐂).getD (𝐂𝐆).2.1 .empty)
set_option hygiene false in
local notation "𝐐𝐐" => if (𝐂𝐆).2.1 < Cat.n0 r.program then (𝐂𝐆).2.1 else if (𝐂𝐗).1 = 4 then (𝐂𝐗).2.1 else (𝐂𝐆).2.1
set_option hygiene false in
local notation "𝐁𝐁" => if (𝐂𝐆).2.1 < Cat.n0 r.program then false else decide ((𝐂𝐗).1 = 4)

include hp0c hev in
theorem inXP_run : (inXP p0cP evP).run (h, (r, y)) = (𝐂𝐆).2.1 := by
  show ((inCgP p0cP evP).run (h, (r, y))).2.1 = _
  rw [inCgP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev]

include hp0c hev in
theorem inNP_run : (inNP p0cP evP).run (h, (r, y)) = ((𝐄𝐂).word (𝐂𝐆).2.1).length := by
  have e : (inNP p0cP evP).run (h, (r, y)) =
      (wordLens (eraseDecorated (p0cP.run r))).getD ((inXP p0cP evP).run (h, (r, y))) 0 := by
    simp only [inRecP_run, inEP, inNP, getDP_run, Program.comp_run, wordLensProgram_run, eraseProgram_run, projectFirst_run,
      projectSecond_run]
  rw [e, inXP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev, hp0c, word_length]

include hp0c hev in
theorem inCxP_run : (inCxP p0cP evP).run (h, (r, y)) = 𝐂𝐗 := by
  have e : (inCxP p0cP evP).run (h, (r, y)) =
      SymPlGH.Record.Direct.wordNodeCode ((eraseDecorated (p0cP.run r)).getD ((inXP p0cP evP).run (h, (r, y)))
        .empty) := by
    simp only [inRecP_run, inEP, inCxP, getDP_run, Program.comp_run, wordNodeCodeProgram_run, eraseProgram_run, projectFirst_run,
      projectSecond_run]
  rw [e, inXP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev, hp0c]

include hp0c hev hn0 in
theorem inQP_run : (inQP p0cP evP nP).run (h, (r, y)) = 𝐐𝐐 := by
  have e : (inQP p0cP evP nP).run (h, (r, y)) = if (inXP p0cP evP).run (h, (r, y)) < nP.run r then
      (inXP p0cP evP).run (h, (r, y)) else if ((inCxP p0cP evP).run (h, (r, y))).1 = 4 then
      ((inCxP p0cP evP).run (h, (r, y))).2.1 else (inXP p0cP evP).run (h, (r, y)) := by
    unfold inQP
    simp only [ifProgram_run, isNatProgram_run, ltP_run, Program.comp_run, inRecP_run, projectFirst_run,
      projectSecond_run]
    by_cases h1 : (inXP p0cP evP).run (h, (r, y)) < nP.run r
    · simp [h1]
    · by_cases h2 : ((inCxP p0cP evP).run (h, (r, y))).1 = 4 <;> simp [h1, h2]
  rw [e, inCxP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev,
    inXP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev, hn0]

include hp0c hev hn0 in
theorem inBP_run : (inBP p0cP evP nP).run (h, (r, y)) = 𝐁𝐁 := by
  have e : (inBP p0cP evP nP).run (h, (r, y)) = if (inXP p0cP evP).run (h, (r, y)) < nP.run r then false
      else decide (((inCxP p0cP evP).run (h, (r, y))).1 = 4) := by
    unfold inBP
    simp only [ifProgram_run, isNatProgram_run, ltP_run, Program.comp_run, inRecP_run, constant_run,
      projectFirst_run]
    by_cases h1 : (inXP p0cP evP).run (h, (r, y)) < nP.run r <;> simp [h1] <;> congr
  rw [e, inCxP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev,
    inXP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev, hn0]

include hp0c hev hfc hn0 in
theorem inQcP_run : (inQcP TL hτ p0cP evP fc nP).run (h, (r, y)) =
    (SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD
      (𝐐𝐐) .empty)).1 := by
  have e : (inQcP TL hτ p0cP evP fc nP).run (h, (r, y)) = (SymPlGH.Record.Direct.wordNodeCode
      ((fc.run (r, y)).1.2.2.1.getD ((inQP p0cP evP nP).run (h, (r, y))) .empty)).1 := by
    simp only [inRecP_run, inEP, inFcP_run, inQcP, Program.comp_run, getDP_run, wordNodeCodeProgram_run, projectFirst_run, projectSecond_run]
  rw [e, inQP_run Cat Ev wl K starts slL dlL varOf p0cP evP nP r y h hp0c hev hn0, hfc]
  rfl

include hfc in
theorem inMP_run (kP : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB) (e : ℕ × ℕ × CToken) :
    (inMP TL hτ letterP letter_run fc kP).run (e, (h, (r, y))) =
      Record.srcValM Cat K r TL hτ code y e.2.1 (kP.run (h, (r, y))) := by
  have hfc' : ((inFcP TL hτ fc).comp (projectSecond wTB ZB)).run (e, (h, (r, y))) =
      Record.fullCtx Cat K TL hτ code r y := by
    simp only [inFcP_run, Program.comp_run, projectSecond_run, hfc]
  have hsx : (fSr ((inFcP TL hτ fc).comp (projectSecond wTB ZB))).run (e, (h, (r, y))) = Record.srCtx Cat K r := by
    simp only [inFcP_run, Program.comp_run, projectSecond_run, projectFirst_run, hfc]
    rfl
  exact srcValMP_run Cat K _ TL hτ code letterP letter_run _ _ _ r y hsx hfc'
    (by simp [Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run])

theorem isNat_sec (p : Program (ℕ × (Record × List (Fin d))) ℕ ZB NB) (k : ℕ) (a : ℕ × ℕ × CToken)
    (z : ℕ × (Record × List (Fin d))) :
    (isNatProgram (p.comp (projectSecond wTB ZB)) k).run (a, z) = decide (p.run z = k) := by
  simp only [isNatProgram_run, Program.comp_run, projectSecond_run]
  congr

include hp0c hev in
theorem inCx1_run : ((projectFirst NB (prodBitEncoding NB NB)).comp (inCxP p0cP evP)).run (h, (r, y)) = (𝐂𝐗).1 := by
  show ((inCxP p0cP evP).run (h, (r, y))).1 = _
  rw [inCxP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev]

include hp0c hev in
theorem inCg1_run : ((projectFirst NB (prodBitEncoding NB NB)).comp (inCgP p0cP evP)).run (h, (r, y)) = (𝐂𝐆).1 := by
  show ((inCgP p0cP evP).run (h, (r, y))).1 = _
  rw [inCgP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev]

include hp0c hev hfc hn0 in
theorem inYP_run (e : ℕ × ℕ × CToken)
    (hq : ¬((SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD
      (𝐐𝐐) .empty)).1 = 1 ∨
      (SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD
      (𝐐𝐐) .empty)).1 = 2)) :
    (inYP TL hτ letterP letter_run p0cP evP fc nP).run (e, (h, (r, y))) =
      Record.srcValY Cat K r TL hτ code y (𝐐𝐐) (𝐁𝐁) e.2.1 := by
  have hfc' : ((inFcP TL hτ fc).comp (projectSecond wTB ZB)).run (e, (h, (r, y))) =
      Record.fullCtx Cat K TL hτ code r y := by
    simp only [inFcP_run, Program.comp_run, projectSecond_run, hfc]
  have hqP : ((((inQP p0cP evP nP).comp (projectSecond wTB ZB)).fanout
      ((inBP p0cP evP nP).comp (projectSecond wTB ZB)))).run (e, (h, (r, y))) =
      ((𝐐𝐐), (𝐁𝐁)) := by
    refine Prod.ext ?_ ?_
    · show (inQP p0cP evP nP).run (h, (r, y)) = _
      exact inQP_run Cat Ev wl K starts slL dlL varOf p0cP evP nP r y h hp0c hev hn0
    · show (inBP p0cP evP nP).run (h, (r, y)) = _
      exact inBP_run Cat Ev wl K starts slL dlL varOf p0cP evP nP r y h hp0c hev hn0
  unfold inYP
  rw [srcValYP_run Cat K TL hτ code letterP letter_run _ _ _ _ r y hfc' (by rw [hqP]; exact hq), hqP]
  rfl

set_option maxHeartbeats 2000000 in
include hp0c hev hfc hn0 in
/-- **The program prints the value of an input node of a transport**, when it is given the decorated program with
the copies, the evaluation expression, the word nodes of the two expressions with their tags and the full context. -/
theorem privInValP_run (dvP : Program (Record × List (Fin d)) (List VG) (prodBitEncoding recordData
      (listBitEncoding (finBitEncoding d))) (listBitEncoding (valB VG)))
    (hflat : Cat.flat r.program = flatD wl r.program)
    (hdv : dvP.run (r, y) = Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y))
    (hPv : privWT.run r = Record.privWordTags Cat Ev K starts r)
    (hPb : pubWT.run r = Record.pubWordTags Cat K r)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    (privInValP TL hτ letterP letter_run p0cP evP privWT pubWT fc nP dvP).run (h, (r, y)) =
      Record.privInVal Cat Ev wl K starts slL dlL TL hτ code varOf r y h := by
  have hs : ((privSiteP privWT pubWT).comp (((inUP p0cP).fanout ((natProgram 0).fanout
      (constant _ ctokenBits (0, 0, (0, false), (0, false))))).fanout inRecP)).run (h, (r, y)) =
      (Record.privSiteMap Cat Ev K starts r ((h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) / 5, 0,
        .select [])).map fun e' => (e'.1, e'.2.1, nodeTok e'.2.2) := by
    simp only [Program.comp_run, Program.fanout_run, inRecP_run]
    rw [privSiteP_run Cat Ev K starts privWT pubWT r hPv hPb hsQ,
      inUP_run Cat Ev wl K starts slL dlL varOf p0cP r y h hp0c]
  unfold privInValP Record.privInVal
  rw [optCase_run, hs]
  dsimp only
  have hj := inJP_run Cat Ev wl K starts slL dlL varOf p0cP r y h hp0c
  have hn := inNP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev
  have hcg := inCg1_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev
  have hqc := inQcP_run Cat Ev wl K starts slL dlL TL hτ code varOf p0cP evP fc nP r y h hp0c hev hfc hn0
  cases Record.privSiteMap Cat Ev K starts r ((h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) / 5, 0,
      .select []) with
  | none => simp [constant_run]
  | some e' =>
    have hor : ∀ (p q : Prop) [Decidable p] [Decidable q] (x z : RT.Perms ⋊[actHom hτ.act hτ.mul] G),
        (if p ∨ q then x else z) = if p then x else if q then x else z := by
      intro p q _ _ x z
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    simp only [Option.map_some, ifProgram_run, isNat_sec, hj, hn, hcg, hqc, constant_run,
      inMP_run Cat K TL hτ code letterP letter_run fc r y h hfc, natProgram_run, decide_eq_true_eq, hor]
    have hyd : ∀ a : ℕ × ℕ × CToken, a.2.1 = e'.2.1 →
        ¬(SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD
          (𝐐𝐐) .empty)).1 = 1 →
        ¬(SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD
          (𝐐𝐐) .empty)).1 = 2 →
        (inYDP TL hτ letterP letter_run p0cP evP fc nP dvP).run (a, (h, (r, y))) =
          Record.srcValY Cat K r TL hτ code y (𝐐𝐐) (𝐁𝐁)
            e'.2.1 *
          Record.decoProd Cat K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)
            (decoLetterAt (Record.privP0C Cat Ev wl K starts slL dlL varOf r) (𝐂𝐆).2.1 0).2.2 := by
      intro a ha hq1 hq2
      rw [inYDP_run TL hτ letterP letter_run p0cP evP fc nP dvP, inYP_run Cat Ev wl K starts slL dlL TL hτ code varOf letterP letter_run p0cP evP fc nP r y h hp0c hev hfc hn0 a
        (by rintro (hh | hh) <;> contradiction),
        decoProdP_run Cat wl K TL hτ code _ _ _ r y hflat (by simpa [Program.comp_run, projectSecond_run] using hdv), ha]
      congr 2
      simp only [inDecosP, Program.comp_run, projectSecond_run, decoLetterP_run, inRecP_run, hp0c, natProgram_run,
        inXP_run Cat Ev wl K starts slL dlL varOf p0cP evP r y h hp0c hev]
    have hyp : ∀ a : ℕ × ℕ × CToken, a.2.1 = e'.2.1 →
        ¬(SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD
          (𝐐𝐐) .empty)).1 = 1 →
        ¬(SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD
          (𝐐𝐐) .empty)).1 = 2 →
        (inYP TL hτ letterP letter_run p0cP evP fc nP).run (a, (h, (r, y))) =
          Record.srcValY Cat K r TL hτ code y (𝐐𝐐) (𝐁𝐁)
            e'.2.1 := by
      intro a ha hq1 hq2
      rw [inYP_run Cat Ev wl K starts slL dlL TL hτ code varOf letterP letter_run p0cP evP fc nP r y h hp0c hev hfc hn0 a
        (by rintro (hh | hh) <;> contradiction), ha]
    generalize (𝐐𝐐) = Q at hyd hyp ⊢
    generalize (𝐁𝐁) = B at hyd hyp ⊢
    split_ifs <;>
      first
      | with_reducible rfl
      | (rw [hyd _ rfl] <;> assumption)
      | (rw [hyp _ rfl] <;> assumption)

end Run

end SymPlGH.Paper.Section14Record
