module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapSide
public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg

/-!
# A side of a rotation as a program (Lemma 14.36)

A side of the rotation of the disc of the map of a rotated form, written symbolically, as a program: every part is
computed and the result selected by the conditions (`sideE`, `sideE_eq`, `sideEP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  wordLens word_length lengthProgram lengthProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run isNatProgram
  isNatProgram_run notP notP_run)

attribute [local instance] PlusCatalogue.bank_dec

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-! ## The side, every part computed -/

/-- The letter read where there is none. -/
def dfltLetter : Letter := (0, false)

/-- The expression read where there is none. -/
def dfltExpr : CExpr P.R.signature := .identity (0, false)

/-- **The symbolic side** of the map `β` at the letters `a`, `b` with the local tensors `x`, `y`. -/
def rotSideOf (a b : Letter) (x y : CExpr P.R.signature) : SRotSide P :=
  ⟨Cat.side a, ⟨.local, some x, sLets Cat ws (Cat.wl a), sLets Cat ws (colourPair Cat (Cat.side a))⟩,
    ⟨.local, some y, sLets Cat ws (colourPair Cat (Cat.side a)), sLets Cat ws (Cat.wl b)⟩⟩

open Classical in
/-- **A side of a rotation**, symbolically, every part computed and the result selected. -/
noncomputable def sideE (K : RecordKit) (i ji ja : ℕ) (u : List (ℕ × Bool)) (nS nT : ℕ) (sS sT : Word) :
    Option (Option (SRotSide P)) :=
  let a := sS.getD 0 dfltLetter
  let b := sT.getD 0 dfltLetter
  let wa := Cat.wl a
  let N := (wa.getD 0 dfltLetter).1
  let M := Cat.trR ws u N
  let xo := Cat.occAt ws leg i ji (Cat.inclusion (Cat.side a) a) (Cat.wl a) (colourPair Cat (Cat.side a))
  let yo := Cat.occAt ws leg i ja (Cat.inclusionAdj (Cat.side a) b) (colourPair Cat (Cat.side a)) (Cat.wl b)
  if nS = 0 ∧ nT = 0 then some none
  else if nS = 1 ∧ nT = 1 then
    if sS.length = 0 ∧ sT.length = 0 then some none
    else if sS.length = 1 ∧ sT.length = 1 then
      if wa.length = 1 ∧ (wa.getD 0 dfltLetter).2 = true ∧ (∃ w, a = K.wire w) ∧ (∃ w, b = K.wire w) ∧ Cat.bank M ∧
          Cat.trR ws (dualPorts u) M = N ∧ Cat.wl b = [(M, true)] then
        if xo.isSome ∧ yo.isSome then some (some (rotSideOf Cat ws a b (xo.getD dfltExpr) (yo.getD dfltExpr))) else none
      else none
    else none
  else none

variable {Cat ws}

theorem sideE_eq (K : RecordKit) (i ji ja : ℕ) (u : List (ℕ × Bool)) (nS nT : ℕ) (sS sT : Word) :
    sideE Cat ws leg K i ji ja u nS nT sS sT = (sideS Cat ws leg K i ji ja u nS nT sS sT).map (Option.map (sRotSideOf Cat ws)) := by
  unfold sideE sideS
  by_cases h0 : nS = 0 ∧ nT = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : nS = 1 ∧ nT = 1
    · rw [if_pos h1, if_pos h1]
      unfold sideR
      rcases sS with _ | ⟨a, _ | ⟨a', rS⟩⟩ <;> rcases sT with _ | ⟨b, _ | ⟨b', rT⟩⟩ <;> first | (simp; done) | skip
      simp only [List.length_singleton, List.getD_cons_zero, and_self, if_true, show ¬((1 : ℕ) = 0 ∧ (1 : ℕ) = 0) from by omega, if_false]
      rcases hx : Cat.occAt ws leg i ji (Cat.inclusion (Cat.side a) a) (Cat.wl a) (colourPair Cat (Cat.side a))
        with _ | x <;>
      rcases hy : Cat.occAt ws leg i ja (Cat.inclusionAdj (Cat.side a) b) (colourPair Cat (Cat.side a)) (Cat.wl b)
        with _ | y <;>
      rcases hw : Cat.wl a with _ | ⟨⟨N, c⟩, _ | ⟨e, rw⟩⟩ <;> (try cases c) <;> simp only [hw] <;>
        split_ifs <;> simp_all [sRotSideOf, rotSideOf, sPieceOf]
    · rw [if_neg h1, if_neg h1]; rfl

/-! ## The program -/

/-- The encoding of a symbolic side: its side and its two parts. -/
def srotSideBits (P : PlusData) : BitEncoding (SRotSide P) :=
  injBits (prodBitEncoding BB (prodBitEncoding (spieceBits P) (spieceBits P))) (fun s => (s.side, s.incl, s.adj))
    (by intro x y h; cases x; cases y; simp only [Prod.mk.injEq] at h; obtain ⟨h1, h2, h3⟩ := h; subst h1 h2 h3; rfl)

section Prog

variable (CP : Cat.Programs) {K : RecordKit} (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits) (rP : Program Y Record eY recordData)
  (iP : Program Y ℕ eY NB)

/-- The leaves of the letters of a word, as a symbolic string. -/
def sLetsP (w : Program Y Word eY WB) : Program Y (List SItem) eY swBits :=
  mapWithProgram w ((leafAddrP CP (inProgram wsP) (entProgram PB)).fanout (constant _ BB false))

@[simp] theorem sLetsP_run (w : Program Y Word eY WB) (y : Y) :
    (sLetsP CP wsP w).run y = sLets Cat (wsP.run y) (w.run y) := by
  simp [sLetsP, sLets, sLet]

/-- The colour wires of a side. -/
def colourPairP (s : Program Y Bool eY BB) : Program Y Word eY WB :=
  ifProgram s (constant _ WB (colourPair Cat true)) (constant _ WB (colourPair Cat false))

@[simp] theorem colourPairP_run (s : Program Y Bool eY BB) (y : Y) :
    (colourPairP (Cat := Cat) s).run y = colourPair Cat (s.run y) := by
  cases h : s.run y <;> simp [colourPairP, ifProgram_run, h, constant_run]

/-- A natural number equal to another. -/
def sEqNatP (x z : Program Y ℕ eY NB) : Program Y Bool eY BB := equal.comp (x.fanout z)

@[simp] theorem sEqNatP_run (x z : Program Y ℕ eY NB) (y : Y) : (sEqNatP x z).run y = decide (x.run y = z.run y) := by
  simp [sEqNatP, equal_run]

/-- The first letter of a word, or the default letter. -/
def headLetterP (w : Program Y Word eY WB) : Program Y Letter eY PB := getDP (natProgram 0) w dfltLetter

@[simp] theorem headLetterP_run (w : Program Y Word eY WB) (y : Y) :
    (headLetterP w).run y = (w.run y).getD 0 dfltLetter := by simp [headLetterP]

/-- The inclusion of the wire of the side at the letter `a`, with its legs. -/
def inclOccP (ji : ℕ) (a : Program Y Letter eY PB) : Program Y (Option (CExpr P.R.signature)) eY (optionBitEncoding compressBits) :=
  occAtP CP legP legOf hleg wsP rP iP (natProgram ji) (CP.inclusion.comp ((CP.side.comp a).fanout a))
    (fun y => Cat.inclusion (Cat.side (a.run y)) (a.run y)) (fun y => by simp [CP.inclusion_run, CP.side_run])
    (CP.wl.comp a) (colourPairP (Cat := Cat) (CP.side.comp a))

@[simp] theorem inclOccP_run (ji : ℕ) (a : Program Y Letter eY PB) (y : Y) :
    (inclOccP CP legP legOf hleg wsP rP iP ji a).run y =
      Cat.occAt (wsP.run y) (legOf (rP.run y)) (iP.run y) ji (Cat.inclusion (Cat.side (a.run y)) (a.run y))
        (Cat.wl (a.run y)) (colourPair Cat (Cat.side (a.run y))) := by
  simp [inclOccP, CP.wl_run, CP.side_run, natProgram_run]

/-- The adjoint of the inclusion of the wire `b` of the target of the side at the letter `a`, with its legs. -/
def adjOccP (ja : ℕ) (a b : Program Y Letter eY PB) : Program Y (Option (CExpr P.R.signature)) eY (optionBitEncoding compressBits) :=
  occAtP CP legP legOf hleg wsP rP iP (natProgram ja) (CP.inclusionAdj.comp ((CP.side.comp a).fanout b))
    (fun y => Cat.inclusionAdj (Cat.side (a.run y)) (b.run y)) (fun y => by simp [CP.inclusionAdj_run, CP.side_run])
    (colourPairP (Cat := Cat) (CP.side.comp a)) (CP.wl.comp b)

@[simp] theorem adjOccP_run (ja : ℕ) (a b : Program Y Letter eY PB) (y : Y) :
    (adjOccP CP legP legOf hleg wsP rP iP ja a b).run y =
      Cat.occAt (wsP.run y) (legOf (rP.run y)) (iP.run y) ja (Cat.inclusionAdj (Cat.side (a.run y)) (b.run y))
        (colourPair Cat (Cat.side (a.run y))) (Cat.wl (b.run y)) := by
  simp [adjOccP, CP.wl_run, CP.side_run, natProgram_run]

/-- The symbolic side at the letters `a`, `b` with the local tensors `x`, `z`. -/
def rotSideOfP (a b : Program Y Letter eY PB) (x z : Program Y (CExpr P.R.signature) eY compressBits) :
    Program Y (SRotSide P) eY (srotSideBits P) :=
  castP (srotSideBits P) ((CP.side.comp a).fanout
      ((spieceP .local ((optionSome compressBits).comp x) (sLetsP CP wsP (CP.wl.comp a))
        (sLetsP CP wsP (colourPairP (Cat := Cat) (CP.side.comp a)))).fanout
      (spieceP .local ((optionSome compressBits).comp z) (sLetsP CP wsP (colourPairP (Cat := Cat) (CP.side.comp a)))
        (sLetsP CP wsP (CP.wl.comp b)))))
    (fun y => rotSideOf Cat (wsP.run y) (a.run y) (b.run y) (x.run y) (z.run y))
    (fun y => by simp [srotSideBits, injBits, rotSideOf, CP.side_run, CP.wl_run, optionSome_run])

@[simp] theorem rotSideOfP_run (a b : Program Y Letter eY PB) (x z : Program Y (CExpr P.R.signature) eY compressBits) (y : Y) :
    (rotSideOfP CP wsP a b x z).run y = rotSideOf Cat (wsP.run y) (a.run y) (b.run y) (x.run y) (z.run y) := rfl

variable (ji ja : ℕ) (uP : Program Y (List (ℕ × Bool)) eY RB) (nSP nTP : Program Y ℕ eY NB)
  (sSP sTP : Program Y Word eY WB)

/-- The conditions of a map `β` at the letters `a`, `b`. -/
def sideCondP (a b : Program Y Letter eY PB) : Program Y Bool eY BB :=
  let wa := CP.wl.comp a
  let N := (projectFirst NB BB).comp (headLetterP wa)
  let M := trRP CP wsP uP N
  andP (isNatProgram (lengthProgram wa) 1) (andP ((projectSecond NB BB).comp (headLetterP wa)) (andP (isWire.comp a)
    (andP (isWire.comp b) (andP (CP.bank.comp M) (andP (sEqNatP (trRP CP wsP (dualPortsP uP) M) N)
      ((equalFramedLists PB).comp ((CP.wl.comp b).fanout (singleProgram (M.fanout (constant _ BB true))))))))))

open Classical in
theorem sideCondP_run (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (a b : Program Y Letter eY PB) (y : Y) :
    (sideCondP CP isWire wsP uP a b).run y = true ↔ ((Cat.wl (a.run y)).length = 1 ∧
      ((Cat.wl (a.run y)).getD 0 dfltLetter).2 = true ∧ (∃ w, a.run y = K.wire w) ∧ (∃ w, b.run y = K.wire w) ∧
      Cat.bank (Cat.trR (wsP.run y) (uP.run y) ((Cat.wl (a.run y)).getD 0 dfltLetter).1) ∧
      Cat.trR (wsP.run y) (dualPorts (uP.run y)) (Cat.trR (wsP.run y) (uP.run y) ((Cat.wl (a.run y)).getD 0 dfltLetter).1) =
        ((Cat.wl (a.run y)).getD 0 dfltLetter).1 ∧
      Cat.wl (b.run y) = [(Cat.trR (wsP.run y) (uP.run y) ((Cat.wl (a.run y)).getD 0 dfltLetter).1, true)]) := by
  simp [sideCondP, hW, CP.wl_run, CP.bank_run, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

/-- **A side of a rotation, as a program.** -/
def sideEP : Program Y (Option (Option (SRotSide P))) eY (optionBitEncoding (optionBitEncoding (srotSideBits P))) :=
  let a := headLetterP sSP
  let b := headLetterP sTP
  let xo := inclOccP CP legP legOf hleg wsP rP iP ji a
  let yo := adjOccP CP legP legOf hleg wsP rP iP ja a b
  let none2 := constant eY (optionBitEncoding (optionBitEncoding (srotSideBits P))) none
  let someNone := constant eY (optionBitEncoding (optionBitEncoding (srotSideBits P))) (some none)
  ifProgram (andP (isNatProgram nSP 0) (isNatProgram nTP 0)) someNone <|
  ifProgram (andP (isNatProgram nSP 1) (isNatProgram nTP 1)) (
    ifProgram (andP (isNatProgram (lengthProgram sSP) 0) (isNatProgram (lengthProgram sTP) 0)) someNone <|
    ifProgram (andP (isNatProgram (lengthProgram sSP) 1) (isNatProgram (lengthProgram sTP) 1)) (
      ifProgram (sideCondP CP isWire wsP uP a b) (
        ifProgram (andP ((optionIsSome compressBits).comp xo) ((optionIsSome compressBits).comp yo))
          ((optionSome _).comp ((optionSome _).comp (rotSideOfP CP wsP a b ((optionGetD compressBits dfltExpr).comp xo)
            ((optionGetD compressBits dfltExpr).comp yo)))) none2) none2) none2) none2

open Classical in
theorem sideEP_run (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (y : Y) :
    (sideEP CP isWire legP legOf hleg wsP rP iP ji ja uP nSP nTP sSP sTP).run y =
      sideE Cat (wsP.run y) (legOf (rP.run y)) K (iP.run y) ji ja (uP.run y) (nSP.run y) (nTP.run y) (sSP.run y)
        (sTP.run y) := by
  unfold sideEP sideE
  simp only [ifProgram_run, andP_run, isNatProgram_run, lengthProgram_run, Program.comp_run, constant_run,
    optionIsSome_run, sideCondP_run CP isWire wsP uP hW, headLetterP_run, inclOccP_run, adjOccP_run, rotSideOfP_run,
    optionGetD_run, optionSome_run, Bool.and_eq_true, decide_eq_true_eq]

end Prog

end SymPlGH.Paper.Section14Record
