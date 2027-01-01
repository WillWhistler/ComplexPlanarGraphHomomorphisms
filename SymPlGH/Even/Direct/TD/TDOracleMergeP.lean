module

public import SymPlGH.Even.Direct.TD.TDOracleMergeM

/-!
# The descents with group-word members as programs

Lemmas 14.34 and 14.37, at the typed datum of Lemmas 14.24 and 14.37. The steps of
the descents of a prefix, of a suffix and of a stretch with group-word members are programs (`takeStepWP`,
`dropStepWP`, `sliceStepWP`), and a capped iteration of a step keeps its context and iterates the step, as long as the
states fit the cap (`iterCapProgram`, `iterCapProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run lensOf)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok decoTokBits selWordBits gwBits getDP getDP_run isNatProgram
  isNatProgram_run singleProgram singleProgram_run notP notP_run ltP ltP_run leP leP_run subP subP_run addP addP_run appP appP_run
  consP consP_run)

/-! ## Encodings -/

section Encodings

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The encoding of a list of group words. -/
abbrev gwlB : BitEncoding (List GroupWordNode) := listBitEncoding gwBits

variable (R) in
/-- The encoding of a list of tokens with members as addresses. -/
abbrev decoTokListB : BitEncoding (List (DecoTok R ℕ)) := listBitEncoding (decoTokBits (R := R) NB)

/-- The encoding of the context of the descents. -/
abbrev wdcB : BitEncoding WDCtx := prodBitEncoding decoProgramBits (prodBitEncoding LNB (prodBitEncoding gwlB NB))

variable (R) in
/-- The encoding of the state of a descent of a prefix or a suffix. -/
abbrev wstB : BitEncoding (WDSt R) := prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding BB
  (prodBitEncoding NB (prodBitEncoding (decoTokListB R) (prodBitEncoding (decoTokListB R) gwlB))))))

/-- The encoding of the state of a descent of a stretch. -/
abbrev sstB : BitEncoding SSt := prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB
  (prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB gwlB)))))))

end Encodings

/-! ## The fields of the context and of the states -/

section Fields

variable {S : Type} {SB : BitEncoding S}

/-- The program of the context. -/
def cxProgram : Program (WDCtx × S) DecoProgram (prodBitEncoding wdcB SB) decoProgramBits :=
  (projectFirst _ _).comp (projectFirst wdcB SB)

/-- The lengths of the nodes of the context. -/
def cxLens : Program (WDCtx × S) (List ℕ) (prodBitEncoding wdcB SB) LNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst wdcB SB))

/-- The shared words of the context. -/
def cxWs0 : Program (WDCtx × S) (List GroupWordNode) (prodBitEncoding wdcB SB) gwlB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst wdcB SB)))

/-- The number of words before the appended ones. -/
def cxN0 : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst wdcB SB)))

/-- Running the program `cxProgram` on `z` returns `z.1.1`. -/
@[simp] theorem cxProgram_run (z : WDCtx × S) : (cxProgram (SB := SB)).run z = z.1.1 := rfl
/-- Running the program `cxLens` on `z` returns `z.1.2.1`. -/
@[simp] theorem cxLens_run (z : WDCtx × S) : (cxLens (SB := SB)).run z = z.1.2.1 := rfl
/-- Running the program `cxWs0` on `z` returns `z.1.2.2.1`. -/
@[simp] theorem cxWs0_run (z : WDCtx × S) : (cxWs0 (SB := SB)).run z = z.1.2.2.1 := rfl
/-- Running the program `cxN0` on `z` returns `z.1.2.2.2`. -/
@[simp] theorem cxN0_run (z : WDCtx × S) : (cxN0 (SB := SB)).run z = z.1.2.2.2 := rfl

/-- The code of the node at an index. -/
def cxCode (i : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) :
    Program (WDCtx × S) (ℕ × ℕ × ℕ × ℕ × Bool) (prodBitEncoding wdcB SB) decoCodeBits :=
  decoCodeProgram.comp (getDP i cxProgram .empty)

/-- The tag of the node at an index. -/
def cxTag (i : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) :
    Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB :=
  (projectFirst NB _).comp (cxCode i)

/-- The first field of the node at an index. -/
def cxA1 (i : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) :
    Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp (cxCode i))

/-- The second field of the node at an index. -/
def cxA2 (i : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) :
    Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (cxCode i)))

/-- The length of the node at an index. -/
def cxLen (j : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) :
    Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB :=
  getDP j cxLens 0

/-- The guarded address of a decoration. -/
def cxGuard (h : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) :
    Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB :=
  ifProgram (ltP h (lengthProgram cxWs0)) h (natProgram 0)

/-- Running the program `cxTag i` on `z` returns `(decoNodeCode (z.1.1.getD (i.run z) .empty)).1`. -/
@[simp] theorem cxTag_run (i : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) (z : WDCtx × S) :
    (cxTag i).run z = (decoNodeCode (z.1.1.getD (i.run z) .empty)).1 := by
  simp [cxTag, cxCode]

/-- Running the program `cxA1 i` on `z` returns `(decoNodeCode (z.1.1.getD (i.run z) .empty)).2.1`. -/
@[simp] theorem cxA1_run (i : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) (z : WDCtx × S) :
    (cxA1 i).run z = (decoNodeCode (z.1.1.getD (i.run z) .empty)).2.1 := by
  simp [cxA1, cxCode]

/-- Running the program `cxA2 i` on `z` returns `(decoNodeCode (z.1.1.getD (i.run z)
.empty)).2.2.1`. -/
@[simp] theorem cxA2_run (i : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) (z : WDCtx × S) :
    (cxA2 i).run z = (decoNodeCode (z.1.1.getD (i.run z) .empty)).2.2.1 := by
  simp [cxA2, cxCode]

/-- Running the program `cxLen j` on `z` returns `z.1.2.1.getD (j.run z) 0`. -/
@[simp] theorem cxLen_run (j : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) (z : WDCtx × S) :
    (cxLen j).run z = z.1.2.1.getD (j.run z) 0 := by
  simp [cxLen]

/-- Under `h`, running the program `cxGuard h` on `z` returns `guardAddr z.1.2.2.1 (h.run z)`. -/
@[simp] theorem cxGuard_run (h : Program (WDCtx × S) ℕ (prodBitEncoding wdcB SB) NB) (z : WDCtx × S) :
    (cxGuard h).run z = guardAddr z.1.2.2.1 (h.run z) := by
  simp [cxGuard, guardAddr]

end Fields

section WFields

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The state of a descent of a prefix or a suffix. -/
def wsSt : Program (WDCtx × WDSt R) (WDSt R) (prodBitEncoding wdcB (wstB R)) (wstB R) := projectSecond wdcB (wstB R)

/-- The fields of the state of a descent of a prefix or a suffix. -/
def wsDone : Program (WDCtx × WDSt R) Bool (prodBitEncoding wdcB (wstB R)) BB := (projectFirst BB _).comp wsSt
/-- The program reading the current address of a prefix or suffix descent. -/
def wsI : Program (WDCtx × WDSt R) ℕ (prodBitEncoding wdcB (wstB R)) NB :=
  (projectFirst NB _).comp ((projectSecond BB _).comp wsSt)
/-- The program reading the member of a prefix or suffix descent. -/
def wsX : Program (WDCtx × WDSt R) ℕ (prodBitEncoding wdcB (wstB R)) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp wsSt))
/-- The program reading the orientation of a prefix or suffix descent. -/
def wsB : Program (WDCtx × WDSt R) Bool (prodBitEncoding wdcB (wstB R)) BB :=
  (projectFirst BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp wsSt)))
/-- The program reading the remaining count of a prefix or suffix descent. -/
def wsM : Program (WDCtx × WDSt R) ℕ (prodBitEncoding wdcB (wstB R)) NB :=
  (projectFirst NB _).comp ((projectSecond BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond BB _).comp wsSt))))
/-- The program reading the accumulated tokens of a prefix or suffix descent. -/
def wsAcc : Program (WDCtx × WDSt R) (List (DecoTok R ℕ)) (prodBitEncoding wdcB (wstB R)) (decoTokListB R) :=
  (projectFirst (decoTokListB R) _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp wsSt)))))
/-- The program reading the finished tokens of a prefix or suffix descent. -/
def wsFin : Program (WDCtx × WDSt R) (List (DecoTok R ℕ)) (prodBitEncoding wdcB (wstB R)) (decoTokListB R) :=
  (projectFirst (decoTokListB R) _).comp ((projectSecond (decoTokListB R) _).comp ((projectSecond NB _).comp
    ((projectSecond BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      wsSt))))))
/-- The program reading the new group word nodes of a prefix or suffix descent. -/
def wsNew : Program (WDCtx × WDSt R) (List GroupWordNode) (prodBitEncoding wdcB (wstB R)) gwlB :=
  (projectSecond (decoTokListB R) gwlB).comp ((projectSecond (decoTokListB R) _).comp ((projectSecond NB _).comp
    ((projectSecond BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      wsSt))))))

/-- Running the program `wsDone` on `z` returns `z.2.1`. -/
@[simp] theorem wsDone_run (z : WDCtx × WDSt R) : (wsDone (R := R)).run z = z.2.1 := rfl
/-- Running the program `wsI` on `z` returns `z.2.2.1`. -/
@[simp] theorem wsI_run (z : WDCtx × WDSt R) : (wsI (R := R)).run z = z.2.2.1 := rfl
/-- Running the program `wsX` on `z` returns `z.2.2.2.1`. -/
@[simp] theorem wsX_run (z : WDCtx × WDSt R) : (wsX (R := R)).run z = z.2.2.2.1 := rfl
/-- Running the program `wsB` on `z` returns `z.2.2.2.2.1`. -/
@[simp] theorem wsB_run (z : WDCtx × WDSt R) : (wsB (R := R)).run z = z.2.2.2.2.1 := rfl
/-- Running the program `wsM` on `z` returns `z.2.2.2.2.2.1`. -/
@[simp] theorem wsM_run (z : WDCtx × WDSt R) : (wsM (R := R)).run z = z.2.2.2.2.2.1 := rfl
/-- Running the program `wsAcc` on `z` returns `z.2.2.2.2.2.2.1`. -/
@[simp] theorem wsAcc_run (z : WDCtx × WDSt R) : (wsAcc (R := R)).run z = z.2.2.2.2.2.2.1 := rfl
/-- Running the program `wsFin` on `z` returns `z.2.2.2.2.2.2.2.1`. -/
@[simp] theorem wsFin_run (z : WDCtx × WDSt R) : (wsFin (R := R)).run z = z.2.2.2.2.2.2.2.1 := rfl
/-- Running the program `wsNew` on `z` returns `z.2.2.2.2.2.2.2.2`. -/
@[simp] theorem wsNew_run (z : WDCtx × WDSt R) : (wsNew (R := R)).run z = z.2.2.2.2.2.2.2.2 := rfl

/-- A state of a descent of a prefix or a suffix from its fields. -/
def mkWDSt (dn : Program (WDCtx × WDSt R) Bool (prodBitEncoding wdcB (wstB R)) BB)
    (i x : Program (WDCtx × WDSt R) ℕ (prodBitEncoding wdcB (wstB R)) NB)
    (b : Program (WDCtx × WDSt R) Bool (prodBitEncoding wdcB (wstB R)) BB)
    (m : Program (WDCtx × WDSt R) ℕ (prodBitEncoding wdcB (wstB R)) NB)
    (acc fin : Program (WDCtx × WDSt R) (List (DecoTok R ℕ)) (prodBitEncoding wdcB (wstB R)) (decoTokListB R))
    (nw : Program (WDCtx × WDSt R) (List GroupWordNode) (prodBitEncoding wdcB (wstB R)) gwlB) :
    Program (WDCtx × WDSt R) (WDSt R) (prodBitEncoding wdcB (wstB R)) (wstB R) :=
  dn.fanout (i.fanout (x.fanout (b.fanout (m.fanout (acc.fanout (fin.fanout nw))))))

/-- Running the program `mkWDSt dn i x b m acc fin nw` on `z` returns `(dn.run z, i.run z, x.run z,
b.run z, m.run z, acc.run z, fin.run z, nw.run z)`. -/
@[simp] theorem mkWDSt_run (dn i x b m acc fin nw) (z : WDCtx × WDSt R) :
    (mkWDSt dn i x b m acc fin nw).run z =
      (dn.run z, i.run z, x.run z, b.run z, m.run z, acc.run z, fin.run z, nw.run z) := rfl

/-- The token of a reference with its member an address, as a program. -/
def refTokWP {I : Type} {eI : BitEncoding I} (i x : Program I ℕ eI NB) (b : Program I Bool eI BB) :
    Program I (DecoTok R ℕ) eI (decoTokBits NB) :=
  (natProgram 1).fanout ((constant _ selWordBits []).fanout (i.fanout (x.fanout b)))

/-- Running the program `refTokWP i x b` on `z` returns `refTokW (i.run z) (x.run z) (b.run z)`. -/
@[simp] theorem refTokWP_run {I : Type} {eI : BitEncoding I} (i x : Program I ℕ eI NB) (b : Program I Bool eI BB)
    (z : I) : (refTokWP (R := R) i x b).run z = refTokW (i.run z) (x.run z) (b.run z) := rfl

end WFields

/-! ## The steps as programs -/

section Steps

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- **One step of the descent of a prefix with group-word members** as a program. -/
def takeStepWP : Program (WDCtx × WDSt R) (WDSt R) (prodBitEncoding wdcB (wstB R)) (wstB R) :=
  let T : Program (WDCtx × WDSt R) Bool (prodBitEncoding wdcB (wstB R)) BB := constant _ BB true
  let F : Program (WDCtx × WDSt R) Bool (prodBitEncoding wdcB (wstB R)) BB := constant _ BB false
  let nil1 : Program (WDCtx × WDSt R) (List (DecoTok R ℕ)) (prodBitEncoding wdcB (wstB R)) (decoTokListB R) :=
    constant _ _ [nilTokW]
  let stop := mkWDSt T wsI wsX wsB wsM wsAcc nil1 wsNew
  let a1 := cxA1 (wsI (R := R)); let a2 := cxA2 (wsI (R := R))
  let catT := ifProgram (leP wsM (cxLen a1)) (mkWDSt F a1 wsX T wsM wsAcc wsFin wsNew)
    (mkWDSt F a2 wsX T (subP wsM (cxLen a1)) (appP wsAcc (singleProgram (refTokWP a1 wsX T))) wsFin wsNew)
  let catF := ifProgram (leP wsM (cxLen a2)) (mkWDSt F a2 wsX F wsM wsAcc wsFin wsNew)
    (mkWDSt F a1 wsX F (subP wsM (cxLen a2)) (appP wsAcc (singleProgram (refTokWP a2 wsX F))) wsFin wsNew)
  let eCat := ifProgram (ltP a1 wsI) (ifProgram (ltP a2 wsI) (ifProgram wsB catT catF) (mkWDSt F a1 wsX wsB wsM wsAcc wsFin wsNew))
    (ifProgram (ltP a2 wsI) (mkWDSt F a2 wsX wsB wsM wsAcc wsFin wsNew) stop)
  let eDual := ifProgram (ltP a1 wsI) (mkWDSt F a1 wsX (notP wsB) wsM wsAcc wsFin wsNew) stop
  let eDeco := ifProgram (ltP a2 wsI) (mkWDSt F a2 (addP cxN0 (lengthProgram wsNew)) wsB wsM wsAcc wsFin
    (appP wsNew (singleProgram (CutGraph.mulNodeProgram wsX (cxGuard a1))))) stop
  let node := ifProgram (isNatProgram (cxTag wsI) 2) eCat (ifProgram (isNatProgram (cxTag wsI) 3) eDual (ifProgram (isNatProgram (cxTag wsI) 4) eDeco stop))
  ifProgram wsDone (projectSecond wdcB (wstB R))
    (ifProgram (leP (cxLen wsI) wsM) (mkWDSt T wsI wsX wsB wsM wsAcc (singleProgram (refTokWP wsI wsX wsB)) wsNew) node)

/-- Running the program `takeStepWP R` on `(C, st)` returns `takeStepW C st`. -/
theorem takeStepWP_run (C : WDCtx) (st : WDSt R) : (takeStepWP R).run (C, st) = takeStepW C st := by
  obtain ⟨P, lens, ws₀, N₀⟩ := C
  obtain ⟨dn, i, x, b, m, acc, fin, nw⟩ := st
  cases dn
  · simp only [takeStepWP, ifProgram_run, wsDone_run, leP_run, cxLen_run, wsI_run, wsM_run, mkWDSt_run, takeStepW,
      List.getD_eq_getElem?_getD, cxTag_run, isNatProgram_run]
    by_cases hle : lens[i]?.getD 0 ≤ m
    · simp [hle]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hn : P[i]?.getD .empty with _ | ⟨⟨x', o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨h, j⟩ <;>
        simp [hn, decoNodeCode, List.getD_eq_getElem?_getD]
  · simp [takeStepWP, takeStepW]

variable (R) in
/-- **One step of the descent of a suffix with group-word members** as a program. -/
def dropStepWP : Program (WDCtx × WDSt R) (WDSt R) (prodBitEncoding wdcB (wstB R)) (wstB R) :=
  let T : Program (WDCtx × WDSt R) Bool (prodBitEncoding wdcB (wstB R)) BB := constant _ BB true
  let F : Program (WDCtx × WDSt R) Bool (prodBitEncoding wdcB (wstB R)) BB := constant _ BB false
  let nil1 : Program (WDCtx × WDSt R) (List (DecoTok R ℕ)) (prodBitEncoding wdcB (wstB R)) (decoTokListB R) :=
    constant _ _ [nilTokW]
  let catK : Program (WDCtx × WDSt R) (DecoTok R ℕ) (prodBitEncoding wdcB (wstB R)) (decoTokBits NB) :=
    constant _ _ catTokW
  let stop := mkWDSt T wsI wsX wsB wsM wsAcc nil1 wsNew
  let a1 := cxA1 (wsI (R := R)); let a2 := cxA2 (wsI (R := R))
  let cT := ifProgram (leP (cxLen a1) wsM) (mkWDSt F a2 wsX T (subP wsM (cxLen a1)) wsAcc wsFin wsNew)
    (mkWDSt F a1 wsX T wsM (consP (refTokWP a2 wsX T) (consP catK wsAcc)) wsFin wsNew)
  let cF := ifProgram (leP (cxLen a2) wsM) (mkWDSt F a1 wsX F (subP wsM (cxLen a2)) wsAcc wsFin wsNew)
    (mkWDSt F a2 wsX F wsM (consP (refTokWP a1 wsX F) (consP catK wsAcc)) wsFin wsNew)
  let eCat := ifProgram (ltP a1 wsI) (ifProgram (ltP a2 wsI) (ifProgram wsB cT cF) (mkWDSt F a1 wsX wsB wsM wsAcc wsFin wsNew))
    (ifProgram (ltP a2 wsI) (mkWDSt F a2 wsX wsB wsM wsAcc wsFin wsNew) stop)
  let eDual := ifProgram (ltP a1 wsI) (mkWDSt F a1 wsX (notP wsB) wsM wsAcc wsFin wsNew) stop
  let eDeco := ifProgram (ltP a2 wsI) (mkWDSt F a2 (addP cxN0 (lengthProgram wsNew)) wsB wsM wsAcc wsFin
    (appP wsNew (singleProgram (CutGraph.mulNodeProgram wsX (cxGuard a1))))) stop
  let node := ifProgram (isNatProgram (cxTag wsI) 2) eCat (ifProgram (isNatProgram (cxTag wsI) 3) eDual (ifProgram (isNatProgram (cxTag wsI) 4) eDeco stop))
  ifProgram wsDone (projectSecond wdcB (wstB R))
    (ifProgram (isNatProgram wsM 0) (mkWDSt T wsI wsX wsB wsM wsAcc (singleProgram (refTokWP wsI wsX wsB)) wsNew)
      (ifProgram (leP (cxLen wsI) wsM) stop node))

/-- Running the program `dropStepWP R` on `(C, st)` returns `dropStepW C st`. -/
theorem dropStepWP_run (C : WDCtx) (st : WDSt R) : (dropStepWP R).run (C, st) = dropStepW C st := by
  obtain ⟨P, lens, ws₀, N₀⟩ := C
  obtain ⟨dn, i, x, b, m, acc, fin, nw⟩ := st
  cases dn
  · simp only [dropStepWP, ifProgram_run, wsDone_run, leP_run, cxLen_run, wsI_run, wsM_run, mkWDSt_run, isNatProgram_run,
      dropStepW, List.getD_eq_getElem?_getD, cxTag_run]
    by_cases h0 : m = 0
    · simp [h0]
    by_cases hle : lens[i]?.getD 0 ≤ m
    · simp [h0, hle]
    · simp only [h0, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hn : P[i]?.getD .empty with _ | ⟨⟨x', o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨h, j⟩ <;>
        simp [hn, decoNodeCode, List.getD_eq_getElem?_getD]
  · simp [dropStepWP, dropStepW]

end Steps

section SFields

/-- The state of a descent of a stretch. -/
def ssSt : Program (WDCtx × SSt) SSt (prodBitEncoding wdcB sstB) sstB := projectSecond wdcB sstB

/-- The fields of the state of a descent of a stretch. -/
def ssDone : Program (WDCtx × SSt) Bool (prodBitEncoding wdcB sstB) BB := (projectFirst BB _).comp ssSt
/-- The program reading the counter of a stretch descent. -/
def ssK : Program (WDCtx × SSt) ℕ (prodBitEncoding wdcB sstB) NB :=
  (projectFirst NB _).comp ((projectSecond BB _).comp ssSt)
/-- The program reading the current address of a stretch descent. -/
def ssI : Program (WDCtx × SSt) ℕ (prodBitEncoding wdcB sstB) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp ssSt))
/-- The program reading the root of a stretch descent. -/
def ssR : Program (WDCtx × SSt) ℕ (prodBitEncoding wdcB sstB) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp ssSt)))
/-- The program reading the member of a stretch descent. -/
def ssX : Program (WDCtx × SSt) ℕ (prodBitEncoding wdcB sstB) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond BB _).comp ssSt))))
/-- The program reading the orientation of a stretch descent. -/
def ssB : Program (WDCtx × SSt) Bool (prodBitEncoding wdcB sstB) BB :=
  (projectFirst BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp ((projectSecond BB _).comp ssSt)))))
/-- The program reading the start place of a stretch descent. -/
def ssS : Program (WDCtx × SSt) ℕ (prodBitEncoding wdcB sstB) NB :=
  (projectFirst NB _).comp ((projectSecond BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp ssSt))))))
/-- The program reading the end place of a stretch descent. -/
def ssE : Program (WDCtx × SSt) ℕ (prodBitEncoding wdcB sstB) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      ssSt)))))))
/-- The program reading the new group word nodes of a stretch descent. -/
def ssNew : Program (WDCtx × SSt) (List GroupWordNode) (prodBitEncoding wdcB sstB) gwlB :=
  (projectSecond NB gwlB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp
      ssSt)))))))

/-- Running the program `ssDone` on `z` returns `z.2.1`. -/
@[simp] theorem ssDone_run (z : WDCtx × SSt) : ssDone.run z = z.2.1 := rfl
/-- Running the program `ssK` on `z` returns `z.2.2.1`. -/
@[simp] theorem ssK_run (z : WDCtx × SSt) : ssK.run z = z.2.2.1 := rfl
/-- Running the program `ssI` on `z` returns `z.2.2.2.1`. -/
@[simp] theorem ssI_run (z : WDCtx × SSt) : ssI.run z = z.2.2.2.1 := rfl
/-- Running the program `ssR` on `z` returns `z.2.2.2.2.1`. -/
@[simp] theorem ssR_run (z : WDCtx × SSt) : ssR.run z = z.2.2.2.2.1 := rfl
/-- Running the program `ssX` on `z` returns `z.2.2.2.2.2.1`. -/
@[simp] theorem ssX_run (z : WDCtx × SSt) : ssX.run z = z.2.2.2.2.2.1 := rfl
/-- Running the program `ssB` on `z` returns `z.2.2.2.2.2.2.1`. -/
@[simp] theorem ssB_run (z : WDCtx × SSt) : ssB.run z = z.2.2.2.2.2.2.1 := rfl
/-- Running the program `ssS` on `z` returns `z.2.2.2.2.2.2.2.1`. -/
@[simp] theorem ssS_run (z : WDCtx × SSt) : ssS.run z = z.2.2.2.2.2.2.2.1 := rfl
/-- Running the program `ssE` on `z` returns `z.2.2.2.2.2.2.2.2.1`. -/
@[simp] theorem ssE_run (z : WDCtx × SSt) : ssE.run z = z.2.2.2.2.2.2.2.2.1 := rfl
/-- Running the program `ssNew` on `z` returns `z.2.2.2.2.2.2.2.2.2`. -/
@[simp] theorem ssNew_run (z : WDCtx × SSt) : ssNew.run z = z.2.2.2.2.2.2.2.2.2 := rfl

/-- A state of a descent of a stretch from its fields. -/
def mkSSt (dn : Program (WDCtx × SSt) Bool (prodBitEncoding wdcB sstB) BB)
    (κ i r x : Program (WDCtx × SSt) ℕ (prodBitEncoding wdcB sstB) NB)
    (b : Program (WDCtx × SSt) Bool (prodBitEncoding wdcB sstB) BB)
    (s e : Program (WDCtx × SSt) ℕ (prodBitEncoding wdcB sstB) NB)
    (nw : Program (WDCtx × SSt) (List GroupWordNode) (prodBitEncoding wdcB sstB) gwlB) :
    Program (WDCtx × SSt) SSt (prodBitEncoding wdcB sstB) sstB :=
  dn.fanout (κ.fanout (i.fanout (r.fanout (x.fanout (b.fanout (s.fanout (e.fanout nw)))))))

/-- Running the stretch state program returns the tuple of its fields. -/
@[simp] theorem mkSSt_run (dn κ i r x b s e nw) (z : WDCtx × SSt) :
    (mkSSt dn κ i r x b s e nw).run z =
      (dn.run z, κ.run z, i.run z, r.run z, x.run z, b.run z, s.run z, e.run z, nw.run z) := rfl

/-- **One step of the descent of a stretch** as a program. -/
def sliceStepWP : Program (WDCtx × SSt) SSt (prodBitEncoding wdcB sstB) sstB :=
  let T : Program (WDCtx × SSt) Bool (prodBitEncoding wdcB sstB) BB := constant _ BB true
  let F : Program (WDCtx × SSt) Bool (prodBitEncoding wdcB sstB) BB := constant _ BB false
  let k3 : Program (WDCtx × SSt) ℕ (prodBitEncoding wdcB sstB) NB := natProgram 3
  let stop := mkSSt T k3 ssI ssR ssX ssB ssS ssE ssNew
  let a1 := cxA1 ssI; let a2 := cxA2 ssI
  let cT := ifProgram (leP ssE (cxLen a1)) (mkSSt F ssK a1 ssR ssX T ssS ssE ssNew)
    (ifProgram (leP (cxLen a1) ssS) (mkSSt F ssK a2 ssR ssX T (subP ssS (cxLen a1)) (subP ssE (cxLen a1)) ssNew)
      (mkSSt T (natProgram 2) a1 a2 ssX T ssS (subP ssE (cxLen a1)) ssNew))
  let cF := ifProgram (leP ssE (cxLen a2)) (mkSSt F ssK a2 ssR ssX F ssS ssE ssNew)
    (ifProgram (leP (cxLen a2) ssS) (mkSSt F ssK a1 ssR ssX F (subP ssS (cxLen a2)) (subP ssE (cxLen a2)) ssNew)
      (mkSSt T (natProgram 2) a2 a1 ssX F ssS (subP ssE (cxLen a2)) ssNew))
  let eCat := ifProgram (ltP a1 ssI) (ifProgram (ltP a2 ssI) (ifProgram ssB cT cF) (mkSSt F ssK a1 ssR ssX ssB ssS ssE ssNew))
    (ifProgram (ltP a2 ssI) (mkSSt F ssK a2 ssR ssX ssB ssS ssE ssNew) stop)
  let eDual := ifProgram (ltP a1 ssI) (mkSSt F ssK a1 ssR ssX (notP ssB) ssS ssE ssNew) stop
  let eDeco := ifProgram (ltP a2 ssI) (mkSSt F ssK a2 ssR (addP cxN0 (lengthProgram ssNew)) ssB ssS ssE
    (appP ssNew (singleProgram (CutGraph.mulNodeProgram ssX (cxGuard a1))))) stop
  let node := ifProgram (isNatProgram (cxTag ssI) 2) eCat (ifProgram (isNatProgram (cxTag ssI) 3) eDual (ifProgram (isNatProgram (cxTag ssI) 4) eDeco stop))
  ifProgram ssDone (projectSecond wdcB sstB)
    (ifProgram (isNatProgram ssS 0) (mkSSt T (natProgram 0) ssI ssR ssX ssB ssS ssE ssNew)
      (ifProgram (leP (cxLen ssI) ssE) (mkSSt T (natProgram 1) ssI ssR ssX ssB ssS ssE ssNew) node))

/-- Running the program `sliceStepWP` on `(C, st)` returns `sliceStepW C st`. -/
theorem sliceStepWP_run (C : WDCtx) (st : SSt) : sliceStepWP.run (C, st) = sliceStepW C st := by
  obtain ⟨P, lens, ws₀, N₀⟩ := C
  obtain ⟨dn, κ, i, r₀, x, b, s, e, nw⟩ := st
  cases dn
  · simp only [sliceStepWP, ifProgram_run, ssDone_run, leP_run, cxLen_run, ssI_run, ssS_run, ssE_run, mkSSt_run,
      isNatProgram_run, sliceStepW, List.getD_eq_getElem?_getD, cxTag_run]
    by_cases hs0 : s = 0
    · simp [hs0]
    by_cases hle : lens[i]?.getD 0 ≤ e
    · simp [hs0, hle]
    · simp only [hs0, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hn : P[i]?.getD .empty with _ | ⟨⟨x', o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨h, j⟩ <;>
        simp [hn, decoNodeCode, List.getD_eq_getElem?_getD]
  · simp [sliceStepWP, sliceStepW]

end SFields

/-! ## Capped iterations -/

section Iter

variable {C S : Type} {CB : BitEncoding C} {SB : BitEncoding S}

/-- One step of a capped iteration: the context kept, the state advanced. -/
def iterStepProgram (stepP : Program (C × S) S (prodBitEncoding CB SB) SB) :
    Program ((C × S) × Unit) (C × S) (prodBitEncoding (prodBitEncoding CB SB) unitBitEncoding)
      (prodBitEncoding CB SB) :=
  ((projectFirst CB SB).comp (projectFirst (prodBitEncoding CB SB) unitBitEncoding)).fanout
    (stepP.comp (projectFirst (prodBitEncoding CB SB) unitBitEncoding))

/-- Running the program `iterStepProgram stepP` on `(z, u)` returns `(z.1, stepP.run z)`. -/
@[simp] theorem iterStepProgram_run (stepP : Program (C × S) S (prodBitEncoding CB SB) SB) (z : C × S) (u : Unit) :
    (iterStepProgram stepP).run (z, u) = (z.1, stepP.run z) := rfl

/-- Folding the iteration program iterates the step. -/
theorem iterStepProgram_foldl (stepP : Program (C × S) S (prodBitEncoding CB SB) SB) (F : C → S → S)
    (hF : ∀ c s, stepP.run (c, s) = F c s) :
    ∀ (us : List Unit) (z : C × S),
      us.foldl (fun s u => (iterStepProgram stepP).run (s, u)) z = (z.1, (F z.1)^[us.length] z.2)
  | [], _ => rfl
  | u :: us, z => by
      rw [List.foldl_cons, iterStepProgram_run, hF, iterStepProgram_foldl stepP F hF us]
      simp only [List.length_cons]
      rw [Function.iterate_succ_apply]

/-- **A capped iteration of a step**: the state after one step per entry of the fuel, the context kept. -/
def iterCapProgram (stepP : Program (C × S) S (prodBitEncoding CB SB) SB) (reset : C × S) (K e : ℕ) :
    Program ((C × S) × List Unit) (C × S) (prodBitEncoding (prodBitEncoding CB SB) (listBitEncoding unitBitEncoding))
      (prodBitEncoding CB SB) :=
  EvenProg.boundedFold (prodBitEncoding CB SB) unitBitEncoding (iterStepProgram stepP) reset K e

/-- **A capped iteration is the iterate of its step** when every state fits the cap. -/
theorem iterCapProgram_run (stepP : Program (C × S) S (prodBitEncoding CB SB) SB) (F : C → S → S)
    (hF : ∀ c s, stepP.run (c, s) = F c s) (reset : C × S) (K e : ℕ) (c : C) (s₀ : S) (us : List Unit)
    (hb : ∀ k ≤ us.length, (prodBitEncoding CB SB).size (c, (F c)^[k] s₀) ≤
      K * ((prodBitEncoding (prodBitEncoding CB SB) (listBitEncoding unitBitEncoding)).size ((c, s₀), us) + 1) ^ e) :
    (iterCapProgram stepP reset K e).run ((c, s₀), us) = (c, (F c)^[us.length] s₀) := by
  unfold iterCapProgram
  rw [EvenProg.boundedFold_run, iterStepProgram_foldl stepP F hF]
  intro consumed remaining hsplit
  have hst : stateAfter (iterStepProgram stepP).run (c, s₀) consumed = (c, (F c)^[consumed.length] s₀) :=
    iterStepProgram_foldl stepP F hF consumed (c, s₀)
  rw [hst]
  apply hb
  have h := congrArg List.length hsplit
  simp only [List.length_append] at h
  omega

end Iter

/-! ## The invariants of the descents -/

section Invariant

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The bit size of a natural number is at most the number. -/
alias natBitSize_le_self := SymPlGH.Record.Direct.CompileProg.nsz_le_self

/-- The guard address is at most the number of words. -/
theorem guardAddr_le (ws : List GroupWordNode) (h : ℕ) : guardAddr ws h ≤ ws.length := by
  unfold guardAddr
  split_ifs <;> omega

/-- A small token: a reference, a concatenation or the empty word, with node and member of at most `n` bits. -/
def SmallTokW (n : ℕ) (t : DecoTok R ℕ) : Prop :=
  t.1 ≤ 2 ∧ t.2.1 = [] ∧ natBitEncoding.size t.2.2.1 ≤ n ∧ natBitEncoding.size t.2.2.2.1 ≤ n

/-- A small appended word: a product of two addresses of at most `n` bits. -/
def SmallNodeW (n : ℕ) (g : GroupWordNode) : Prop :=
  ∃ a h, g = .mul a h ∧ natBitEncoding.size a ≤ n ∧ natBitEncoding.size h ≤ n

/-- A reference token with small numbers is small. -/
theorem smallTokW_ref {n i x : ℕ} (b : Bool) (hi : natBitEncoding.size i ≤ n) (hx : natBitEncoding.size x ≤ n) :
    SmallTokW (R := R) n (refTokW i x b) := ⟨by simp [refTokW], rfl, hi, hx⟩

/-- The empty token is small. -/
theorem smallTokW_nil (n : ℕ) : SmallTokW (R := R) n nilTokW := ⟨by simp [nilTokW], rfl, by simp [nilTokW],
  by simp [nilTokW]⟩

/-- The concatenation token is small. -/
theorem smallTokW_cat (n : ℕ) : SmallTokW (R := R) n catTokW := ⟨by simp [catTokW], rfl, by simp [catTokW],
  by simp [catTokW]⟩

/-- A small token has bit size at most `4 n + 16`. -/
theorem smallTokW_size {n : ℕ} {t : DecoTok R ℕ} (h : SmallTokW n t) :
    (decoTokBits (R := R) NB).size t ≤ 4 * n + 16 := by
  obtain ⟨a, s, i, g, b⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h2
  have ha : natBitEncoding.size a ≤ 2 := (natBitEncoding_size_mono h1).trans (by decide)
  have hs : (selWordBits (R := R)).size [] = 2 := by simp [selWordBits, listBitEncoding_size, listEncodingTokenCount]
  simp only [decoTokBits, prodBitEncoding_size, boolBitEncoding_size, hs, NB]
  omega

/-- A small node has bit size at most `3 n + 6`. -/
theorem smallNodeW_size {n : ℕ} {g : GroupWordNode} (h : SmallNodeW n g) : gwBits.size g ≤ 3 * n + 6 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  rw [AccProg.gwBits_size_eq]
  have h2 : natBitEncoding.size 2 = 2 := by decide
  simp only [EvenProg.gwCode, h2]
  omega

/-- **The invariant of the descents of a prefix and of a suffix** after `k` steps: a node and a member of at most `n`
bits, at most the given number of letters, at most two kept tokens per step and one final token, all small, and at
most one appended word per step, small, after the words `nw₀`. -/
def WDStOK (n m₀ : ℕ) (nw₀ : List GroupWordNode) (k : ℕ) (st : WDSt R) : Prop :=
  natBitEncoding.size st.2.1 ≤ n ∧ natBitEncoding.size st.2.2.1 ≤ n ∧ st.2.2.2.2.1 ≤ m₀ ∧
    st.2.2.2.2.2.1.length ≤ 2 * k ∧ (∀ t ∈ st.2.2.2.2.2.1, SmallTokW n t) ∧
    (∀ t ∈ st.2.2.2.2.2.2.1, SmallTokW n t) ∧ st.2.2.2.2.2.2.1.length ≤ 1 ∧
    ∃ X, st.2.2.2.2.2.2.2 = nw₀ ++ X ∧ X.length ≤ k ∧ ∀ g ∈ X, SmallNodeW n g

/-- A state with small fields satisfies the prefix descent bound. -/
theorem wOK_mk {n m₀ k i x m : ℕ} {nw₀ : List GroupWordNode} {dn b : Bool} {acc fin : List (DecoTok R ℕ)}
    {nw : List GroupWordNode} (hi : natBitEncoding.size i ≤ n) (hx : natBitEncoding.size x ≤ n) (hm : m ≤ m₀)
    (ha : acc.length ≤ 2 * k) (hat : ∀ t ∈ acc, SmallTokW n t) (hft : ∀ t ∈ fin, SmallTokW n t)
    (hf : fin.length ≤ 1) (hnw : ∃ X, nw = nw₀ ++ X ∧ X.length ≤ k ∧ ∀ g ∈ X, SmallNodeW n g) :
    WDStOK n m₀ nw₀ k (dn, i, x, b, m, acc, fin, nw) :=
  ⟨hi, hx, hm, ha, hat, hft, hf, hnw⟩

/-- The words after an appended product of a member and a guarded decoration stay small. -/
theorem appended_small {n k x : ℕ} {nw₀ X : List GroupWordNode} (ws₀ : List GroupWordNode) (h : ℕ)
    (hXl : X.length ≤ k) (hXs : ∀ g ∈ X, SmallNodeW n g) (hx : natBitEncoding.size x ≤ n)
    (hw : natBitEncoding.size ws₀.length ≤ n) :
    ∃ X', nw₀ ++ X ++ [.mul x (guardAddr ws₀ h)] = nw₀ ++ X' ∧ X'.length ≤ k + 1 ∧ ∀ g ∈ X', SmallNodeW n g := by
  refine ⟨X ++ [.mul x (guardAddr ws₀ h)], by rw [List.append_assoc], ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  intro g hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with hg | rfl
  · exact hXs g hg
  · exact ⟨x, guardAddr ws₀ h, rfl, hx, le_trans (natBitEncoding_size_mono (guardAddr_le ws₀ h)) hw⟩

/-- The member of an appended product is small. -/
theorem appended_member_small {n k N₀ : ℕ} {nw₀ X : List GroupWordNode} (hXl : X.length ≤ k)
    (hN : natBitEncoding.size (N₀ + nw₀.length + k) ≤ n) : natBitEncoding.size (N₀ + (nw₀ ++ X).length) ≤ n := by
  refine le_trans (natBitEncoding_size_mono ?_) hN
  rw [List.length_append]
  omega

/-- **The descent of a prefix keeps the invariant.** -/
theorem takeStepW_ok (C : WDCtx) {n m₀ k : ℕ} {nw₀ : List GroupWordNode} (hP : decoProgramBits.size C.1 ≤ n)
    (hw : natBitEncoding.size C.2.2.1.length ≤ n) (hN : natBitEncoding.size (C.2.2.2 + nw₀.length + k) ≤ n)
    (st : WDSt R) (h : WDStOK n m₀ nw₀ k st) : WDStOK n m₀ nw₀ (k + 1) (takeStepW C st) := by
  obtain ⟨P, lens, ws₀, N₀⟩ := C
  obtain ⟨dn, i, x, b, m, acc, fin, nw⟩ := st
  obtain ⟨hi, hx, hm, ha, hat, hft, hf, X, hX, hXl, hXs⟩ := h
  simp only at hi hx hm ha hat hft hf hX hXl hXs hP hw hN
  subst hX
  obtain ⟨nc, nd, ne⟩ := EvenProg.node_fields (i := i) hP
  have hnw : ∃ X', nw₀ ++ X = nw₀ ++ X' ∧ X'.length ≤ k + 1 ∧ ∀ g ∈ X', SmallNodeW n g := ⟨X, rfl, by omega, hXs⟩
  cases dn
  · simp only [takeStepW, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : lens.getD i 0 ≤ m
    · simp only [hle, ↓reduceIte]
      exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_ref b hi hx) (by simp) hnw
    simp only [hle, ↓reduceIte]
    rcases hn : P.getD i .empty with _ | ⟨⟨x', o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨hh, j⟩
    · exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
    · exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
    · obtain ⟨hl, hr⟩ := nc l r hn
      simp only
      split_ifs
      all_goals first
        | exact wOK_mk hl hx hm (by omega) hat hft hf hnw
        | exact wOK_mk hr hx hm (by omega) hat hft hf hnw
        | exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
        | exact wOK_mk hr hx (by omega) (by simp only [List.length_append, List.length_singleton]; omega)
            (by intro t ht; simp only [List.mem_append, List.mem_singleton] at ht
                rcases ht with ht | rfl
                · exact hat t ht
                · exact smallTokW_ref _ hl hx) hft hf hnw
        | exact wOK_mk hl hx (by omega) (by simp only [List.length_append, List.length_singleton]; omega)
            (by intro t ht; simp only [List.mem_append, List.mem_singleton] at ht
                rcases ht with ht | rfl
                · exact hat t ht
                · exact smallTokW_ref _ hr hx) hft hf hnw
    · have hj := nd j hn
      simp only
      split_ifs
      · exact wOK_mk hj hx hm (by omega) hat hft hf hnw
      · exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
    · have hj := (ne hh j hn).2
      simp only
      split_ifs
      · exact wOK_mk hj (appended_member_small hXl hN) hm (by omega) hat hft hf
          (appended_small ws₀ hh hXl hXs hx hw)
      · exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
  · simp only [takeStepW, ↓reduceIte]
    exact wOK_mk hi hx hm (by omega) hat hft hf hnw

/-- **The descent of a suffix keeps the invariant.** -/
theorem dropStepW_ok (C : WDCtx) {n m₀ k : ℕ} {nw₀ : List GroupWordNode} (hP : decoProgramBits.size C.1 ≤ n)
    (hw : natBitEncoding.size C.2.2.1.length ≤ n) (hN : natBitEncoding.size (C.2.2.2 + nw₀.length + k) ≤ n)
    (st : WDSt R) (h : WDStOK n m₀ nw₀ k st) : WDStOK n m₀ nw₀ (k + 1) (dropStepW C st) := by
  obtain ⟨P, lens, ws₀, N₀⟩ := C
  obtain ⟨dn, i, x, b, m, acc, fin, nw⟩ := st
  obtain ⟨hi, hx, hm, ha, hat, hft, hf, X, hX, hXl, hXs⟩ := h
  simp only at hi hx hm ha hat hft hf hX hXl hXs hP hw hN
  subst hX
  obtain ⟨nc, nd, ne⟩ := EvenProg.node_fields (i := i) hP
  have hnw : ∃ X', nw₀ ++ X = nw₀ ++ X' ∧ X'.length ≤ k + 1 ∧ ∀ g ∈ X', SmallNodeW n g := ⟨X, rfl, by omega, hXs⟩
  have cons2 : ∀ {y : ℕ} (b' : Bool), natBitEncoding.size y ≤ n →
      ∀ t ∈ refTokW y x b' :: catTokW :: acc, SmallTokW (R := R) n t := by
    intro y b' hy t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact smallTokW_ref _ hy hx
    · exact smallTokW_cat n
    · exact hat t ht
  cases dn
  · simp only [dropStepW, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : m = 0
    · simp only [h0, ↓reduceIte]
      exact wOK_mk hi hx (by omega) (by omega) hat (by simpa using smallTokW_ref b hi hx) (by simp) hnw
    simp only [h0, ↓reduceIte]
    by_cases hle : lens.getD i 0 ≤ m
    · simp only [hle, ↓reduceIte]
      exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
    simp only [hle, ↓reduceIte]
    rcases hn : P.getD i .empty with _ | ⟨⟨x', o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨hh, j⟩
    · exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
    · exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
    · obtain ⟨hl, hr⟩ := nc l r hn
      simp only
      split_ifs
      all_goals first
        | exact wOK_mk hl hx (by omega) (by omega) hat hft hf hnw
        | exact wOK_mk hr hx (by omega) (by omega) hat hft hf hnw
        | exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
        | exact wOK_mk hl hx hm (by simp only [List.length_cons]; omega) (cons2 _ hr) hft hf hnw
        | exact wOK_mk hr hx hm (by simp only [List.length_cons]; omega) (cons2 _ hl) hft hf hnw
    · have hj := nd j hn
      simp only
      split_ifs
      · exact wOK_mk hj hx hm (by omega) hat hft hf hnw
      · exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
    · have hj := (ne hh j hn).2
      simp only
      split_ifs
      · exact wOK_mk hj (appended_member_small hXl hN) hm (by omega) hat hft hf
          (appended_small ws₀ hh hXl hXs hx hw)
      · exact wOK_mk hi hx hm (by omega) hat (by simpa using smallTokW_nil n) (by simp) hnw
  · simp only [dropStepW, ↓reduceIte]
    exact wOK_mk hi hx hm (by omega) hat hft hf hnw

/-- **The size of a state of a descent of a prefix or a suffix under the invariant.** -/
theorem wst_size_le {n m₀ k : ℕ} {nw₀ : List GroupWordNode} {st : WDSt R} (h : WDStOK n m₀ nw₀ k st) :
    (wstB R).size st ≤ 20 * n + 2 * natBitEncoding.size m₀ + gwlB.size nw₀ + 8 * (k * (4 * n + 17)) +
      2 * (k * (3 * n + 7)) + 100 := by
  obtain ⟨dn, i, x, b, m, acc, fin, nw⟩ := st
  obtain ⟨hi, hx, hm, ha, hat, hft, hf, X, hX, hXl, hXs⟩ := h
  simp only at hi hx hm ha hat hft hf hX hXl hXs
  subst hX
  have hA := listBitEncoding_size_le _ acc _ fun t ht => smallTokW_size (hat t ht)
  have hF := listBitEncoding_size_le _ fin _ fun t ht => smallTokW_size (hft t ht)
  have hXb := listBitEncoding_size_le _ X _ fun g hg => smallNodeW_size (hXs g hg)
  have happ := listBitEncoding_size_append gwBits nw₀ X
  have hm' : natBitEncoding.size m ≤ natBitEncoding.size m₀ := natBitEncoding_size_mono hm
  have hA' : acc.length * (4 * n + 16 + 1) ≤ 2 * (k * (4 * n + 17)) := by
    calc acc.length * (4 * n + 16 + 1) ≤ (2 * k) * (4 * n + 17) := Nat.mul_le_mul_right _ ha
      _ = 2 * (k * (4 * n + 17)) := by ring
  have hF' : fin.length * (4 * n + 16 + 1) ≤ 1 * (4 * n + 16 + 1) := Nat.mul_le_mul_right _ hf
  have hX' : X.length * (3 * n + 6 + 1) ≤ k * (3 * n + 7) := Nat.mul_le_mul_right _ hXl
  simp only [wstB, decoTokListB, gwlB, prodBitEncoding_size, boolBitEncoding_size, NB] at hA hF hXb happ ⊢
  omega

/-- **The invariant of the descents of a stretch** after `k` steps: an end, a node, a second node and a member of at
most `n` bits, places at most the given ones, and at most one appended word per step, small, after the words `nw₀`. -/
def SStOK (n s₀ e₀ : ℕ) (nw₀ : List GroupWordNode) (k : ℕ) (st : SSt) : Prop :=
  natBitEncoding.size st.2.1 ≤ n ∧ natBitEncoding.size st.2.2.1 ≤ n ∧ natBitEncoding.size st.2.2.2.1 ≤ n ∧
    natBitEncoding.size st.2.2.2.2.1 ≤ n ∧ st.2.2.2.2.2.2.1 ≤ s₀ ∧ st.2.2.2.2.2.2.2.1 ≤ e₀ ∧
    ∃ X, st.2.2.2.2.2.2.2.2 = nw₀ ++ X ∧ X.length ≤ k ∧ ∀ g ∈ X, SmallNodeW n g

/-- A state with small fields satisfies the stretch descent bound. -/
theorem sOK_mk {n s₀ e₀ k κ i r x s e : ℕ} {nw₀ : List GroupWordNode} {dn b : Bool} {nw : List GroupWordNode}
    (hκ : natBitEncoding.size κ ≤ n) (hi : natBitEncoding.size i ≤ n) (hr : natBitEncoding.size r ≤ n)
    (hx : natBitEncoding.size x ≤ n) (hs : s ≤ s₀) (he : e ≤ e₀)
    (hnw : ∃ X, nw = nw₀ ++ X ∧ X.length ≤ k ∧ ∀ g ∈ X, SmallNodeW n g) :
    SStOK n s₀ e₀ nw₀ k (dn, κ, i, r, x, b, s, e, nw) :=
  ⟨hκ, hi, hr, hx, hs, he, hnw⟩

/-- **The descent of a stretch keeps the invariant.** -/
theorem sliceStepW_ok (C : WDCtx) {n s₀ e₀ k : ℕ} {nw₀ : List GroupWordNode} (h3 : 2 ≤ n)
    (hP : decoProgramBits.size C.1 ≤ n) (hw : natBitEncoding.size C.2.2.1.length ≤ n)
    (hN : natBitEncoding.size (C.2.2.2 + nw₀.length + k) ≤ n) (st : SSt) (h : SStOK n s₀ e₀ nw₀ k st) :
    SStOK n s₀ e₀ nw₀ (k + 1) (sliceStepW C st) := by
  obtain ⟨P, lens, ws₀, N₀⟩ := C
  obtain ⟨dn, κ, i, r₀, x, b, s, e, nw⟩ := st
  obtain ⟨hκ, hi, hr₀, hx, hs, he, X, hX, hXl, hXs⟩ := h
  simp only at hκ hi hr₀ hx hs he hX hXl hXs hP hw hN
  subst hX
  obtain ⟨nc, nd, ne⟩ := EvenProg.node_fields (i := i) hP
  have hnw : ∃ X', nw₀ ++ X = nw₀ ++ X' ∧ X'.length ≤ k + 1 ∧ ∀ g ∈ X', SmallNodeW n g := ⟨X, rfl, by omega, hXs⟩
  have hk : ∀ c, c ≤ 3 → natBitEncoding.size c ≤ n := fun c hc =>
    (natBitEncoding_size_mono hc).trans ((by decide : natBitEncoding.size 3 ≤ 2).trans h3)
  cases dn
  · simp only [sliceStepW, Bool.false_eq_true, ↓reduceIte]
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte]
      exact sOK_mk (hk 0 (by omega)) hi hr₀ hx (by omega) he hnw
    simp only [hs0, ↓reduceIte]
    by_cases hle : lens.getD i 0 ≤ e
    · simp only [hle, ↓reduceIte]
      exact sOK_mk (hk 1 (by omega)) hi hr₀ hx hs he hnw
    simp only [hle, ↓reduceIte]
    rcases hn : P.getD i .empty with _ | ⟨⟨x', o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | j | ⟨hh, j⟩
    · exact sOK_mk (hk 3 le_rfl) hi hr₀ hx hs he hnw
    · exact sOK_mk (hk 3 le_rfl) hi hr₀ hx hs he hnw
    · obtain ⟨hl, hr⟩ := nc l r hn
      simp only
      split_ifs
      all_goals first
        | exact sOK_mk hκ hl hr₀ hx hs he hnw
        | exact sOK_mk hκ hr hr₀ hx hs he hnw
        | exact sOK_mk hκ hl hr₀ hx (by omega) (by omega) hnw
        | exact sOK_mk hκ hr hr₀ hx (by omega) (by omega) hnw
        | exact sOK_mk (hk 2 (by omega)) hl hr hx hs (by omega) hnw
        | exact sOK_mk (hk 2 (by omega)) hr hl hx hs (by omega) hnw
        | exact sOK_mk (hk 3 le_rfl) hi hr₀ hx hs he hnw
    · have hj := nd j hn
      simp only
      split_ifs
      · exact sOK_mk hκ hj hr₀ hx hs he hnw
      · exact sOK_mk (hk 3 le_rfl) hi hr₀ hx hs he hnw
    · have hj := (ne hh j hn).2
      simp only
      split_ifs
      · exact sOK_mk hκ hj hr₀ (appended_member_small hXl hN) hs he (appended_small ws₀ hh hXl hXs hx hw)
      · exact sOK_mk (hk 3 le_rfl) hi hr₀ hx hs he hnw
  · simp only [sliceStepW, ↓reduceIte]
    exact sOK_mk hκ hi hr₀ hx hs he hnw

/-- **The size of a state of a descent of a stretch under the invariant.** -/
theorem sst_size_le {n s₀ e₀ k : ℕ} {nw₀ : List GroupWordNode} {st : SSt} (h : SStOK n s₀ e₀ nw₀ k st) :
    sstB.size st ≤ 8 * n + 2 * natBitEncoding.size s₀ + 2 * natBitEncoding.size e₀ + gwlB.size nw₀ +
      2 * (k * (3 * n + 7)) + 40 := by
  obtain ⟨dn, κ, i, r, x, b, s, e, nw⟩ := st
  obtain ⟨hκ, hi, hr, hx, hs, he, X, hX, hXl, hXs⟩ := h
  simp only at hκ hi hr hx hs he hX hXl hXs
  subst hX
  have hXb := listBitEncoding_size_le _ X _ fun g hg => smallNodeW_size (hXs g hg)
  have happ := listBitEncoding_size_append gwBits nw₀ X
  have hs' : natBitEncoding.size s ≤ natBitEncoding.size s₀ := natBitEncoding_size_mono hs
  have he' : natBitEncoding.size e ≤ natBitEncoding.size e₀ := natBitEncoding_size_mono he
  have hX' : X.length * (3 * n + 6 + 1) ≤ k * (3 * n + 7) := Nat.mul_le_mul_right _ hXl
  simp only [sstB, gwlB, prodBitEncoding_size, boolBitEncoding_size, NB] at hXb happ ⊢
  omega

end Invariant

/-! ## The descents as capped iterations -/

section Descent

variable {S : Type} {SB : BitEncoding S}

/-- The fuel of a descent: one step per node of the program and one more. -/
def wFuelProgram : Program (WDCtx × S) (List Unit) (prodBitEncoding wdcB SB) (listBitEncoding unitBitEncoding) :=
  consP (constant _ unitBitEncoding ()) ((mapFramedList (constant decoNodeBits unitBitEncoding ())).comp cxProgram)

/-- Running the program `wFuelProgram (SB := SB)` on `z` returns `() :: z.1.1.map (fun _ => ())`. -/
@[simp] theorem wFuelProgram_run (z : WDCtx × S) : (wFuelProgram (SB := SB)).run z = () :: z.1.1.map (fun _ => ()) := by
  simp only [wFuelProgram, consP_run, Program.comp_run, mapFramedList_run, cxProgram_run, constant_run]

/-- The constant of the cap of the descents. -/
def wCapK : ℕ := 1000

/-- **A descent with group-word members**: the state after one step per node of the program and one more, as a
capped iteration. -/
def wDescentProgram (stepP : Program (WDCtx × S) S (prodBitEncoding wdcB SB) SB) (reset : WDCtx × S) :
    Program (WDCtx × S) S (prodBitEncoding wdcB SB) SB :=
  (projectSecond wdcB SB).comp ((iterCapProgram stepP reset wCapK 2).comp
    ((Program.identity (prodBitEncoding wdcB SB)).fanout wFuelProgram))

/-- Running the descent program iterates the step from the start. -/
theorem wDescentProgram_run (stepP : Program (WDCtx × S) S (prodBitEncoding wdcB SB) SB) (F : WDCtx → S → S)
    (hF : ∀ c s, stepP.run (c, s) = F c s) (reset : WDCtx × S) (c : WDCtx) (s₀ : S)
    (hb : ∀ k ≤ (() :: c.1.map (fun _ => ())).length, (prodBitEncoding wdcB SB).size (c, (F c)^[k] s₀) ≤
      wCapK * ((prodBitEncoding (prodBitEncoding wdcB SB) (listBitEncoding unitBitEncoding)).size
        ((c, s₀), () :: c.1.map (fun _ => ())) + 1) ^ 2) :
    (wDescentProgram stepP reset).run (c, s₀) = (F c)^[c.1.length + 1] s₀ := by
  have e1 : (wDescentProgram stepP reset).run (c, s₀) =
      ((iterCapProgram stepP reset wCapK 2).run ((c, s₀), () :: c.1.map (fun _ => ()))).2 := by
    simp only [wDescentProgram, Program.comp_run, Program.fanout_run, wFuelProgram_run]
    rfl
  rw [e1, iterCapProgram_run stepP F hF reset wCapK 2 c s₀ _ hb]
  simp

end Descent

section Bounds

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **Every state of a descent of a prefix or a suffix fits the cap**, its invariant kept by the step. -/
theorem wDescent_bound (F : WDCtx → WDSt R → WDSt R)
    (hok : ∀ (C : WDCtx) (n m₀ k : ℕ) (nw₀ : List GroupWordNode), decoProgramBits.size C.1 ≤ n →
      natBitEncoding.size C.2.2.1.length ≤ n → natBitEncoding.size (C.2.2.2 + nw₀.length + k) ≤ n →
      ∀ st, WDStOK n m₀ nw₀ k st → WDStOK n m₀ nw₀ (k + 1) (F C st))
    (c : WDCtx) (i x : ℕ) (b : Bool) (m : ℕ) (nw : List GroupWordNode) :
    ∀ k ≤ (() :: c.1.map (fun _ => ())).length,
      (prodBitEncoding wdcB (wstB R)).size (c, (F c)^[k] (false, i, x, b, m, [], [], nw)) ≤
        wCapK * ((prodBitEncoding (prodBitEncoding wdcB (wstB R)) (listBitEncoding unitBitEncoding)).size
          ((c, (false, i, x, b, m, [], [], nw)), () :: c.1.map (fun _ => ())) + 1) ^ 2 := by
  obtain ⟨P, lens, ws₀, N₀⟩ := c
  intro k hk
  generalize hA : (prodBitEncoding (prodBitEncoding wdcB (wstB R)) (listBitEncoding unitBitEncoding)).size
    (((P, lens, ws₀, N₀), (false, i, x, b, m, [], [], nw)), () :: P.map (fun _ => ())) = A
  have eA := hA
  simp only [prodBitEncoding_size, wdcB, wstB, decoTokListB, gwlB, boolBitEncoding_size, NB] at eA
  have hlenP := length_le_listBitEncodingSize unitBitEncoding (() :: P.map (fun _ => ()))
  have hws := length_le_listBitEncodingSize gwBits ws₀
  have hnw := length_le_listBitEncodingSize gwBits nw
  simp only [List.length_cons, List.length_map] at hk hlenP
  have hPn : decoProgramBits.size P ≤ 3 * A + 3 := by omega
  have hwn : natBitEncoding.size ws₀.length ≤ 3 * A + 3 := (natBitSize_le_self _).trans (by omega)
  have hNn : ∀ k' ≤ P.length + 1, natBitEncoding.size (N₀ + nw.length + k') ≤ 3 * A + 3 := by
    intro k' hk'
    have h1 := natBitEncoding_size_add_le N₀ (nw.length + k')
    have h2 := natBitSize_le_self (nw.length + k')
    rw [← Nat.add_assoc] at h1
    omega
  have inv : ∀ k' ≤ P.length + 1,
      WDStOK (3 * A + 3) m nw k' ((F (P, lens, ws₀, N₀))^[k'] (false, i, x, b, m, [], [], nw)) := by
    intro k' hk'
    induction k' with
    | zero =>
        exact wOK_mk (by omega) (by omega) le_rfl (by simp) (by simp) (by simp) (by simp)
          ⟨[], by simp, by simp, by simp⟩
    | succ k' ih =>
        rw [Function.iterate_succ_apply']
        exact hok _ _ m k' nw hPn hwn (hNn k' (by omega)) _ (ih (by omega))
  have hsz := wst_size_le (inv k hk)
  have e1 : k * (4 * (3 * A + 3) + 17) ≤ 12 * (A * A) + 29 * A := by
    calc k * (4 * (3 * A + 3) + 17) ≤ A * (4 * (3 * A + 3) + 17) := Nat.mul_le_mul_right _ (by omega)
      _ = 12 * (A * A) + 29 * A := by ring
  have e2 : k * (3 * (3 * A + 3) + 7) ≤ 9 * (A * A) + 16 * A := by
    calc k * (3 * (3 * A + 3) + 7) ≤ A * (3 * (3 * A + 3) + 7) := Nat.mul_le_mul_right _ (by omega)
      _ = 9 * (A * A) + 16 * A := by ring
  have e3 : wCapK * (A + 1) ^ 2 = 1000 * (A * A) + 2000 * A + 1000 := by
    simp only [wCapK]
    ring
  rw [e3, prodBitEncoding_size]
  generalize (F (P, lens, ws₀, N₀))^[k] (false, i, x, b, m, [], [], nw) = st at hsz ⊢
  generalize (wstB R).size st = ss at hsz ⊢
  simp only [gwlB] at hsz
  simp only [wdcB, gwlB, prodBitEncoding_size, NB]
  omega

/-- **Every state of a descent of a stretch fits the cap**, its invariant kept by the step. -/
theorem sDescent_bound (c : WDCtx) (κ i r x : ℕ) (b : Bool) (s e : ℕ) (nw : List GroupWordNode) :
    ∀ k ≤ (() :: c.1.map (fun _ => ())).length,
      (prodBitEncoding wdcB sstB).size (c, (sliceStepW c)^[k] (false, κ, i, r, x, b, s, e, nw)) ≤
        wCapK * ((prodBitEncoding (prodBitEncoding wdcB sstB) (listBitEncoding unitBitEncoding)).size
          ((c, (false, κ, i, r, x, b, s, e, nw)), () :: c.1.map (fun _ => ())) + 1) ^ 2 := by
  obtain ⟨P, lens, ws₀, N₀⟩ := c
  intro k hk
  generalize hA : (prodBitEncoding (prodBitEncoding wdcB sstB) (listBitEncoding unitBitEncoding)).size
    (((P, lens, ws₀, N₀), (false, κ, i, r, x, b, s, e, nw)), () :: P.map (fun _ => ())) = A
  have eA := hA
  simp only [prodBitEncoding_size, wdcB, sstB, gwlB, boolBitEncoding_size, NB] at eA
  have hlenP := length_le_listBitEncodingSize unitBitEncoding (() :: P.map (fun _ => ()))
  have hws := length_le_listBitEncodingSize gwBits ws₀
  have hnw := length_le_listBitEncodingSize gwBits nw
  simp only [List.length_cons, List.length_map] at hk hlenP
  have hPn : decoProgramBits.size P ≤ 3 * A + 3 := by omega
  have hwn : natBitEncoding.size ws₀.length ≤ 3 * A + 3 := (natBitSize_le_self _).trans (by omega)
  have hNn : ∀ k' ≤ P.length + 1, natBitEncoding.size (N₀ + nw.length + k') ≤ 3 * A + 3 := by
    intro k' hk'
    have h1 := natBitEncoding_size_add_le N₀ (nw.length + k')
    have h2 := natBitSize_le_self (nw.length + k')
    rw [← Nat.add_assoc] at h1
    omega
  have inv : ∀ k' ≤ P.length + 1,
      SStOK (3 * A + 3) s e nw k' ((sliceStepW (P, lens, ws₀, N₀))^[k'] (false, κ, i, r, x, b, s, e, nw)) := by
    intro k' hk'
    induction k' with
    | zero =>
        exact sOK_mk (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl ⟨[], by simp, by simp, by simp⟩
    | succ k' ih =>
        rw [Function.iterate_succ_apply']
        exact sliceStepW_ok _ (by omega) hPn hwn (hNn k' (by omega)) _ (ih (by omega))
  have hsz := sst_size_le (inv k hk)
  have e2 : k * (3 * (3 * A + 3) + 7) ≤ 9 * (A * A) + 16 * A := by
    calc k * (3 * (3 * A + 3) + 7) ≤ A * (3 * (3 * A + 3) + 7) := Nat.mul_le_mul_right _ (by omega)
      _ = 9 * (A * A) + 16 * A := by ring
  have e3 : wCapK * (A + 1) ^ 2 = 1000 * (A * A) + 2000 * A + 1000 := by
    simp only [wCapK]
    ring
  rw [e3, prodBitEncoding_size]
  generalize (sliceStepW (P, lens, ws₀, N₀))^[k] (false, κ, i, r, x, b, s, e, nw) = st at hsz ⊢
  generalize sstB.size st = ss at hsz ⊢
  simp only [gwlB] at hsz
  simp only [wdcB, gwlB, prodBitEncoding_size, NB]
  omega

variable (R) in
/-- **The descent of a prefix with group-word members as a program.** -/
def takeDescProgram : Program (WDCtx × WDSt R) (WDSt R) (prodBitEncoding wdcB (wstB R)) (wstB R) :=
  wDescentProgram (takeStepWP R) (([], [], [], 0), (true, 0, 0, false, 0, [], [], []))

variable (R) in
/-- **The descent of a suffix with group-word members as a program.** -/
def dropDescP : Program (WDCtx × WDSt R) (WDSt R) (prodBitEncoding wdcB (wstB R)) (wstB R) :=
  wDescentProgram (dropStepWP R) (([], [], [], 0), (true, 0, 0, false, 0, [], [], []))

/-- **The descent of a stretch as a program.** -/
def sliceDescProgram : Program (WDCtx × SSt) SSt (prodBitEncoding wdcB sstB) sstB :=
  wDescentProgram sliceStepWP (([], [], [], 0), (true, 0, 0, 0, 0, false, 0, 0, []))

/-- Running the program `takeDescProgram R` on `(c, (false, i, x, b, m, [], [], nw))` returns `(takeStepW
c)^[c.1.length + 1] (false, i, x, b, m, [], [], nw)`. -/
theorem takeDescProgram_run (c : WDCtx) (i x : ℕ) (b : Bool) (m : ℕ) (nw : List GroupWordNode) :
    (takeDescProgram R).run (c, (false, i, x, b, m, [], [], nw)) =
      (takeStepW c)^[c.1.length + 1] (false, i, x, b, m, [], [], nw) :=
  wDescentProgram_run (takeStepWP R) takeStepW takeStepWP_run _ c _
    (wDescent_bound takeStepW (fun C _ _ _ _ hP hw hN st h => takeStepW_ok C hP hw hN st h) c i x b m nw)

/-- Running the program `dropDescP R` on `(c, (false, i, x, b, m, [], [], nw))` returns `(dropStepW
c)^[c.1.length + 1] (false, i, x, b, m, [], [], nw)`. -/
theorem dropDescP_run (c : WDCtx) (i x : ℕ) (b : Bool) (m : ℕ) (nw : List GroupWordNode) :
    (dropDescP R).run (c, (false, i, x, b, m, [], [], nw)) =
      (dropStepW c)^[c.1.length + 1] (false, i, x, b, m, [], [], nw) :=
  wDescentProgram_run (dropStepWP R) dropStepW dropStepWP_run _ c _
    (wDescent_bound dropStepW (fun C _ _ _ _ hP hw hN st h => dropStepW_ok C hP hw hN st h) c i x b m nw)

/-- Running the program `sliceDescProgram` on `(c, (false, κ, i, r, x, b, s, e, nw))` returns `(sliceStepW
c)^[c.1.length + 1] (false, κ, i, r, x, b, s, e, nw)`. -/
theorem sliceDescProgram_run (c : WDCtx) (κ i r x : ℕ) (b : Bool) (s e : ℕ) (nw : List GroupWordNode) :
    sliceDescProgram.run (c, (false, κ, i, r, x, b, s, e, nw)) =
      (sliceStepW c)^[c.1.length + 1] (false, κ, i, r, x, b, s, e, nw) :=
  wDescentProgram_run sliceStepWP sliceStepW sliceStepWP_run _ c _ (sDescent_bound c κ i r x b s e nw)

end Bounds

/-! ## The letters of a node between two places as one program -/

section SliceAll

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The input of a stretch: the context, then the node, member, orientation, places and words appended so far. -/
abbrev SliceIn := WDCtx × (ℕ × ℕ × Bool × ℕ × ℕ × List GroupWordNode)

/-- The encoding of the input of a stretch. -/
abbrev sliceInB : BitEncoding SliceIn :=
  prodBitEncoding wdcB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding NB
    (prodBitEncoding NB gwlB)))))

/-- The fields of the input of a stretch. -/
def siC : Program SliceIn WDCtx sliceInB wdcB := projectFirst _ _
/-- The program reading the address of a slice input. -/
def siI : Program SliceIn ℕ sliceInB NB := (projectFirst NB _).comp (projectSecond wdcB _)
/-- The program reading the member of a slice input. -/
def siX : Program SliceIn ℕ sliceInB NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond wdcB _))
/-- The program reading the orientation of a slice input. -/
def siB : Program SliceIn Bool sliceInB BB :=
  (projectFirst BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond wdcB _)))
/-- The program reading the start place of a slice input. -/
def siS : Program SliceIn ℕ sliceInB NB :=
  (projectFirst NB _).comp ((projectSecond BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (projectSecond wdcB _))))
/-- The program reading the end place of a slice input. -/
def siE : Program SliceIn ℕ sliceInB NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp (projectSecond wdcB _)))))
/-- The program reading the group word nodes of a slice input. -/
def siNw : Program SliceIn (List GroupWordNode) sliceInB gwlB :=
  (projectSecond NB gwlB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp (projectSecond wdcB _)))))

/-- Running the program `siC` on `z` returns `z.1`. -/
@[simp] theorem siC_run (z : SliceIn) : siC.run z = z.1 := rfl
/-- Running the program `siI` on `z` returns `z.2.1`. -/
@[simp] theorem siI_run (z : SliceIn) : siI.run z = z.2.1 := rfl
/-- Running the program `siX` on `z` returns `z.2.2.1`. -/
@[simp] theorem siX_run (z : SliceIn) : siX.run z = z.2.2.1 := rfl
/-- Running the program `siB` on `z` returns `z.2.2.2.1`. -/
@[simp] theorem siB_run (z : SliceIn) : siB.run z = z.2.2.2.1 := rfl
/-- Running the program `siS` on `z` returns `z.2.2.2.2.1`. -/
@[simp] theorem siS_run (z : SliceIn) : siS.run z = z.2.2.2.2.1 := rfl
/-- Running the program `siE` on `z` returns `z.2.2.2.2.2.1`. -/
@[simp] theorem siE_run (z : SliceIn) : siE.run z = z.2.2.2.2.2.1 := rfl
/-- Running the program `siNw` on `z` returns `z.2.2.2.2.2.2`. -/
@[simp] theorem siNw_run (z : SliceIn) : siNw.run z = z.2.2.2.2.2.2 := rfl

variable (R) in
/-- **The tokens and the appended words of the letters of a node between two places**, as one program: the descent
of the stretch, then the descent of a suffix and of a prefix at its end, as the end demands. -/
def sliceAllProgram :
    Program SliceIn (List (DecoTok R ℕ) × List GroupWordNode) sliceInB (prodBitEncoding (decoTokListB R) gwlB) :=
  let F : Program SliceIn Bool sliceInB BB := constant _ BB false
  let nil0 : Program SliceIn (List (DecoTok R ℕ)) sliceInB (decoTokListB R) := constant _ _ []
  let s0 : Program SliceIn SSt sliceInB sstB := F.fanout ((natProgram 0).fanout (siI.fanout ((natProgram 0).fanout
    (siX.fanout (siB.fanout (siS.fanout (siE.fanout siNw)))))))
  let zS : Program SliceIn (WDCtx × SSt) sliceInB (prodBitEncoding wdcB sstB) :=
    siC.fanout (sliceDescProgram.comp (siC.fanout s0))
  let κ := ssK.comp zS
  let d0 : Program SliceIn (WDSt R) sliceInB (wstB R) := F.fanout ((ssI.comp zS).fanout ((ssX.comp zS).fanout
    ((ssB.comp zS).fanout ((ssS.comp zS).fanout (nil0.fanout (nil0.fanout (ssNew.comp zS)))))))
  let zD : Program SliceIn (WDCtx × WDSt R) sliceInB (prodBitEncoding wdcB (wstB R)) :=
    siC.fanout ((dropDescP R).comp (siC.fanout d0))
  let t0 : Program SliceIn (WDSt R) sliceInB (wstB R) := F.fanout ((ifProgram (isNatProgram κ 2) (ssR.comp zS) (ssI.comp zS)).fanout
    ((ssX.comp zS).fanout ((ssB.comp zS).fanout ((ssE.comp zS).fanout (nil0.fanout (nil0.fanout
      (ifProgram (isNatProgram κ 2) (wsNew.comp zD) (ssNew.comp zS))))))))
  let zT : Program SliceIn (WDCtx × WDSt R) sliceInB (prodBitEncoding wdcB (wstB R)) :=
    siC.fanout ((takeDescProgram R).comp (siC.fanout t0))
  let catL : Program SliceIn (List (DecoTok R ℕ)) sliceInB (decoTokListB R) := constant _ _ [catTokW]
  let tOut := appP (appP (wsAcc.comp zT) (wsFin.comp zT))
    ((mapFramedList (constant (decoTokBits (R := R) NB) (decoTokBits NB) catTokW)).comp (wsAcc.comp zT))
  let dOut := appP (wsFin.comp zD) (wsAcc.comp zD)
  let toks := ifProgram (isNatProgram κ 0) tOut (ifProgram (isNatProgram κ 1) dOut (ifProgram (isNatProgram κ 2) (appP (appP dOut tOut) catL)
    (constant _ _ [nilTokW])))
  let words := ifProgram (isNatProgram κ 0) (wsNew.comp zT) (ifProgram (isNatProgram κ 1) (wsNew.comp zD) (ifProgram (isNatProgram κ 2) (wsNew.comp zT)
    (ssNew.comp zS)))
  toks.fanout words

/-- The start of the descent of the suffix after the descent of a stretch. -/
def sliceDrop0 (st : SSt) : WDSt R :=
  (false, st.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, [], [], st.2.2.2.2.2.2.2.2)

/-- The start of the descent of the prefix after the descents of a stretch and of the suffix. -/
def sliceTake0 (st : SSt) (d : WDSt R) : WDSt R :=
  (false, if st.2.1 = 2 then st.2.2.2.1 else st.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, [], [],
    if st.2.1 = 2 then d.2.2.2.2.2.2.2 else st.2.2.2.2.2.2.2.2)

/-- **The tokens and the words of a stretch** from the end of its descent and the ends of the descents of a suffix and
of a prefix after it. -/
def sliceOutOf (st : SSt) (d t : WDSt R) : List (DecoTok R ℕ) × List GroupWordNode :=
  (if st.2.1 = 0 then takeOutW t else if st.2.1 = 1 then dropOutW d
    else if st.2.1 = 2 then dropOutW d ++ takeOutW t ++ [catTokW] else [nilTokW],
   if st.2.1 = 0 then t.2.2.2.2.2.2.2 else if st.2.1 = 1 then d.2.2.2.2.2.2.2
    else if st.2.1 = 2 then t.2.2.2.2.2.2.2 else st.2.2.2.2.2.2.2.2)

/-- The end of the descent of a stretch. -/
def sliceEnd (z : SliceIn) : SSt :=
  (sliceStepW z.1)^[z.1.1.length + 1]
    (false, 0, z.2.1, 0, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2)

/-- The end of the descent of the suffix after the descent of a stretch. -/
def sliceDropEnd (z : SliceIn) : WDSt R := (dropStepW z.1)^[z.1.1.length + 1] (sliceDrop0 (sliceEnd z))

/-- The end of the descent of the prefix after the descents of a stretch and of the suffix. -/
def sliceTakeEnd (z : SliceIn) : WDSt R :=
  (takeStepW z.1)^[z.1.1.length + 1] (sliceTake0 (sliceEnd z) (sliceDropEnd (R := R) z))

/-- A constant program runs as a constant function. -/
alias constant_run_eq := SymPlGH.Record.Direct.CompileProg.constant_run_fun

/-- **The program runs the three descents** and reads the tokens and the words off their ends. -/
theorem sliceAllProgram_run_eq (z : SliceIn) :
    (sliceAllProgram R).run z = sliceOutOf (sliceEnd z) (sliceDropEnd z) (sliceTakeEnd z) := by
  obtain ⟨c, i, x, b, s, e, nw⟩ := z
  simp only [sliceAllProgram, Program.fanout_run, Program.comp_run, siC_run, siI_run, siX_run, siB_run, siS_run, siE_run,
    siNw_run, constant_run, natProgram_run, sliceDescProgram_run, ssK_run, ssI_run, ssR_run, ssX_run, ssB_run, ssS_run, ssE_run,
    ssNew_run, dropDescP_run, ifProgram_run, isNatProgram_run, decide_eq_true_eq, takeDescProgram_run, wsAcc_run, wsFin_run, wsNew_run,
    appP_run, mapFramedList_run, constant_run_eq, List.map_const']
  rfl

/-- **The ends of the three descents give the tokens of a stretch and the words it appends.** -/
theorem sliceOutOf_of_ends {P : DecoProgram} {ws₀ : List GroupWordNode} {N₀ : ℕ} {nw : List GroupWordNode}
    {σ : DecoSel R ℕ × List GroupWordNode} {st : SSt} {d t : WDSt R} (hS : SliceEnd P ws₀ N₀ nw σ st)
    (hD : DropEnd [] (refDropV (R := R) P ws₀ st.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1
      (N₀ + st.2.2.2.2.2.2.2.2.length)) st.2.2.2.2.2.2.2.2 d)
    (hT : TakeEnd [] (refTakeV (R := R) P ws₀ (if st.2.1 = 2 then st.2.2.2.1 else st.2.2.1) st.2.2.2.2.1
      st.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1
      (N₀ + (if st.2.1 = 2 then d.2.2.2.2.2.2.2 else st.2.2.2.2.2.2.2.2).length))
      (if st.2.1 = 2 then d.2.2.2.2.2.2.2 else st.2.2.2.2.2.2.2.2) t) :
    sliceOutOf st d t = (σ.1.tokens, nw ++ σ.2) := by
  obtain ⟨dn, κ, i, r, x, b, s, e, nw'⟩ := st
  obtain ⟨-, X, hX, h1, h2⟩ := hS
  obtain ⟨-, hd2, hd3⟩ := hD
  obtain ⟨-, ht2, ht3⟩ := hT
  change nw' = nw ++ X at hX
  subst hX
  simp only [sliceResultV] at h1 h2
  dsimp only at hd2 hd3 ht2 ht3
  simp only [List.nil_append, List.length_nil, List.replicate_zero, List.append_nil] at ht2 hd2
  rw [← h1, ← h2]
  by_cases k0 : κ = 0
  · subst k0
    simp [sliceOutOf, ht2, ht3]
  by_cases k1 : κ = 1
  · subst k1
    simp [sliceOutOf, hd2, hd3]
  by_cases k2 : κ = 2
  · subst k2
    simp [sliceOutOf, hd2, hd3, ht2, ht3, Nat.add_assoc]
  · simp [sliceOutOf, k0, k1, k2]

/-- **The program gives the tokens of `refSliceV` and the words appended after the words given.** -/
theorem sliceAllProgram_run (P : DecoProgram) (ws₀ : List GroupWordNode) (N₀ i x : ℕ) (b : Bool) (s e : ℕ)
    (nw : List GroupWordNode) :
    (sliceAllProgram R).run ((P, lensOf P, ws₀, N₀), (i, x, b, s, e, nw)) =
      ((refSliceV (R := R) P ws₀ i x b s e (N₀ + nw.length)).1.tokens,
        nw ++ (refSliceV (R := R) P ws₀ i x b s e (N₀ + nw.length)).2) := by
  rw [sliceAllProgram_run_eq]
  have hS := sliceW_iterate (R := R) P ws₀ N₀ i 0 0 x b s e nw (P.length + 1) (by omega)
  set st := sliceEnd ((P, lensOf P, ws₀, N₀), (i, x, b, s, e, nw)) with hst
  have hD := dropW_iterate (R := R) P ws₀ N₀ st.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 [] []
    st.2.2.2.2.2.2.2.2 (P.length + 1) (by omega)
  have hT := takeW_iterate (R := R) P ws₀ N₀ (if st.2.1 = 2 then st.2.2.2.1 else st.2.2.1) st.2.2.2.2.1
    st.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1 [] []
    (if st.2.1 = 2 then (sliceDropEnd (R := R) ((P, lensOf P, ws₀, N₀), (i, x, b, s, e, nw))).2.2.2.2.2.2.2
      else st.2.2.2.2.2.2.2.2) (P.length + 1) (by omega)
  exact sliceOutOf_of_ends hS hD hT

end SliceAll

end SymPlGH.Record.Direct
