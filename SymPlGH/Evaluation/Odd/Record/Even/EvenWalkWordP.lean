module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnv
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkKeys
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkDen
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTabs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSegs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermSplit
public import SymPlGH.Complexity.Structured.FramedListDropLast
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# The word nodes as programs

Lemma 14.37. The blocks of the
walk at the word nodes, on the environment and the frame: a read cup and a read cap by the loop over the keys of the
segments of their oracle value, read off its tokens, in the tables of the program (`cupBlockProgram`, `capBlockProgram`); a
transport at the key of its decorated input word, its output the slot of the current carried to the new current
followed by the rest of its moved input (`trBlockP`); an identity along its input (`idBlockProgram`); a table entry of kind F
in the fixed table at its short port words, the slots of its oracle value and its input (`kfBlockProgram`). The key of a
transport is read off the oracle tokens (`refKeyProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CToken ctokenBits DecoNode decoNodeBits Word Letter)
open SymPlGH.Record.Direct.CompileProg (NB BB RB WInfo wIsB ifProgram ifProgram_run portBWProgram portBWProgram_run portBW)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Keys

variable {I : Type} {eI : BitEncoding I}

variable (R) in
/-- The encoding of a key of a word node: a node, a member and an orientation. -/
abbrev key3Bits : BitEncoding (ℕ × R.Perms × Bool) := prodBitEncoding NB (prodBitEncoding permsBits BB)

/-- **The key of a transport from the tokens of its decorated input word**, as a program. -/
def refKeyProgram (ts : Program I (List (Tok R)) eI (termBits R)) :
    Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R)) :=
  let n : Program I ℕ eI NB := (lengthFramedList _).comp ts
  let hd : Program I (Tok R) eI (tokBits R) := getDP (constant _ NB 0) ts default
  let key : Program I (ℕ × R.Perms × Bool) eI (key3Bits R) := (tokNode hd).fanout ((tokMember hd).fanout (tokOrient hd))
  let no : Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R)) := constant _ _ none
  ifProgram (isNatProgram n 1) (ifProgram (isNatProgram (tokTag hd) 1) ((optionSome _).comp key) no) no

/-- The program of the reference key of a term returns `refKey`. -/
@[simp] theorem refKeyProgram_run (ts : Program I (List (Tok R)) eI (termBits R)) (x : I) :
    (refKeyProgram ts).run x = refKey (ts.run x) := by
  simp only [refKeyProgram, ifProgram_run, isNatProgram_run, tokTag_run, getDP_run, constant_run, Program.comp_run,
    lengthFramedList_run, Program.fanout_run, optionSome_run, tokNode_run, tokMember_run, tokOrient_run]
  unfold refKey
  rw [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?]
  by_cases h1 : (ts.run x).length = 1 <;> by_cases h2 : (((ts.run x).head?).getD default).1 = 1 <;> simp [h1, h2]

/-- The node of an optional key, `0` without a key. -/
def kJ (k : Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R))) : Program I ℕ eI NB :=
  optCaseE k ((projectFirst _ _).comp (projectFirst _ _)) (constant _ NB 0)
/-- The member of an optional key, `1` without a key. -/
def kG (k : Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R))) : Program I R.Perms eI permsBits :=
  optCaseE k ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))) (constant _ _ 1)
/-- The orientation of an optional key, `false` without a key. -/
def kB (k : Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R))) : Program I Bool eI BB :=
  optCaseE k ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))) (constant _ BB false)
/-- Whether there is a key. -/
def kSome (k : Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R))) : Program I Bool eI BB :=
  optCaseE k (constant _ BB true) (constant _ BB false)

/-- The node of an optional key, or `0`. -/
@[simp] theorem kJ_run (k : Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R))) (x : I) :
    (kJ k).run x = ((k.run x).map (·.1)).getD 0 := by
  unfold kJ; rw [optCaseE_run]; cases k.run x <;> rfl
/-- The member of an optional key, or `1`. -/
@[simp] theorem kG_run (k : Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R))) (x : I) :
    (kG k).run x = ((k.run x).map (·.2.1)).getD 1 := by
  unfold kG; rw [optCaseE_run]; cases k.run x <;> rfl
/-- The orientation of an optional key, or `false`. -/
@[simp] theorem kB_run (k : Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R))) (x : I) :
    (kB k).run x = ((k.run x).map (·.2.2)).getD false := by
  unfold kB; rw [optCaseE_run]; cases k.run x <;> rfl
/-- The test of an optional key returns whether it is present. -/
@[simp] theorem kSome_run (k : Program I (Option (ℕ × R.Perms × Bool)) eI (optionBitEncoding (key3Bits R))) (x : I) :
    (kSome k).run x = (k.run x).isSome := by
  unfold kSome; rw [optCaseE_run]; cases k.run x <;> rfl

end Keys

/-! ## The tables of the program read at a node -/

section Looks

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB))

local notation "X" => linBits T LB Gl d
local notation "I" => LIn T Gl d

/-- The number of nodes of the program: the number of tables of its other line keys. -/
def nP : Program I ℕ X NB := (lengthFramedList _).comp (lRt T LB Gl d)

/-- The program of the current node returns the number of tables of the other line keys. -/
@[simp] theorem nP_run (x : I) : (nP T LB Gl d).run x = x.1.2.1.2.length := by simp [nP]

/-- **The column of a key of the last letter in the tables of a node**, as a program. -/
def restColAt (j : Program I ℕ X NB) (key : Program I (Fin 3 × (Bool × R.Perms × R.Perms)) X keyLBits) :
    Program I (Fin M.blocks → T.Entry) X (colBits T LB) :=
  restColG T LB Gl (lRt T LB Gl d) j key

/-- The program of a column of the tables of the other line keys returns the column at the node and the left key. -/
@[simp] theorem restColAt_run (j : Program I ℕ X NB) (key : Program I (Fin 3 × (Bool × R.Perms × R.Perms)) X keyLBits)
    (x : I) : (restColAt T LB Gl d j key).run x = restAt T Gl x.1.2.1.2 (j.run x) (.inl (key.run x)) := by
  simp [restColAt]

/-- The key of the last letter of a node: its kind, orientation, member and twist. -/
def keyLP (t : Fin 3) (b : Program I Bool X BB) (g h : Program I R.Perms X permsBits) :
    Program I (Fin 3 × (Bool × R.Perms × R.Perms)) X keyLBits :=
  (constant _ (finBitEncoding 3) t).fanout (b.fanout (g.fanout h))

/-- The program of a left key returns the key of its kind, orientation and labels. -/
@[simp] theorem keyLP_run (t : Fin 3) (b : Program I Bool X BB) (g h : Program I R.Perms X permsBits) (x : I) :
    (keyLP T LB Gl d t b g h).run x = (t, (b.run x, g.run x, h.run x)) := rfl

/-- **The column of a transport key**, as a program. -/
def trLookProgram (j : Program I ℕ X NB) (b : Program I Bool X BB) (g h : Program I R.Perms X permsBits) :
    Program I (Fin M.blocks → T.Entry) X (colBits T LB) :=
  ifProgram (ltP j (nP T LB Gl d)) (restColAt T LB Gl d j (keyLP T LB Gl d 2 b g h))
    (colTableProgram T LB fun c => trFbP.comp ((constant _ (listBitEncoding letterBits) []).fanout
      ((constant _ NB 0).fanout (h.fanout ((constant _ swBits []).fanout
        (constant _ (finBitEncoding M.blocks) c))))))

/-- The program of the transport lookup returns the transport column of the tables. -/
@[simp] theorem trLookProgram_run (j : Program I ℕ X NB) (b : Program I Bool X BB) (g h : Program I R.Perms X permsBits)
    (x : I) : (trLookProgram T LB Gl d trFbP j b g h).run x =
      fun col => trLook T LB Gl trFbP x.1.2.1.2 x.1.2.1.2.length (j.run x) (b.run x) (g.run x) (h.run x) col := by
  funext col
  simp only [trLookProgram, ifProgram_run, ltP_run, nP_run, restColAt_run, keyLP_run, colTableProgram_run, Program.comp_run,
    Program.fanout_run, constant_run, trLook]
  by_cases hj : j.run x < x.1.2.1.2.length <;> simp [hj]

end Looks

/-! ## The blocks of the word nodes -/

section Blocks

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

local notation "X" => linBits T LB Gl d
local notation "I" => LIn T Gl d

/-- The token of the frame. -/
def tokP : Program I CToken X ctokenBits := lTok T LB Gl d (lProgram T LB Gl d)

/-- The token program returns the token at the frame. -/
@[simp] theorem tokP_run (x : I) : (tokP T LB Gl d).run x = tokAt x.1.1.1.1 x.2.2.1 := by simp [tokP]

/-- The lengths of the nodes of the program. -/
def lensP : Program I (List ℕ) X (listBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp (lC T LB Gl d))

/-- The program of the node lengths returns them. -/
@[simp] theorem lensP_run (x : I) : (lensP T LB Gl d).run x = x.1.2.1.1.1.2.1 := rfl

/-- The length of a node of the program. -/
def lenAtProgram (i : Program I ℕ X NB) : Program I ℕ X NB := getDP i (lensP T LB Gl d) 0

/-- The program of the length of a node returns it, or `0`. -/
@[simp] theorem lenAtProgram_run (i : Program I ℕ X NB) (x : I) :
    (lenAtProgram T LB Gl d i).run x = x.1.2.1.1.1.2.1.getD (i.run x) 0 := by simp [lenAtProgram]

/-- The node of the first port of the token of the frame. -/
def sNodeProgram : Program I ℕ X NB := (projectFirst NB BB).comp (tS T LB Gl d (tokP T LB Gl d))
/-- The orientation of the first port of the token of the frame. -/
def sDualProgram : Program I Bool X BB := (projectSecond NB BB).comp (tS T LB Gl d (tokP T LB Gl d))

/-- The program of the node of a word token returns it. -/
@[simp] theorem sNodeProgram_run (x : I) : (sNodeProgram T LB Gl d).run x = (tokAt x.1.1.1.1 x.2.2.1).2.2.1.1 := by
  simp [sNodeProgram]
/-- The program of the side of a word token returns it. -/
@[simp] theorem sDualProgram_run (x : I) : (sDualProgram T LB Gl d).run x = (tokAt x.1.1.1.1 x.2.2.1).2.2.1.2 := by
  simp [sDualProgram]

/-- The oracle value of the turn slots of the frame. -/
def orTP : Program I (List (Tok R)) X (termBits R) := lOrT T LB Gl d (lOff T LB Gl d)

/-- The program of the output term returns the term at the oracle offset. -/
@[simp] theorem orTP_run (x : I) : (orTP T LB Gl d).run x = otAt x.1.2.2.2.1 x.2.2.2.2.1 := by simp [orTP]

/-- The moved term of the frame. -/
def mvProgram : Program I (List (Tok R)) X (termBits R) := termMoveProgram.comp ((lH T LB Gl d).fanout (lSig T LB Gl d))

/-- The move program moves the selected word of the frame by its twist. -/
@[simp] theorem mvProgram_run (x : I) : (mvProgram T LB Gl d).run x = x.2.2.2.2.2.2.map (moveTok x.2.2.2.2.2.1) := by
  change termMoveProgram.run (x.2.2.2.2.2.1, x.2.2.2.2.2.2) = _
  exact termMoveProgram_run _ _

variable (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB))

variable (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
  (colBits T LB)) (LK : ℕ)

/-- **A read cup**: the loop over the keys of the segments of its oracle value, its oracle value, one word node. -/
def cupBlockProgram : Program I (WRs (R := R) T) X (wrsBits (R := R) T LB) :=
  ((cupsProgram T LB Gl cupFbP leafP LK).comp ((cupKeysTP.comp (orTP T LB Gl d)).fanout
      ((lH T LB Gl d).fanout (lRI T LB Gl d)))).fanout ((orTP T LB Gl d).fanout (constant _ NB 1))

/-- **A read cap**: the loop over the keys of the segments of its oracle value, the empty word, one word node. -/
def capBlockProgram : Program I (WRs (R := R) T) X (wrsBits (R := R) T LB) :=
  ((capsProgram T LB Gl capFbP leafP LK).comp ((capKeysTP.comp (orTP T LB Gl d)).fanout
      ((lH T LB Gl d).fanout (lRI T LB Gl d)))).fanout ((constant _ (termBits R) [litTok []]).fanout (constant _ NB 1))

/-- The block program of a read cup returns the loop over the cup keys of the output term, the output term and the
length `1`. -/
theorem cupBlockProgram_run (x : I) : (cupBlockProgram T LB Gl d cupFbP leafP LK).run x =
    ((cupsProgram T LB Gl cupFbP leafP LK).run
        (cupKeysT (otAt x.1.2.2.2.1 x.2.2.2.2.1), (x.2.2.2.2.2.1, (x.1.2.1, DecoNode.empty))),
     otAt x.1.2.2.2.1 x.2.2.2.2.1, 1) := by
  simp only [cupBlockProgram, Program.fanout_run, Program.comp_run, cupKeysTP_run, orTP_run, lH_run, lRI_run,
    constant_run]

/-- The block program of a read cap returns the loop over the cap keys of the output term, the empty literal and the
length `1`. -/
theorem capBlockProgram_run (x : I) : (capBlockProgram T LB Gl d capFbP leafP LK).run x =
    ((capsProgram T LB Gl capFbP leafP LK).run
        (capKeysT (otAt x.1.2.2.2.1 x.2.2.2.2.1), (x.2.2.2.2.2.1, (x.1.2.1, DecoNode.empty))), [litTok []], 1) := by
  simp only [capBlockProgram, Program.fanout_run, Program.comp_run, capKeysTP_run, orTP_run, lH_run, lRI_run,
    constant_run]

/-- **An identity**: the identity along its input, its moved input, one word node. -/
def idBlockProgram : Program I (WRs (R := R) T) X (wrsBits (R := R) T LB) :=
  ((idFoldProgram T LB leafP LK).comp (((lId T LB Gl d).fanout (lH T LB Gl d)).fanout (lSig T LB Gl d))).fanout
    ((mvProgram T LB Gl d).fanout (constant _ NB 1))

/-- The block program of an identity returns the identity fold of the selected word at the twist, the moved word and
the length `1`. -/
theorem idBlockProgram_run {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1)) (x : I) :
    (idBlockProgram T LB Gl d leafP LK).run x =
      (idFold T leafCol x.1.2.1.1.2.2.2 x.2.2.2.2.2.1 x.2.2.2.2.2.2, x.2.2.2.2.2.2.map (moveTok x.2.2.2.2.2.1), 1) := by
  simp only [idBlockProgram, Program.fanout_run, Program.comp_run, lId_run, lH_run, lSig_run, mvProgram_run, constant_run]
  rw [idFoldProgram_run T LB leafP hleafP hleafW]

variable (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))

/-- The new current of a transport at the port of the frame: through the tables of the node of the port, `0` off
the program. -/
def curProgram : Program I ℕ X NB :=
  let nt := ntAtProgram T LB Gl (lRI T LB Gl d) (sNodeProgram T LB Gl d)
  ifProgram (ltP (sNodeProgram T LB Gl d) (nP T LB Gl d))
    (ifProgram (sDualProgram T LB Gl d) (tabApplyProgram Gl (trTabProgram nt 3) (lastCurProgram nt true))
      (tabApplyProgram Gl (trTabProgram nt 2) (lastCurProgram nt false)))
    (constant _ NB 0)

/-- The current of a transport at a port, read in the tables of the data of the nodes. -/
def curOf (nt : List (NodeTab R)) (n : ℕ) (s : ℕ × Bool) : ℕ :=
  if s.1 < n then
    (if s.2 then tabApply Gl (ntAt nt s.1).2.2.2.2.2 (lastCurOfTab (ntAt nt s.1) true)
      else tabApply Gl (ntAt nt s.1).2.2.2.2.1 (lastCurOfTab (ntAt nt s.1) false))
  else 0

/-- The program of the current of a transport returns `curOf`. -/
@[simp] theorem curProgram_run (x : I) : (curProgram T LB Gl d).run x =
    curOf Gl x.1.2.1.1.2.2.1 x.1.2.1.2.length (tokAt x.1.1.1.1 x.2.2.1).2.2.1 := by
  simp only [curProgram, ifProgram_run, ltP_run, sNodeProgram_run, nP_run, sDualProgram_run, tabApplyProgram_run, trTabProgram_run, lastCurProgram_run,
    ntAtProgram_run, lRI_run, constant_run, curOf]
  by_cases h1 : (tokAt x.1.1.1.1 x.2.2.1).2.2.1.1 < x.1.2.1.2.length <;>
    by_cases h2 : (tokAt x.1.1.1.1 x.2.2.1).2.2.1.2 = true <;> simp [h1, h2]

end Blocks

/-! ## The table entries of kind F -/

section KindF

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (X : SymPlGH.Record.Direct.CompressedExpansion R.signature) (KFE : List (ℕ × Word × Word)) (KT K : ℕ)

local notation "XB" => linBits T LB Gl d
local notation "I" => LIn T Gl d

/-- The slots of a selected word as labels, as a program. -/
def selTurnsProgram : Program (SelWord R) (List (Fin d)) swBits (listBitEncoding (finBitEncoding d)) :=
  mapFramedList (ofFiniteDomain slotBits (finBitEncoding d) fun x => ⟨x.2.val, lt_of_lt_of_le x.2.isLt (hr x.1)⟩)

/-- The program of the turns of a selected word returns `selTurns`. -/
@[simp] theorem selTurnsProgram_run (s : SelWord R) : (selTurnsProgram hr).run s = selTurns hr s := by
  simp [selTurnsProgram, selTurns]

/-- A short port word of the token of the frame, at its first (`false`) or second (`true`) port. -/
def portP (second : Bool) : Program I (Option Word) XB (optionBitEncoding RB) :=
  (portBWProgram K).comp ((if second then tT T LB Gl d (tokP T LB Gl d) else tS T LB Gl d (tokP T LB Gl d)).fanout
    (lWins T LB Gl d))

/-- The program of a port word returns the bounded port word of the given side of the token. -/
@[simp] theorem portP_run (second : Bool) (x : I) : (portP T LB Gl K second).run x =
    portBW K x.1.2.2.1 (if second then (tokAt x.1.1.1.1 x.2.2.1).2.2.2 else (tokAt x.1.1.1.1 x.2.2.1).2.2.1) := by
  cases second <;> simp [portP]

/-- Whether an optional word is present. -/
def wSome (w : Program I (Option Word) XB (optionBitEncoding RB)) : Program I Bool XB BB :=
  optCaseE w (constant _ BB true) (constant _ BB false)
/-- An optional word, the empty word when absent. -/
def wGet (w : Program I (Option Word) XB (optionBitEncoding RB)) : Program I Word XB RB :=
  optCaseE w (projectFirst _ _) (constant _ RB [])

/-- The test of an optional word returns whether it is present. -/
@[simp] theorem wSome_run (w : Program I (Option Word) XB (optionBitEncoding RB)) (x : I) :
    (wSome T LB Gl w).run x = (w.run x).isSome := by
  unfold wSome; rw [optCaseE_run]; cases w.run x <;> rfl
/-- The program of an optional word returns it, or the empty word. -/
@[simp] theorem wGet_run (w : Program I (Option Word) XB (optionBitEncoding RB)) (x : I) :
    (wGet T LB Gl w).run x = (w.run x).getD [] := by
  unfold wGet; rw [optCaseE_run]; cases w.run x <;> rfl

/-- **The key of a table entry**: its label, its short port words, the slots of the prefix of `KT + 1` letters of its
oracle value, the twist and the prefix of its input of the length of its first port word. -/
def kfKeyProgram : Program I (ℕ × Word × Word × List (Fin d) × R.Perms × SelWord R) XB (kfKeyBits (R := R) d) :=
  let u := wGet T LB Gl (portP T LB Gl K false)
  let v := wGet T LB Gl (portP T LB Gl K true)
  let τ : Program I (List (Fin d)) XB (listBitEncoding (finBitEncoding d)) :=
    (selTurnsProgram hr).comp (denPrefixProgram.comp ((((lC T LB Gl d).fanout (lSl T LB Gl d)).fanout (orTP T LB Gl d)).fanout
      (constant _ (listBitEncoding NB) (List.range (KT + 1)))))
  let rng : Program I (List ℕ) XB (listBitEncoding NB) :=
    (framedPrefixRange SymPlGH.Record.Direct.cportBits).comp (((lengthFramedList _).comp u).fanout u)
  let su : Program I (SelWord R) XB swBits :=
    denPrefixProgram.comp ((((lC T LB Gl d).fanout (lSl T LB Gl d)).fanout (lSig T LB Gl d)).fanout rng)
  (tNum T LB Gl d (tokP T LB Gl d)).fanout (u.fanout (v.fanout (τ.fanout ((lH T LB Gl d).fanout su))))

/-- **A table entry of kind F**: at short port words its column and output in the fixed table; at a long port word no
column and its moved input; one word node. -/
def kfBlockProgram : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
  let tab := (kfTabProgram (laws := laws) T LB couponOut carries leaf X KFE (KT + 1) K).comp (kfKeyProgram T LB Gl hr KT K)
  let w : Program I (Option (SelWord R)) XB (optionBitEncoding swBits) := (projectFirst _ _).comp ((projectSecond _ _).comp tab)
  let out : Program I (List (Tok R)) XB (termBits R) :=
    optCaseE w (singleProgram (mkTok (constant _ NB 0) (projectFirst _ _) (constant _ NB 0) (constant _ permsBits default)
      (constant _ BB false))) (mvProgram T LB Gl d)
  let hit : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
    ((projectFirst _ _).comp tab).fanout (out.fanout (constant _ NB 1))
  let miss : Program I (WRs (R := R) T) XB (wrsBits (R := R) T LB) :=
    (constant _ (colBits T LB) (noneCol T)).fanout ((mvProgram T LB Gl d).fanout (constant _ NB 1))
  ifProgram (wSome T LB Gl (portP T LB Gl K false)) (ifProgram (wSome T LB Gl (portP T LB Gl K true)) hit miss) miss

/-- The key of a table entry from the environment and the frame. -/
def kfKeyF (x : I) (u v : Word) : ℕ × Word × Word × List (Fin d) × R.Perms × SelWord R :=
  ((tokAt x.1.1.1.1 x.2.2.1).2.1, u, v,
    selTurns hr (denPrefix x.1.2.1.1.1 x.1.2.1.1.2.1 (otAt x.1.2.2.2.1 x.2.2.2.2.1) (List.range (KT + 1))),
    x.2.2.2.2.2.1, denPrefix x.1.2.1.1.1 x.1.2.1.1.2.1 x.2.2.2.2.2.2 (List.range u.length))

/-- The block program of a table node returns the column of the finite table at the two port words, when both are
short enough. -/
theorem kfBlockProgram_run (x : I) : (kfBlockProgram (laws := laws) T LB Gl hr couponOut carries leaf X KFE KT K).run x =
    match portBW K x.1.2.2.1 (tokAt x.1.1.1.1 x.2.2.1).2.2.1, portBW K x.1.2.2.1 (tokAt x.1.1.1.1 x.2.2.1).2.2.2 with
    | some u, some v =>
        let r := (kfTabProgram (laws := laws) T LB couponOut carries leaf X KFE (KT + 1) K).run (kfKeyF T Gl hr KT x u v)
        (r.1, (match r.2.1 with
          | some w => [litTok w]
          | none => x.2.2.2.2.2.2.map (moveTok x.2.2.2.2.2.1)), 1)
    | _, _ => (noneCol T, x.2.2.2.2.2.2.map (moveTok x.2.2.2.2.2.1), 1) := by
  have hk : ∀ u v, (portBW K x.1.2.2.1 (tokAt x.1.1.1.1 x.2.2.1).2.2.1 = some u) →
      (portBW K x.1.2.2.1 (tokAt x.1.1.1.1 x.2.2.1).2.2.2 = some v) →
      (kfKeyProgram T LB Gl hr KT K).run x = kfKeyF T Gl hr KT x u v := by
    intro u v hu hv
    simp only [kfKeyProgram, Program.fanout_run, Program.comp_run, wGet_run, portP_run, Bool.false_eq_true, ↓reduceIte,
      hu, hv, Option.getD_some, selTurnsProgram_run, denPrefixProgram_run, lC_run, lSl_run, orTP_run, constant_run,
      framedPrefixRange_run, lengthFramedList_run, lSig_run, lH_run, tNum_run, tokP_run, kfKeyF, min_self]
  rcases hu : portBW K x.1.2.2.1 (tokAt x.1.1.1.1 x.2.2.1).2.2.1 with _ | u
  · simp only [kfBlockProgram, ifProgram_run, wSome_run, portP_run, Bool.false_eq_true, ↓reduceIte, hu, Option.isSome_none,
      Program.fanout_run, constant_run, mvProgram_run]
  · rcases hv : portBW K x.1.2.2.1 (tokAt x.1.1.1.1 x.2.2.1).2.2.2 with _ | v
    · simp only [kfBlockProgram, ifProgram_run, wSome_run, portP_run, Bool.false_eq_true, ↓reduceIte, hu, hv,
        Option.isSome_none, Option.isSome_some, Program.fanout_run, constant_run, mvProgram_run]
    · simp only [kfBlockProgram, ifProgram_run, wSome_run, portP_run, Bool.false_eq_true, ↓reduceIte, hu, hv,
        Option.isSome_some, Program.fanout_run, Program.comp_run, projectFirst_run, constant_run, hk u v hu hv]
      rw [optCaseE_run]
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, hk u v hu hv]
      rcases ((kfTabProgram (laws := laws) T LB couponOut carries leaf X KFE (KT + 1) K).run (kfKeyF T Gl hr KT x u v)).2.1
        with _ | w
      · simp only [mvProgram_run]
      · simp only [singleProgram_run, mkTok_run, constant_run, projectFirst_run, litTok]

end KindF

end SymPlGH.Evaluation.Odd.Record.EvenProg
