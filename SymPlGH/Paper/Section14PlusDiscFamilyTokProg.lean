module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapToks
public import SymPlGH.Paper.Section14PlusDiscFamilyOcc

/-!
# The tokens of symbolic parts as programs (Lemma 14.36)

Programs printing the tokens of symbolic parts from programs for their pieces:

* `spieceP`: a symbolic part of a given kind from its expression and its two strings;
* `sdtokP`, `tagTokP`: a token from its fields, a token of a tag alone;
* `sWLenP`: the length of a spelled symbolic string, from the lengths of the words of the program of the expansion;
* `atomToksP`, `identToksP`, `compToksP`, `tensToksP`: the tokens of a composite, construction by construction
  (`Term.stoks`);
* `localTP`, `wrapTP`, `pairTP`: the tokens with the length of the front of a construction round a disc (`localT`,
  `wrapT`, `pairT`); `bodyOneP`: the tokens of the construction (C1) of one disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  addP addP_run)

variable {P : PlusData} {X : Type} {eX : BitEncoding X}

/-! ## Parts and tokens -/

/-- **A symbolic part of the kind `k`** from its expression and its two strings. -/
def spieceP (k : PieceKind) (eP : Program X (Option (CExpr P.R.signature)) eX (optionBitEncoding compressBits))
    (sP tP : Program X (List SItem) eX swBits) : Program X (SPiece P) eX (spieceBits P) :=
  castP (spieceBits P) ((constant eX NB (pieceKindCode k)).fanout (eP.fanout (sP.fanout tP)))
    (fun x => ⟨k, eP.run x, sP.run x, tP.run x⟩) (fun _ => rfl)

@[simp] theorem spieceP_run (k : PieceKind) (eP : Program X (Option (CExpr P.R.signature)) eX (optionBitEncoding compressBits))
    (sP tP : Program X (List SItem) eX swBits) (x : X) :
    (spieceP k eP sP tP).run x = ⟨k, eP.run x, sP.run x, tP.run x⟩ := rfl

/-- **A token** from its tag, its strings, its part, the expressions of its local tensors and its length. -/
def sdtokP (tagP : Program X ℕ eX NB) (strsP : Program X (List (List SItem)) eX (listBitEncoding swBits))
    (pieceP : Program X (Option (SPiece P)) eX (optionBitEncoding (spieceBits P)))
    (locP : Program X (List (CExpr P.R.signature)) eX (listBitEncoding compressBits)) (lenP : Program X ℕ eX NB) :
    Program X (DTok P) eX (dtokBits P) :=
  tagP.fanout (strsP.fanout (pieceP.fanout (locP.fanout lenP)))

@[simp] theorem sdtokP_run (tagP : Program X ℕ eX NB) (strsP : Program X (List (List SItem)) eX (listBitEncoding swBits))
    (pieceP : Program X (Option (SPiece P)) eX (optionBitEncoding (spieceBits P)))
    (locP : Program X (List (CExpr P.R.signature)) eX (listBitEncoding compressBits)) (lenP : Program X ℕ eX NB) (x : X) :
    (sdtokP tagP strsP pieceP locP lenP).run x = (tagP.run x, strsP.run x, pieceP.run x, locP.run x, lenP.run x) := rfl

/-- A token of a tag alone. -/
def tagTokP (t : ℕ) : Program X (DTok P) eX (dtokBits P) := constant eX (dtokBits P) (t, [], none, [], 0)

@[simp] theorem tagTokP_run (t : ℕ) (x : X) : (tagTokP (P := P) (eX := eX) t).run x = (t, [], none, [], 0) := rfl

/-! ## Lengths of spelled strings -/

theorem sLength_portWordAt (ws : WordProgram) (q : ℕ × Bool) :
    (portWordAt ws q).length = (wordLens ws).getD q.1 0 := by
  obtain ⟨p, b⟩ := q
  cases b <;> simp [portWordAt, WordNode.dualWord, word_length]

variable {Cat : PlusCatalogue P}

theorem sWLen_eq (ws : WordProgram) (w : List SItem) :
    sWLen Cat ws w = (w.map fun q => (wordLens (Cat.plusProgram ws)).getD q.1 0).sum := by
  induction w with
  | nil => rfl
  | cons q w ih =>
      simp only [sWLen, spellW, List.flatMap_cons, List.length_append, spellItem, sLength_portWordAt] at ih ⊢
      rw [ih]; simp

/-- **The length of a spelled symbolic string**, from the lengths of the words of the program of the expansion. -/
def sWLenP (lensP : Program X (List ℕ) eX (listBitEncoding NB)) (wP : Program X (List SItem) eX swBits) :
    Program X ℕ eX NB :=
  naturalListSum.comp (mapWithProgram wP (getDP ((projectFirst NB BB).comp (entProgram sitemBits)) (inProgram lensP) 0))

theorem sWLenP_run (ws : WordProgram) (lensP : Program X (List ℕ) eX (listBitEncoding NB))
    (wP : Program X (List SItem) eX swBits) (x : X) (hl : lensP.run x = wordLens (Cat.plusProgram ws)) :
    (sWLenP lensP wP).run x = sWLen Cat ws (wP.run x) := by
  simp [sWLenP, sWLen_eq, hl, Function.comp_def]

/-! ## The tokens of composites -/

/-- The tokens of an atom. -/
def atomToksP (aP : Program X (SPiece P) eX (spieceBits P)) : Program X (List (DTok P)) eX (dtoksBits P) :=
  singleProgram (sdtokP (constant eX NB 9) (constant eX _ []) ((optionSome (spieceBits P)).comp aP)
    (constant eX _ []) (constant eX NB 0))

@[simp] theorem atomToksP_run (aP : Program X (SPiece P) eX (spieceBits P)) (x : X) :
    (atomToksP aP).run x = Term.stoks (.atom (aP.run x) : STerm P) := by
  simp [atomToksP, Term.stoks, singleProgram_run, constant_run]

/-- The tokens of an identity. -/
def identToksP (wP : Program X (List SItem) eX swBits) : Program X (List (DTok P)) eX (dtoksBits P) :=
  singleProgram (sdtokP (constant eX NB 10) (singleProgram wP) (constant eX _ none) (constant eX _ []) (constant eX NB 0))

@[simp] theorem identToksP_run (wP : Program X (List SItem) eX swBits) (x : X) :
    (identToksP (P := P) wP).run x = Term.stoks (.ident (wP.run x) : STerm P) := by
  simp [identToksP, Term.stoks, singleProgram_run, constant_run]

/-- The tokens of a composite of two composites. -/
def compToksP (fP gP : Program X (List (DTok P)) eX (dtoksBits P)) : Program X (List (DTok P)) eX (dtoksBits P) :=
  consP (tagTokP 11) (appP fP gP)

@[simp] theorem compToksP_run (fP gP : Program X (List (DTok P)) eX (dtoksBits P)) (x : X) :
    (compToksP fP gP).run x = (11, [], none, [], 0) :: (fP.run x ++ gP.run x) := by
  simp [compToksP, consP_run, appP_run]

/-- The tokens of a tensor product of two composites. -/
def tensToksP (fP gP : Program X (List (DTok P)) eX (dtoksBits P)) : Program X (List (DTok P)) eX (dtoksBits P) :=
  consP (tagTokP 12) (appP fP gP)

@[simp] theorem tensToksP_run (fP gP : Program X (List (DTok P)) eX (dtoksBits P)) (x : X) :
    (tensToksP fP gP).run x = (12, [], none, [], 0) :: (fP.run x ++ gP.run x) := by
  simp [tensToksP, consP_run, appP_run]

theorem stoks_comp (f g : STerm P) : Term.stoks (.comp f g) = (11, [], none, [], 0) :: (Term.stoks f ++ Term.stoks g) :=
  rfl

theorem stoks_tensor (f g : STerm P) :
    Term.stoks (.tensor f g) = (12, [], none, [], 0) :: (Term.stoks f ++ Term.stoks g) := rfl

/-! ## The tokens of a construction round a disc -/

/-- The encoding of tokens with the length of the front. -/
abbrev TDB (P : PlusData) : BitEncoding (TD P) := prodBitEncoding (dtoksBits P) NB

/-- **A construction (C1) with a local tensor in its port round one disc**, on tokens with the length of the front:
the port, the tokens and the local tensors of the local tensor in the port. -/
def localTP (pP : Program X (List SItem) eX swBits) (lP : Program X (List (DTok P)) eX (dtoksBits P))
    (locP : Program X (List (CExpr P.R.signature)) eX (listBitEncoding compressBits))
    (tdP : Program X (TD P) eX (TDB P)) : Program X (TD P) eX (TDB P) :=
  (consP (sdtokP (constant eX NB 1) (singleProgram pP) (constant eX _ none) locP ((projectSecond (dtoksBits P) NB).comp tdP))
    (appP lP (consP (constant eX (dtokBits P) tokBodyDisc) (appP ((projectFirst (dtoksBits P) NB).comp tdP)
      (singleProgram (constant eX (dtokBits P) tokBodyNil)))))).fanout ((projectSecond (dtoksBits P) NB).comp tdP)

theorem localTP_run (pP : Program X (List SItem) eX swBits) (lP : Program X (List (DTok P)) eX (dtoksBits P))
    (locP : Program X (List (CExpr P.R.signature)) eX (listBitEncoding compressBits))
    (tdP : Program X (TD P) eX (TDB P)) (x : X) (l : STerm P) (hl : lP.run x = Term.stoks l)
    (hloc : locP.run x = sTermLocals l) : (localTP pP lP locP tdP).run x = localT (pP.run x) l (tdP.run x) := by
  simp [localTP, localT, consP_run, appP_run, singleProgram_run, constant_run, hl, hloc]

/-- **A wrap round a disc**, on tokens with the length of the front: the port, the string that wraps, the tokens of
the crossings and the length of the spelled string that wraps. -/
def wrapTP (pP xP : Program X (List SItem) eX swBits) (chiP : Program X (List (DTok P)) eX (dtoksBits P))
    (xlenP : Program X ℕ eX NB) (tdP : Program X (TD P) eX (TDB P)) : Program X (TD P) eX (TDB P) :=
  let len := addP xlenP (addP ((projectSecond (dtoksBits P) NB).comp tdP) xlenP)
  (consP (sdtokP (constant eX NB 2) (consP pP (singleProgram xP)) (constant eX _ none) (constant eX _ []) len)
    (appP chiP ((projectFirst (dtoksBits P) NB).comp tdP))).fanout len

theorem wrapTP_run (ws : WordProgram) (pP xP : Program X (List SItem) eX swBits)
    (chiP : Program X (List (DTok P)) eX (dtoksBits P)) (xlenP : Program X ℕ eX NB) (tdP : Program X (TD P) eX (TDB P))
    (x : X) (chi : STerm P) (hchi : chiP.run x = Term.stoks chi) (hx : xlenP.run x = sWLen Cat ws (xP.run x)) :
    (wrapTP pP xP chiP xlenP tdP).run x = wrapT Cat ws (pP.run x) (xP.run x) chi (tdP.run x) := by
  simp [wrapTP, wrapT, consP_run, appP_run, singleProgram_run, constant_run, hchi, hx, addP_run]

/-- **A pairing in the front of a disc**, on tokens with the length of the front: the port of the disc, the strings
`L`, `Y`, `R`, the part, and the lengths of the spelled `L` and `R`. -/
def pairTP (dpP lP yP rP : Program X (List SItem) eX swBits) (aP : Program X (SPiece P) eX (spieceBits P))
    (llenP rlenP : Program X ℕ eX NB) (tdP : Program X (TD P) eX (TDB P)) : Program X (TD P) eX (TDB P) :=
  let len := addP llenP rlenP
  (consP (sdtokP (constant eX NB 4) (consP dpP (consP lP (consP yP (singleProgram rP))))
      ((optionSome (spieceBits P)).comp aP) (constant eX _ []) len)
    ((projectFirst (dtoksBits P) NB).comp tdP)).fanout len

theorem pairTP_run (ws : WordProgram) (dpP lP yP rP : Program X (List SItem) eX swBits)
    (aP : Program X (SPiece P) eX (spieceBits P)) (llenP rlenP : Program X ℕ eX NB) (tdP : Program X (TD P) eX (TDB P))
    (x : X) (hl : llenP.run x = sWLen Cat ws (lP.run x)) (hr : rlenP.run x = sWLen Cat ws (rP.run x)) :
    (pairTP dpP lP yP rP aP llenP rlenP tdP).run x =
      pairT Cat ws (dpP.run x) (lP.run x) (yP.run x) (rP.run x) (aP.run x) (tdP.run x) := by
  simp [pairTP, pairT, consP_run, appP_run, singleProgram_run, constant_run, hl, hr, addP_run]

/-- **The tokens of the construction (C1) of one disc**, from the tokens of the disc. -/
def bodyOneP (tP : Program X (List (DTok P)) eX (dtoksBits P)) : Program X (List (DTok P)) eX (dtoksBits P) :=
  consP (constant eX (dtokBits P) tokBodyDisc) (appP tP (singleProgram (constant eX (dtokBits P) tokBodyNil)))

theorem bodyOneP_run (ws : WordProgram) (tP : Program X (List (DTok P)) eX (dtoksBits P)) (x : X) (Δ : SDisc P)
    (h : tP.run x = Disc.stoks Cat ws Δ) : (bodyOneP tP).run x = Body.stoks Cat ws (.disc Δ .nil) := by
  simp [bodyOneP, consP_run, appP_run, singleProgram_run, constant_run, h, Body.stoks, tokBodyDisc, tokBodyNil]

end SymPlGH.Paper.Section14Record
