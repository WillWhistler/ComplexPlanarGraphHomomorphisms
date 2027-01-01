module

public import SymPlGH.Even.Direct.Cut.CutOrigins
public import SymPlGH.Even.Direct.Cut.CutPositionsProgram
public import SymPlGH.Even.Direct.DerivedAddrsProgram
public import SymPlGH.Even.Direct.TrackNodesExprProg

/-!
# The pieces of the letters read at the keys as programs

Lemmas 14.22 and 14.23. The pieces at the
origins of the keys and at the inputs are computed from the context of the reads and the tables of the addresses of the
words of the recipes and of the ribbons:
* a piece is coded by its explicit word, or by the node, the orientation, the two places and the part of its stretch
  (`keyPieceBits`); the parts are numbered in order by the counts of the parts before them (`renumberFrom`,
  `renumberProgram`), a raw piece carrying the part `0` before renumbering (`rawKey`, `renumberFrom_rawKey`);
* the pieces of a leaf and of an owner as `leafSegsProgram` and `ownerSegsProgram` compute their segments (`leafPiecesProgram`,
  `ownerPiecesProgram`, `ownerInPiecesProgram`);
* the pieces of a port from its runs cut at the blocks of the owners and their places in the port (`portRawProgram`,
  `runStarts_eq`), read in the other orientation at the cup and the cap of a rotation (`mirrorKeyProgram`);
* the pieces at the origins of the keys and at the inputs (`originPiecesProgram`, `originsProgram`, `inputsPiecesProgram`), and from the
  data of the reads with the tables of the addresses of the derived replay (`originsReadsProgram`, `inputOriginsReadsProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run andP andP_run optCase optCase_run prefOffProgram
  prefOffProgram_run WInfo winfo windowsOf WIB wIsB tableAddr tableB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram
  flatMapWithProgram_run filterWithProgram filterWithProgram_run enumProgram enumProgram_run sumNP sumNP_run lookupDP lookupDP_run revProgram revProgram_run
  zipP zipP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run ltP ltP_run singleProgram
  singleProgram_run consP consP_run appP appP_run isNatProgram isNatProgram_run notP notP_run slotBits)
open SymPlGH.Record.Direct.JoinProg (jCtxB cDeco cDeco_run cNret cNret_run cBaseProgram cBaseProgram_run cLenProgram cLenProgram_run cCntProgram
  cCntProgram_run runB runSt runSt_run runLen runLen_run runRev runRev_run)
open SymPlGH.Record.Direct.TrackW (tableAddrP tableAddrP_run)
open SymPlGH.Record.Direct.JoinProg (PieceB)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The encoding of the pieces and their numbering -/

section Bits

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The code of a piece: the explicit word of a literal piece; the node, the orientation, the two places and the part
of a stretch. -/
def keyPieceCode : KeyPiece R → Option (SelWord R) × ℕ × Bool × ℕ × ℕ × Option ℕ
  | .inl s => (some s, 0, false, 0, 0, none)
  | .inr x => (none, x)

/-- The piece of a code. -/
def keyPieceOfCode : Option (SelWord R) × ℕ × Bool × ℕ × ℕ × Option ℕ → Option (KeyPiece R)
  | (some s, _) => some (.inl s)
  | (none, x) => some (.inr x)

variable (R) in
/-- The encoding of the code of a piece. -/
abbrev kPCB : BitEncoding (Option (SelWord R) × ℕ × Bool × ℕ × ℕ × Option ℕ) :=
  prodBitEncoding (optionBitEncoding (listBitEncoding (slotBits (R := R)))) (prodBitEncoding NB (prodBitEncoding BB
    (prodBitEncoding NB (prodBitEncoding NB (optionBitEncoding NB)))))

variable (R) in
/-- **The encoding of the pieces of the letters read at a key.** -/
def keyPieceBits : BitEncoding (KeyPiece R) :=
  EvenProg.BitEncoding.ofPartialInverse (kPCB R) keyPieceCode keyPieceOfCode (by intro c; cases c <;> rfl)

variable (R) in
/-- The encoding of the pieces at the keys. -/
abbrev kPSB : BitEncoding (List (ℕ × List (KeyPiece R))) :=
  listBitEncoding (prodBitEncoding NB (listBitEncoding (keyPieceBits R)))

/-- A raw piece as a piece, its part `0` before renumbering. -/
def rawKey : RawPiece R → KeyPiece R
  | .inl s => .inl s
  | .inr (w, b, s, e, f) => .inr (w, b, s, e, if f then some 0 else none)

/-- The raw pieces at the word nodes as pieces. -/
def rawEntries (l : List (ℕ × List (RawPiece R))) : List (ℕ × List (KeyPiece R)) :=
  l.map fun x => (x.1, x.2.map rawKey)

/-- Whether a piece carries a part. -/
def partFlag : KeyPiece R → ℕ
  | .inr (_, _, _, _, some _) => 1
  | _ => 0

/-- A piece with the number `n` as its part, if it carries one. -/
def renumAt (n : ℕ) : KeyPiece R → KeyPiece R
  | .inr (w, b, s, e, some _) => .inr (w, b, s, e, some n)
  | q => q

/-- **The parts numbered in order from `i`**, by the counts of the parts before them. -/
def renumberFrom (i : ℕ) (ps : List (KeyPiece R)) : List (KeyPiece R) :=
  ps.mapIdx fun m q => renumAt (i + ((ps.take m).map partFlag).sum) q

/-- **Numbering the parts of the raw pieces** is renumbering the parts `0` of their pieces. -/
theorem renumberFrom_rawKey : ∀ (i : ℕ) (ps : List (RawPiece R)), renumberFrom i (ps.map rawKey) = numberPieces i ps
  | _, [] => rfl
  | i, a :: ps => by
      have h : renumberFrom i ((a :: ps).map rawKey) =
          renumAt i (rawKey a) :: renumberFrom (i + partFlag (rawKey a)) (ps.map rawKey) := by
        unfold renumberFrom
        rw [List.map_cons, List.mapIdx_cons]
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
          List.sum_cons, Nat.add_assoc]
      rw [h, renumberFrom_rawKey]
      rcases a with s | ⟨w, b, s, e, f⟩
      · rfl
      · cases f <;> rfl

/-- Looking up in the raw entries is mapping the lookup to raw keys. -/
theorem lookup_rawEntries (l : List (ℕ × List (RawPiece R))) (k : ℕ) :
    (rawEntries l).lookup k = (l.lookup k).map fun ps => ps.map rawKey := by
  unfold rawEntries
  exact lookup_map_snd _ k l

/-- The default of a mapped option is the mapped default. -/
theorem getD_map_nil {α β : Type} (o : Option (List α)) (f : α → β) :
    (o.map (List.map f)).getD [] = (o.getD []).map f := by
  cases o <;> rfl

/-- The literals of segments are the literal parts of their codes. -/
theorem litsOf_eq_flatMap (segs : List (ReadSeg R)) :
    litsOf segs = segs.flatMap fun sg => (readSegCode sg).1.toList := by
  induction segs with
  | nil => rfl
  | cons sg segs ih =>
      rw [List.flatMap_cons, ← ih]
      cases sg <;> rfl

variable {I : Type} {eI : BitEncoding I}

/-- **A stretch as a program.** -/
def mkStretchProgram (w : Program I ℕ eI NB) (b : Program I Bool eI BB) (s e : Program I ℕ eI NB)
    (q : Program I (Option ℕ) eI (optionBitEncoding NB)) : Program I (KeyPiece R) eI (keyPieceBits R) :=
  Program.ofEncodedWord (keyPieceBits R)
    ((encodeAsBits (kPCB R)).comp ((constant eI (optionBitEncoding (listBitEncoding (slotBits (R := R)))) none).fanout
      (w.fanout (b.fanout (s.fanout (e.fanout q))))))
    (fun i => .inr (w.run i, b.run i, s.run i, e.run i, q.run i))
    (fun i => by simp only [Program.comp_run, encodeAsBits_run, Program.fanout_run, constant_run]; rfl)

/-- Running the program `mkStretchProgram w b s e q` on `i` returns `.inr (w.run i, b.run i, s.run i,
e.run i, q.run i)`. -/
@[simp] theorem mkStretchProgram_run (w : Program I ℕ eI NB) (b : Program I Bool eI BB) (s e : Program I ℕ eI NB)
    (q : Program I (Option ℕ) eI (optionBitEncoding NB)) (i : I) :
    (mkStretchProgram (R := R) w b s e q).run i = .inr (w.run i, b.run i, s.run i, e.run i, q.run i) := rfl

/-- **A literal piece as a program.** -/
def mkLitPieceProgram (x : Program I (SelWord R) eI (listBitEncoding (slotBits (R := R)))) :
    Program I (KeyPiece R) eI (keyPieceBits R) :=
  Program.ofEncodedWord (keyPieceBits R)
    ((encodeAsBits (kPCB R)).comp (((optionSome (listBitEncoding (slotBits (R := R)))).comp x).fanout
      (constant eI (prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB
        (optionBitEncoding NB))))) (0, false, 0, 0, none))))
    (fun i => .inl (x.run i))
    (fun i => by simp only [Program.comp_run, encodeAsBits_run, Program.fanout_run, constant_run, optionSome_run]; rfl)

/-- Running the program `mkLitPieceProgram x` on `i` returns `.inl (x.run i)`. -/
@[simp] theorem mkLitPieceProgram_run (x : Program I (SelWord R) eI (listBitEncoding (slotBits (R := R)))) (i : I) :
    (mkLitPieceProgram x).run i = .inl (x.run i) := rfl

/-- **The code of a piece as a program** (the same bits). -/
def pieceCodeProgram (q : Program I (KeyPiece R) eI (keyPieceBits R)) :
    Program I (Option (SelWord R) × ℕ × Bool × ℕ × ℕ × Option ℕ) eI (kPCB R) :=
  Program.ofEncodedWord (kPCB R) ((encodeAsBits (keyPieceBits R)).comp q) (fun i => keyPieceCode (q.run i))
    fun _ => rfl

/-- Running the program `pieceCodeProgram q` on `i` returns `keyPieceCode (q.run i)`. -/
@[simp] theorem pieceCodeProgram_run (q : Program I (KeyPiece R) eI (keyPieceBits R)) (i : I) :
    (pieceCodeProgram q).run i = keyPieceCode (q.run i) := rfl

/-- **Whether a piece carries a part, as a program.** -/
def partFlagProgram (q : Program I (KeyPiece R) eI (keyPieceBits R)) : Program I ℕ eI NB :=
  let code := pieceCodeProgram q
  ifProgram (andP (notP ((optionIsSome _).comp (fstK code))) ((optionIsSome NB).comp (sndK (sndK (sndK (sndK (sndK code)))))))
    (natProgram 1) (natProgram 0)

/-- Running the program `partFlagProgram q` on `i` returns `partFlag (q.run i)`. -/
@[simp] theorem partFlagProgram_run (q : Program I (KeyPiece R) eI (keyPieceBits R)) (i : I) :
    (partFlagProgram q).run i = partFlag (q.run i) := by
  simp only [partFlagProgram, ifProgram_run, andP_run, notP_run, Program.comp_run, optionIsSome_run, fstK_run, sndK_run,
    pieceCodeProgram_run, natProgram_run]
  generalize q.run i = x
  rcases x with s | ⟨w, b, s, e, _ | n⟩ <;> rfl

/-- **A piece with a number as its part, if it carries one, as a program.** -/
def renumAtProgram (n : Program I ℕ eI NB) (q : Program I (KeyPiece R) eI (keyPieceBits R)) :
    Program I (KeyPiece R) eI (keyPieceBits R) :=
  let code := pieceCodeProgram q
  ifProgram (isNatProgram (partFlagProgram q) 1)
    (mkStretchProgram (fstK (sndK code)) (fstK (sndK (sndK code))) (fstK (sndK (sndK (sndK code))))
      (fstK (sndK (sndK (sndK (sndK code))))) ((optionSome NB).comp n))
    q

/-- Running the program `renumAtProgram n q` on `i` returns `renumAt (n.run i) (q.run i)`. -/
@[simp] theorem renumAtProgram_run (n : Program I ℕ eI NB) (q : Program I (KeyPiece R) eI (keyPieceBits R)) (i : I) :
    (renumAtProgram n q).run i = renumAt (n.run i) (q.run i) := by
  simp only [renumAtProgram, ifProgram_run, isNatProgram_run, partFlagProgram_run, mkStretchProgram_run, fstK_run, sndK_run, pieceCodeProgram_run,
    Program.comp_run, optionSome_run]
  generalize q.run i = x
  rcases x with s | ⟨w, b, s, e, _ | m⟩ <;> rfl

variable (R) in
/-- **The parts of a list of pieces numbered in order, as a program** (`renumberFrom 0`). -/
def renumberProgram : Program (List (KeyPiece R)) (List (KeyPiece R)) (listBitEncoding (keyPieceBits R))
    (listBitEncoding (keyPieceBits R)) :=
  let ps : Program (List (KeyPiece R)) (List (KeyPiece R)) _ _ := Program.identity _
  let flags := mapWithProgram ps (partFlagProgram (entProgram (keyPieceBits R)))
  mapWithProgram (enumProgram ps) (renumAtProgram (sumTakeProgram (fstK (entProgram _)) (inProgram flags)) (sndK (entProgram _)))

/-- Running the program `renumberProgram R` on `ps` returns `renumberFrom 0 ps`. -/
@[simp] theorem renumberProgram_run (ps : List (KeyPiece R)) : (renumberProgram R).run ps = renumberFrom 0 ps := by
  simp only [renumberProgram, mapWithProgram_run, enumProgram_run, renumAtProgram_run, sumTakeProgram_run, fstK_run, sndK_run, entProgram_run, inProgram_run,
    partFlagProgram_run, Program.identity_run]
  unfold renumberFrom
  refine List.ext_getElem (by simp) fun m h1 h2 => ?_
  simp [List.map_take]

/-- **The literal letters of a list of segments, as a program** (`litsOf`). -/
def litsOfProgram (segs : Program I (List (ReadSeg R)) eI (listBitEncoding (readSegBits R))) :
    Program I (SelWord R) eI (listBitEncoding (slotBits (R := R))) :=
  flatMapWithProgram segs ((ofFiniteDomain (optionBitEncoding (slotBits (R := R))) (listBitEncoding (slotBits (R := R)))
    Option.toList).comp
    (fstK (readSegCodeProgram.comp (entProgram (readSegBits R)))))

/-- Running the program `litsOfProgram segs` on `i` returns `litsOf (segs.run i)`. -/
@[simp] theorem litsOfProgram_run (segs : Program I (List (ReadSeg R)) eI (listBitEncoding (readSegBits R))) (i : I) :
    (litsOfProgram segs).run i = litsOf (segs.run i) := by
  rw [litsOf_eq_flatMap]
  simp only [litsOfProgram, flatMapWithProgram_run, Program.comp_run, fstK_run, readSegCodeProgram_run, entProgram_run]
  rfl

end Bits

/-! ## The pieces of a leaf and of an owner as programs -/

section Leaf

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
  (kdP : Program ℕ ℕ NB NB) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)

section Parts

variable {I : Type} {eI : BitEncoding I}

/-- The part of a raw piece at a flag: `0` before renumbering, none without a part. -/
def flagPartProgram (f : Program I Bool eI BB) : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  ifProgram f (constant _ _ (some 0)) (constant _ _ none)

/-- Running the program `flagPartProgram f` on `i` returns `if f.run i then some 0 else none`. -/
@[simp] theorem flagPartProgram_run (f : Program I Bool eI BB) (i : I) :
    (flagPartProgram f).run i = if f.run i then some 0 else none := by
  simp only [flagPartProgram, ifProgram_run, constant_run]

/-- **The piece of a letter from numbers as a program** (`letterPieceK`), the address of the word read in the table
`rat`. -/
def letterPieceKP (rat : Program I (List (ℕ × ℕ)) eI tableB) (rail0 : Program I Bool eI BB)
    (c : Program I JCtx eI jCtxB) (t j : Program I ℕ eI NB) (d : Bool) : Program I (KeyPiece R) eI (keyPieceBits R) :=
  let pre (k : Program I ℕ eI NB) : Program I ℕ eI NB := prefOffProgram.comp ((cDeco c).fanout (t.fanout k))
  let f : Program I Bool eI BB := ifProgram (ltP j (cLenProgram c t)) (notP (eqNP (pre (addP j (natProgram 1))) (pre j))) (notP rail0)
  if d then mkStretchProgram (tableAddrP t rat) (constant _ BB false) (subP (subP (cLenProgram c t) (natProgram 1)) j)
      (subP (cLenProgram c t) j) (flagPartProgram f)
  else mkStretchProgram (tableAddrP t rat) (constant _ BB true) j (addP j (natProgram 1)) (flagPartProgram f)

/-- Running the program `letterPieceKP rat rail0 c t j d` on `i` returns the value of `rawKey` given
in the statement. -/
theorem letterPieceKP_run (rat : Program I (List (ℕ × ℕ)) eI tableB) (rail0 : Program I Bool eI BB)
    (c : Program I JCtx eI jCtxB) (t j : Program I ℕ eI NB) (d : Bool) (i : I) :
    (letterPieceKP (R := R) rat rail0 c t j d).run i =
      rawKey (letterPieceK (rail0.run i) (c.run i) (tableAddr (rat.run i)) (t.run i) (j.run i) d) := by
  by_cases h1 : j.run i < (c.run i).len (t.run i) <;> cases d <;>
    simp [letterPieceKP, letterPieceK, rawKey, h1, ifProgram_run, ltP_run, notP_run, eqNP_run, Program.comp_run,
      Program.fanout_run, cDeco_run, prefOffProgram_run, addP_run, natProgram_run, subP_run, cLenProgram_run, constant_run,
      tableAddrP_run]

variable (y : Program I LIn eI lInB) (rat : Program I (List (ℕ × ℕ)) eI tableB)

/-- The four pieces of a target letter of a leaf of a core at an index. -/
def coreLetterPieceProgram : Program (ℕ × I) (List (KeyPiece R)) (prodBitEncoding NB eI) (listBitEncoding (keyPieceBits R)) :=
  let j : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  let lk (d : Bool) := letterPieceKP (R := R) (inProgram rat) (inProgram (rail0Program railP)) (inProgram (lC y)) (inProgram (lT y)) j d
  consP (lk false) (consP (lk true) (consP (lk true) (singleProgram (lk false))))

/-- Running the core letter piece program returns the raw key of the letter piece. -/
theorem coreLetterPieceProgram_run (j : ℕ) (i : I) :
    (coreLetterPieceProgram (R := R) railP y rat).run (j, i) =
      [rawKey (letterPieceK (railP.run (0, false)) (y.run i).2.1.1 (tableAddr (rat.run i)) (y.run i).1.1.2.2.2 j false),
        rawKey (letterPieceK (railP.run (0, false)) (y.run i).2.1.1 (tableAddr (rat.run i)) (y.run i).1.1.2.2.2 j true),
        rawKey (letterPieceK (railP.run (0, false)) (y.run i).2.1.1 (tableAddr (rat.run i)) (y.run i).1.1.2.2.2 j true),
        rawKey (letterPieceK (railP.run (0, false)) (y.run i).2.1.1 (tableAddr (rat.run i)) (y.run i).1.1.2.2.2 j
          false)] := by
  simp only [coreLetterPieceProgram, consP_run, singleProgram_run, letterPieceKP_run, inProgram_run, rail0Program_run, lC_run, lT_run,
    entProgram_run]

/-- **The pieces of a coupon leaf.** -/
def couponPiecesProgram : Program I (List (ℕ × List (KeyPiece R))) eI (kPSB R) :=
  let l := lA y
  let s := lS y
  let t := lT y
  let o := addP (lO y) (capWcProgram (lIwt y) t)
  let c := lC y
  let ra := tableAddrP t rat
  let n : Program I ℕ eI NB := half2Program (subP (cLenProgram c t) (cLenProgram c s))
  let some0 : Program I (Option ℕ) eI (optionBitEncoding NB) := constant _ _ (some 0)
  let entry (ps : Program I (List (KeyPiece R)) eI (listBitEncoding (keyPieceBits R))) :
      Program I (List (ℕ × List (KeyPiece R))) eI (kPSB R) := singleProgram (o.fanout ps)
  let strip : Program I (List (KeyPiece R)) eI (listBitEncoding (keyPieceBits R)) :=
    consP (mkStretchProgram ra (constant _ BB true) (natProgram 0) n some0)
      (singleProgram (mkStretchProgram ra (constant _ BB false) (subP (cLenProgram c t) n) (cLenProgram c t) some0))
  let range : Program I (List ℕ) eI (listBitEncoding NB) :=
    filterWithProgram (constant _ (listBitEncoding NB) (List.range K)) (ltP (entProgram NB) (inProgram (cLenProgram c t)))
  let leaf : Program I (List (KeyPiece R)) eI (listBitEncoding (keyPieceBits R)) :=
    flatMapWithProgram range (coreLetterPieceProgram railP y rat)
  let generic : Program I (List (ℕ × List (KeyPiece R))) eI (kPSB R) :=
    optCase (lookupGP (l.fanout ((winWordProgram bw (lWins y) s).fanout (winWordProgram bw (lWins y) t)))
      (constant _ (listBitEncoding (xTB R)) xt)) []
      (singleProgram ((inProgram o).fanout (singleProgram (mkLitPieceProgram (litsOfProgram (entProgram (listBitEncoding (readSegBits R))))))))
      (constant _ _ [])
  ifProgram (listOneP.comp l)
    (ifProgram (eqNP l (natProgram tl)) (entry (singleProgram (letterPieceKP rat (rail0Program railP) c t (natProgram 0) false)))
      (ifProgram (isNatProgram (kdP.comp l) 1) (entry strip)
        (ifProgram (isNatProgram (kdP.comp l) 2) (entry leaf) generic)))
    (constant _ _ [])

/-- **The pieces of a cup leaf.** -/
def cupPiecesProgram : Program I (List (ℕ × List (KeyPiece R))) eI (kPSB R) :=
  let w := lA y
  let c := lC y
  let ra := tableAddrP w rat
  singleProgram ((lO y).fanout (consP (mkStretchProgram ra (constant _ BB true) (natProgram 0) (cLenProgram c w) (constant _ _ (some 0)))
    (singleProgram (mkStretchProgram ra (constant _ BB false) (natProgram 0) (cLenProgram c w) (constant _ _ (some 0))))))

/-- **The pieces of a cap leaf.** -/
def capPiecesP : Program I (List (ℕ × List (KeyPiece R))) eI (kPSB R) :=
  let w := lA y
  let c := lC y
  let ra := tableAddrP w rat
  ifProgram (andP (notP (isNatProgram (cLenProgram c w) 0)) (isNatProgram (cCntProgram c w) 0)) (constant _ _ [])
    (singleProgram ((subP (addP (lO y) (capWcProgram (lWct y) w)) (natProgram 1)).fanout
      (consP (mkStretchProgram ra (constant _ BB false) (natProgram 0) (cLenProgram c w) (constant _ _ (some 0)))
        (singleProgram (mkStretchProgram ra (constant _ BB true) (natProgram 0) (cLenProgram c w) (constant _ _ (some 0)))))))

/-- Running the program `couponPiecesProgram railP listOneP kdP tl xt bw K y rat` on `i` returns the value
of `rawEntries` given in the statement. -/
theorem couponPiecesProgram_run (i : I) :
    (couponPiecesProgram railP listOneP kdP tl xt bw K y rat).run i =
      rawEntries (leafPiecesK (railP.run (0, false)) (y.run i).2.1.1 (tableAddr (rat.run i)) listOneP.run kdP.run tl
        xt bw K (y.run i).2.2.1 (y.run i).2.2.2.1 (fun _ _ t => ((y.run i).2.2.2.2.lookup t).getD 0) (y.run i).1.2
        (.coupon (y.run i).1.1.2.1 (y.run i).1.1.2.2.1 (y.run i).1.1.2.2.2)) := by
  simp only [couponPiecesProgram, leafPiecesK, ifProgram_run, Program.comp_run, lA_run, lS_run, lT_run, lO_run, lC_run,
    lWins_run, lIwt_run, capWcProgram_run, addP_run, eqNP_run, natProgram_run, isNatProgram_run, singleProgram_run, Program.fanout_run,
    letterPieceKP_run, rail0Program_run, constant_run, consP_run, mkStretchProgram_run, tableAddrP_run, half2Program_run, subP_run,
    cLenProgram_run, flatMapWithProgram_run, filterWithProgram_run, ltP_run, entProgram_run, inProgram_run, coreLetterPieceProgram_run, optCase_run,
    lookupGP_run, winWordProgram_run]
  by_cases h1 : listOneP.run (y.run i).1.1.2.1 = true
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : (y.run i).1.1.2.1 = tl
    · simp only [h2, decide_true, ↓reduceIte, rawEntries, List.map_cons, List.map_nil]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : kdP.run (y.run i).1.1.2.1 = 1
      · simp only [h3, decide_true, ↓reduceIte, rawEntries, rawKey, List.map_cons, List.map_nil]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : kdP.run (y.run i).1.1.2.1 = 2
        · simp only [h4, decide_true, ↓reduceIte, rawEntries, List.map_cons, List.map_nil, List.map_flatMap]
        · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases xt.lookup ((y.run i).1.1.2.1, (winWord bw (y.run i).2.2.1 (y.run i).1.1.2.2.1,
            winWord bw (y.run i).2.2.1 (y.run i).1.1.2.2.2)) with
          | none => rfl
          | some segs =>
              simp only [mkLitPieceProgram_run, litsOfProgram_run, entProgram_run, rawEntries, rawKey, Option.map_some,
                Option.toList_some, List.map_cons, List.map_nil]
  · rw [ite_eq_right h1, ite_eq_right h1]
    rfl

/-- Running the program `cupPiecesProgram y rat` on `i` returns the value of `rawEntries` given in the
statement. -/
theorem cupPiecesProgram_run (i : I) :
    (cupPiecesProgram (R := R) y rat).run i =
      rawEntries (leafPiecesK (railP.run (0, false)) (y.run i).2.1.1 (tableAddr (rat.run i)) listOneP.run kdP.run tl
        xt bw K (y.run i).2.2.1 (y.run i).2.2.2.1 (fun _ _ t => ((y.run i).2.2.2.2.lookup t).getD 0) (y.run i).1.2
        (.cup (y.run i).1.1.2.1)) := by
  simp only [cupPiecesProgram, leafPiecesK, singleProgram_run, Program.fanout_run, consP_run, mkStretchProgram_run, lA_run, lO_run,
    lC_run, cLenProgram_run, constant_run, natProgram_run, tableAddrP_run, rawEntries, rawKey, List.map_cons, List.map_nil,
    ↓reduceIte]

/-- Running the program `capPiecesP y rat` on `i` returns the value of `rawEntries` given in the
statement. -/
theorem capPiecesP_run (i : I) :
    (capPiecesP (R := R) y rat).run i =
      rawEntries (leafPiecesK (railP.run (0, false)) (y.run i).2.1.1 (tableAddr (rat.run i)) listOneP.run kdP.run tl
        xt bw K (y.run i).2.2.1 (y.run i).2.2.2.1 (fun _ _ t => ((y.run i).2.2.2.2.lookup t).getD 0) (y.run i).1.2
        (.cap (y.run i).1.1.2.1)) := by
  simp only [capPiecesP, leafPiecesK, wcL, ifProgram_run, andP_run, notP_run, isNatProgram_run, cLenProgram_run, cCntProgram_run, lA_run,
    lC_run, constant_run, singleProgram_run, Program.fanout_run, subP_run, addP_run, lO_run, capWcProgram_run, lWct_run,
    natProgram_run, consP_run, mkStretchProgram_run, tableAddrP_run]
  by_cases h : (y.run i).2.1.1.len (y.run i).1.1.2.1 ≠ 0 ∧ (y.run i).2.1.1.cnt (y.run i).1.1.2.1 = 0
  · rw [ite_eq_left h]
    simp [h.1, h.2, rawEntries]
  · rw [ite_eq_right h]
    have : ¬ ((!decide ((y.run i).2.1.1.len (y.run i).1.1.2.1 = 0)) && decide ((y.run i).2.1.1.cnt
        (y.run i).1.1.2.1 = 0)) = true := by
      simpa [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] using h
    rw [ite_eq_right this]
    simp only [rawEntries, rawKey, List.map_cons, List.map_nil, ↓reduceIte]

end Parts

/-- The input of the pieces of a leaf: the leaf with its offset and context, and the table of the addresses of the
words. -/
abbrev LPIn := LIn × List (ℕ × ℕ)
/-- The encoding of the input of the pieces of a leaf. -/
abbrev lPInB : BitEncoding LPIn := prodBitEncoding lInB tableB

/-- **The pieces of a leaf as a program**, input `(((token, offset), context), addresses)` (`leafPiecesK`). -/
def leafPiecesProgram : Program LPIn (List (ℕ × List (KeyPiece R))) lPInB (kPSB R) :=
  let y : Program LPIn LIn lPInB lInB := fstK (Program.identity _)
  let rat : Program LPIn (List (ℕ × ℕ)) lPInB tableB := sndK (Program.identity _)
  ifProgram (isNatProgram (lTag y) 0) (couponPiecesProgram railP listOneP kdP tl xt bw K y rat)
    (ifProgram (isNatProgram (lTag y) 1) (constant _ _ [])
      (ifProgram (isNatProgram (lTag y) 2) (cupPiecesProgram y rat) (capPiecesP y rat)))

/-- **The run of the program of the pieces of a leaf.** -/
theorem leafPiecesProgram_run (t : Token) (o : ℕ) (c : JCtx) (base0 : ℕ) (wins : List WInfo) (wct iwt : List (ℕ × ℕ))
    (rat : List (ℕ × ℕ)) :
    (leafPiecesProgram railP listOneP kdP tl xt bw K).run (((t, o), ((c, base0), (wins, (wct, iwt)))), rat) =
      rawEntries (leafPiecesK (railP.run (0, false)) c (tableAddr rat) listOneP.run kdP.run tl xt bw K wins wct
        (fun _ _ t => (iwt.lookup t).getD 0) o (leafExpr t)) := by
  obtain ⟨tg, a, s, u⟩ := t
  have hy : ∀ x : LPIn, (Program.identity lPInB).run x = x := fun _ => rfl
  simp only [leafPiecesProgram, ifProgram_run, isNatProgram_run, lTag_run, fstK_run, hy]
  by_cases h0 : tg = 0
  · subst h0
    simp only [decide_true, ↓reduceIte]
    rw [couponPiecesProgram_run]
    rfl
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : tg = 1
    · subst h1
      simp only [decide_true, ↓reduceIte, constant_run]
      rfl
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : tg = 2
      · subst h2
        simp only [decide_true, ↓reduceIte]
        rw [cupPiecesProgram_run railP listOneP kdP tl xt bw K]
        rfl
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [capPiecesP_run railP listOneP kdP tl xt bw K]
        have hl : leafExpr (tg, a, s, u) = .cap a := by
          unfold leafExpr
          match tg, h0, h1, h2 with
          | n + 3, _, _, _ => rfl
        rw [hl]
        rfl

/-- **The piece at the input of a leaf as a program** (`leafInPiecesK`). -/
def leafInPiecesProgram :
    Program LPIn (List (ℕ × KeyPiece R)) lPInB (listBitEncoding (prodBitEncoding NB (keyPieceBits R))) :=
  let y : Program LPIn LIn lPInB lInB := fstK (Program.identity _)
  let rat : Program LPIn (List (ℕ × ℕ)) lPInB tableB := sndK (Program.identity _)
  ifProgram (andP (isNatProgram (lTag y) 0) (andP (listOneP.comp (lA y)) (eqNP (lA y) (natProgram tl))))
    (singleProgram ((addP (lO y) (capWcProgram (lIwt y) (lT y))).fanout (mkStretchProgram (tableAddrP (lS y) rat) (constant _ BB true)
      (natProgram 0) (cLenProgram (lC y) (lS y)) (constant _ _ (some 0)))))
    (constant _ _ [])

/-- Running the leaf input pieces program returns the input pieces of the leaf. -/
theorem leafInPiecesProgram_run (t : Token) (o : ℕ) (c : JCtx) (base0 : ℕ) (wins : List WInfo) (wct iwt : List (ℕ × ℕ))
    (rat : List (ℕ × ℕ)) :
    (leafInPiecesProgram (R := R) listOneP tl).run (((t, o), ((c, base0), (wins, (wct, iwt)))), rat) =
      (leafInPiecesK c (tableAddr rat) listOneP.run tl (fun _ _ t => (iwt.lookup t).getD 0) o (leafExpr t)).map
        fun x => (x.1, rawKey x.2) := by
  obtain ⟨tg, a, s, u⟩ := t
  have hy : ∀ x : LPIn, (Program.identity lPInB).run x = x := fun _ => rfl
  simp only [leafInPiecesProgram, ifProgram_run, andP_run, isNatProgram_run, lTag_run, lA_run, Program.comp_run, eqNP_run, natProgram_run,
    fstK_run, sndK_run, hy, singleProgram_run, Program.fanout_run, lO_run, mkStretchProgram_run, tableAddrP_run, lS_run,
    cLenProgram_run, lC_run, constant_run, addP_run, capWcProgram_run, lIwt_run, lT_run]
  by_cases h0 : tg = 0
  · subst h0
    simp only [decide_true, Bool.true_and, leafExpr, leafInPiecesK]
    by_cases h1 : listOneP.run a = true
    · by_cases h2 : a = tl
      · subst h2
        simp [h1, rawKey]
      · simp [h2]
    · simp [h1]
  · simp only [h0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold leafExpr
    match tg, h0 with
    | 1, _ => rfl
    | 2, _ => rfl
    | n + 3, _ => rfl

section OwnerToks

variable (rail0 : Bool) (c : JCtx) (ra : ℕ → ℕ) (listOne : ℕ → Bool) (kd : ℕ → ℕ) (wins : List WInfo)
  (wct iwt : List (ℕ × ℕ))

/-- **The pieces at the word nodes of an owner by its leaf tokens.** -/
theorem ownerPiecesK_eq_toks (r : Recipe) :
    ownerPiecesK ra listOne kd tl xt bw K wct iwt rail0 c wins r =
      (List.range (leafToks r).length).flatMap fun k =>
        leafPiecesK rail0 c ra listOne kd tl xt bw K wins wct (fun _ _ t => (iwt.lookup t).getD 0)
          (((leafToks r).take k).map (wcT wct)).sum (leafExpr ((leafToks r).getD k (0, 0, 0, 0))) := by
  unfold ownerPiecesK
  rw [leavesOf_eq_toks, withOffs_eq, mapIdx_eq_range _ (leafExpr (0, 0, 0, 0)), List.flatMap_map, List.length_map]
  refine List.flatMap_congr fun k _ => ?_
  have hw : ((leafToks r).take k).map (wcL wct ∘ leafExpr) = ((leafToks r).take k).map (wcT wct) :=
    List.map_congr_left fun t _ => (wcT_eq wct t).symm
  simp only [List.getD_map, ← List.map_take, List.map_map, Nat.zero_add, hw]

/-- **The pieces at the inputs of an owner by its leaf tokens.** -/
theorem ownerInPiecesK_eq_toks (r : Recipe) :
    ownerInPiecesK (R := R) ra listOne tl wct iwt c r =
      (List.range (leafToks r).length).flatMap fun k =>
        leafInPiecesK c ra listOne tl (fun _ _ t => (iwt.lookup t).getD 0) (((leafToks r).take k).map (wcT wct)).sum
          (leafExpr ((leafToks r).getD k (0, 0, 0, 0))) := by
  unfold ownerInPiecesK
  rw [leavesOf_eq_toks, withOffs_eq, mapIdx_eq_range _ (leafExpr (0, 0, 0, 0)), List.flatMap_map, List.length_map]
  refine List.flatMap_congr fun k _ => ?_
  have hw : ((leafToks r).take k).map (wcL wct ∘ leafExpr) = ((leafToks r).take k).map (wcT wct) :=
    List.map_congr_left fun t _ => (wcT_eq wct t).symm
  simp only [List.getD_map, ← List.map_take, List.map_map, Nat.zero_add, hw]

end OwnerToks

/-- The input of the pieces of an owner: its recipe, the context of its leaves and the table of the addresses of the
words. -/
abbrev OwnerPIn := OSIn × List (ℕ × ℕ)
/-- The encoding of the input of the pieces of an owner. -/
abbrev ownerPInB : BitEncoding OwnerPIn := prodBitEncoding oSInB tableB

/-- **The pieces at the word nodes of an owner as a program**, input `((recipe, context), addresses)`
(`ownerPiecesK`). -/
def ownerPiecesProgram : Program OwnerPIn (List (ℕ × List (KeyPiece R))) ownerPInB (kPSB R) :=
  let os : Program OwnerPIn OSIn ownerPInB oSInB := fstK (Program.identity _)
  let rat : Program OwnerPIn (List (ℕ × ℕ)) ownerPInB tableB := sndK (Program.identity _)
  flatMapWithProgram (enumProgram (ownerLeafToksProgram.comp os))
    ((leafPiecesProgram railP listOneP kdP tl xt bw K).comp ((leafAtP.comp ((entProgram _).fanout (inProgram os))).fanout (inProgram rat)))

/-- Running the program `ownerPiecesProgram railP listOneP kdP tl xt bw K` on `((r, x), rat)` returns the
value of `rawEntries` given in the statement. -/
theorem ownerPiecesProgram_run (r : Recipe) (x : LCx) (rat : List (ℕ × ℕ)) :
    (ownerPiecesProgram railP listOneP kdP tl xt bw K).run ((r, x), rat) =
      rawEntries (ownerPiecesK (tableAddr rat) listOneP.run kdP.run tl xt bw K x.2.2.1 x.2.2.2 (railP.run (0, false))
        x.1.1 x.2.1 r) := by
  rw [ownerPiecesK_eq_toks]
  have hy : ∀ x : OwnerPIn, (Program.identity ownerPInB).run x = x := fun _ => rfl
  simp only [ownerPiecesProgram, flatMapWithProgram_run, enumProgram_run, Program.comp_run, ownerLeafToksProgram_run, fstK_run, sndK_run, hy,
    Program.fanout_run, entProgram_run, inProgram_run]
  rw [CutGraph.mapIdx_pair_eq_range _ (0, 0, 0, 0), List.flatMap_map, rawEntries, List.map_flatMap]
  refine List.flatMap_congr fun k _ => ?_
  rw [leafAtP_run]
  exact leafPiecesProgram_run railP listOneP kdP tl xt bw K _ _ _ _ _ _ _ _

/-- **The pieces at the inputs of an owner as a program** (`ownerInPiecesK`). -/
def ownerInPiecesProgram :
    Program OwnerPIn (List (ℕ × KeyPiece R)) ownerPInB (listBitEncoding (prodBitEncoding NB (keyPieceBits R))) :=
  let os : Program OwnerPIn OSIn ownerPInB oSInB := fstK (Program.identity _)
  let rat : Program OwnerPIn (List (ℕ × ℕ)) ownerPInB tableB := sndK (Program.identity _)
  flatMapWithProgram (enumProgram (ownerLeafToksProgram.comp os))
    ((leafInPiecesProgram listOneP tl).comp ((leafAtP.comp ((entProgram _).fanout (inProgram os))).fanout (inProgram rat)))

/-- Running the owner input pieces program returns the input pieces of the owner. -/
theorem ownerInPiecesProgram_run (r : Recipe) (x : LCx) (rat : List (ℕ × ℕ)) :
    (ownerInPiecesProgram (R := R) listOneP tl).run ((r, x), rat) =
      (ownerInPiecesK (tableAddr rat) listOneP.run tl x.2.2.1 x.2.2.2 x.1.1 r).map fun y => (y.1, rawKey y.2) := by
  rw [ownerInPiecesK_eq_toks]
  have hy : ∀ x : OwnerPIn, (Program.identity ownerPInB).run x = x := fun _ => rfl
  simp only [ownerInPiecesProgram, flatMapWithProgram_run, enumProgram_run, Program.comp_run, ownerLeafToksProgram_run, fstK_run, sndK_run,
    hy, Program.fanout_run, entProgram_run, inProgram_run]
  rw [CutGraph.mapIdx_pair_eq_range _ (0, 0, 0, 0), List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun k _ => ?_
  rw [leafAtP_run]
  exact leafInPiecesProgram_run listOneP tl _ _ _ _ _ _ _ _

end Leaf

/-! ## The pieces of a port -/

section PortForms

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The run starts are the partial sums of the run lengths from `c`. -/
theorem runStarts_eq : ∀ (c : ℕ) (rs : List Run),
    runStarts c rs = (List.range rs.length).map fun m => c + ((rs.map fun a => a.2.1).take m).sum
  | c, [] => rfl
  | c, a :: rs => by
      rw [runStarts, runStarts_eq (c + a.2.1) rs, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 1
      refine List.map_congr_left fun m _ => ?_
      simp only [Function.comp_apply, List.map_cons, List.take_succ_cons, List.sum_cons, Nat.add_assoc]

/-- **A piece read in the other orientation** of a word of length `n`. -/
def mirrorKey (n : ℕ) : KeyPiece R → KeyPiece R
  | .inl s => .inl s
  | .inr (w, b, s, e, q) => .inr (w, !b, n - e, n - s, q)

/-- The raw key of a mirrored piece is the mirrored key. -/
theorem rawKey_mirror (n : ℕ) (x : RawPiece R) : rawKey (mirrorPiece n x) = mirrorKey n (rawKey x) := by
  rcases x with s | ⟨w, b, s, e, f⟩ <;> rfl

variable (rail : Letter → Bool) (p : MacroState) (ra ad : ℕ → ℕ) (listOne : ℕ → Bool) (kd : ℕ → ℕ) (tl : ℕ)
  (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ) (wct iwt : List (ℕ × ℕ))

/-- The origin pieces of a word node from numbers, in closed form. -/
theorem originPiecesC_word (v k : ℕ) :
    originPiecesC rail p ra ad listOne kd tl xt bw K wct iwt (.word v k) =
      if isOwner (vertexAt p v) then
        numberPieces 0 (((ownerPiecesK ra listOne kd tl xt bw K wct iwt (rail (0, false))
          (ctxOf rail p.1.1 (recipeOf (vertexAt p v))) (windowsOf bw p.1.1) (recipeOf (vertexAt p v))).lookup k).getD
            [])
      else [] := by
  dsimp only [originPiecesC]
  cases h : (vertexAt p v).1 <;> simp [isOwner, recipeOf, h]

/-- The input pieces of a word node from numbers, in closed form. -/
theorem inputPiecesC_word (v k : ℕ) :
    inputPiecesC (R := R) rail p ra listOne tl wct iwt (.word v k) =
      if isOwner (vertexAt p v) then
        numberPieces 0 (((ownerInPiecesK ra listOne tl wct iwt (ctxOf rail p.1.1 (recipeOf (vertexAt p v)))
          (recipeOf (vertexAt p v))).lookup k).toList)
      else [] := by
  dsimp only [inputPiecesC]
  cases h : (vertexAt p v).1 <;> simp [isOwner, recipeOf, h]

end PortForms

section Programs

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
  (kdP : Program ℕ ℕ NB NB) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)
  {I : Type} {eI : BitEncoding I}

/-- **A piece read in the other orientation, as a program** (`mirrorKey`). -/
def mirrorKeyProgram (n : Program I ℕ eI NB) (q : Program I (KeyPiece R) eI (keyPieceBits R)) :
    Program I (KeyPiece R) eI (keyPieceBits R) :=
  let code := pieceCodeProgram q
  ifProgram ((optionIsSome _).comp (fstK code)) q
    (mkStretchProgram (fstK (sndK code)) (notP (fstK (sndK (sndK code)))) (subP n (fstK (sndK (sndK (sndK (sndK code))))))
      (subP n (fstK (sndK (sndK (sndK code))))) (sndK (sndK (sndK (sndK (sndK code))))))

/-- Running the program `mirrorKeyProgram n q` on `i` returns `mirrorKey (n.run i) (q.run i)`. -/
@[simp] theorem mirrorKeyProgram_run (n : Program I ℕ eI NB) (q : Program I (KeyPiece R) eI (keyPieceBits R)) (i : I) :
    (mirrorKeyProgram n q).run i = mirrorKey (n.run i) (q.run i) := by
  simp only [mirrorKeyProgram, ifProgram_run, Program.comp_run, optionIsSome_run, fstK_run, sndK_run, pieceCodeProgram_run,
    mkStretchProgram_run, notP_run, subP_run]
  generalize q.run i = x
  rcases x with s | ⟨w, b, s, e, q'⟩ <;> rfl

/-- **The raw pieces of the exposed ends of a port as a program** (`portPiecesC`), the address of the word of the port
read in the table `adt`. -/
def portRawProgram (q : Program I (ℕ × Bool) eI PB) (z : Program I RCx eI rCxB) (adt : Program I (List (ℕ × ℕ)) eI tableB) :
    Program I (List (KeyPiece R)) eI (listBitEncoding (keyPieceBits R)) :=
  let J := prodBitEncoding (prodBitEncoding NB NB) eI
  let vk : Program ((ℕ × ℕ) × I) (ℕ × ℕ) J (prodBitEncoding NB NB) := entProgram _
  let vt := inProgram (eA := prodBitEncoding NB NB) (zVt z)
  let runs : Program ((ℕ × ℕ) × I) (List Run) J runsB := getDP (sndK vk) (fstK (sndK (getDP (fstK vk) vt dVRec))) []
  let bbs : Program ((ℕ × ℕ) × I) (List ℕ) J (listBitEncoding NB) :=
    flatMapWithProgram vt (sndK (sndK (sndK (sndK (entProgram vRecB)))))
  let cut : Program ((ℕ × ℕ) × I) (List Run) J runsB := refineRunsProgram.comp (runs.fanout bbs)
  let lens : Program ((ℕ × ℕ) × I) (List ℕ) J (listBitEncoding NB) := mapWithProgram cut (runLen (entProgram runB))
  let starts : Program ((ℕ × ℕ) × I) (List ℕ) J (listBitEncoding NB) :=
    mapWithProgram (enumProgram cut) (sumTakeProgram (fstK (entProgram _)) (inProgram lens))
  let K2 := prodBitEncoding (prodBitEncoding runB NB) J
  let a : Program ((Run × ℕ) × ((ℕ × ℕ) × I)) Run K2 runB := fstK (entProgram _)
  let st : Program ((Run × ℕ) × ((ℕ × ℕ) × I)) ℕ K2 NB := sndK (entProgram _)
  let qq : Program ((Run × ℕ) × ((ℕ × ℕ) × I)) (ℕ × Bool) K2 PB := inProgram (inProgram q)
  let piece : Program ((Run × ℕ) × ((ℕ × ℕ) × I)) (KeyPiece R) K2 (keyPieceBits R) :=
    mkStretchProgram (tableAddrP (fstK qq) (inProgram (inProgram adt))) (notP (sndK qq)) st (addP st (runLen a)) (constant _ _ (some 0))
  optCase (portVertexProgram (xVerts (zX z)) q) (0, 0) (mapWithProgram (zipP 0 cut starts) piece) (constant _ _ [])

/-- **The raw pieces at a word origin as a program**: those of the owner of the vertex at its word node. -/
def wordRawProgram (v k : Program I ℕ eI NB) (z : Program I RCx eI rCxB) (rat : Program I (List (ℕ × ℕ)) eI tableB) :
    Program I (List (KeyPiece R)) eI (listBitEncoding (keyPieceBits R)) :=
  let vert := getDP v (xVerts (zX z)) (.inl 0, [])
  ifProgram (isOwnerProgram vert)
    (lookupDP k ((ownerPiecesProgram railP listOneP kdP tl xt bw K).comp
      (((recipeOfProgram vert).fanout (ownerCtxProgram railP v z)).fanout rat)) (constant _ _ []))
    (constant _ _ [])

/-- **The raw piece at the input of a word origin as a program.** -/
def wordInRawProgram (v k : Program I ℕ eI NB) (z : Program I RCx eI rCxB) (rat : Program I (List (ℕ × ℕ)) eI tableB) :
    Program I (List (KeyPiece R)) eI (listBitEncoding (keyPieceBits R)) :=
  let vert := getDP v (xVerts (zX z)) (.inl 0, [])
  ifProgram (isOwnerProgram vert)
    (optCase (lookupGP k ((ownerInPiecesProgram (R := R) listOneP tl).comp
      (((recipeOfProgram vert).fanout (ownerCtxProgram railP v z)).fanout rat))) (.inl []) (singleProgram (entProgram _)) (constant _ _ []))
    (constant _ _ [])

/-- **The pieces at the origin of a key as a program**, input `(key, input)` (`originPiecesC`): the raw pieces of the
word node of an owner, of the port of a rotation read in the other orientation and reversed then in order, or of the
two ports of a ribbon, their parts numbered in order. -/
def originPiecesProgram (z : Program I RCx eI rCxB) (rat adt : Program I (List (ℕ × ℕ)) eI tableB) :
    Program ((ℕ × KeyOrigin) × I) (List (KeyPiece R)) (prodBitEncoding keyBits eI)
      (listBitEncoding (keyPieceBits R)) :=
  let code := keyCodeEP (eI := eI)
  let tag := fstK code
  let q₀ := fstK (sndK code)
  let q₁ := fstK (sndK (sndK (sndK code)))
  let z' := inProgram (eA := keyBits) z
  let rat' := inProgram (eA := keyBits) rat
  let adt' := inProgram (eA := keyBits) adt
  let n₀ := ribLenProgram (sndK (sndK (fstK (zSB z')))) (xTab (zX z')) (fstK q₀)
  let ports₀ : Program ((ℕ × KeyOrigin) × I) (List (KeyPiece R)) (prodBitEncoding keyBits eI)
      (listBitEncoding (keyPieceBits R)) := portRawProgram q₀ z' adt'
  (renumberProgram R).comp (ifProgram (isNatProgram tag 0) (wordRawProgram railP listOneP kdP tl xt bw K (fstK q₀) (fstK q₁) z' rat')
    (ifProgram (isNatProgram tag 3) (appP ports₀ (portRawProgram q₁ z' adt'))
      (appP (revProgram (mapWithProgram ports₀ (mirrorKeyProgram (inProgram n₀) (entProgram _)))) ports₀)))

/-- **The pieces at the keys as a program** (`originPiecesC` at every key). -/
def originsProgram (z : Program I RCx eI rCxB) (rat adt : Program I (List (ℕ × ℕ)) eI tableB) :
    Program I (List (ℕ × List (KeyPiece R))) eI (kPSB R) :=
  mapWithProgram (xKeys (zX z)) ((fstK (entProgram keyBits)).fanout (originPiecesProgram railP listOneP kdP tl xt bw K z rat adt))

/-- **The pieces at the input of an origin as a program** (`inputPiecesC`). -/
def inPiecesOfProgram (o : Program I KeyOrigin eI keyOriginBits) (z : Program I RCx eI rCxB)
    (rat : Program I (List (ℕ × ℕ)) eI tableB) : Program I (List (KeyPiece R)) eI (listBitEncoding (keyPieceBits R)) :=
  let code := originCodeProgram o
  ifProgram (isNatProgram (fstK code) 0)
    ((renumberProgram R).comp (wordInRawProgram railP listOneP tl (fstK (fstK (sndK code))) (fstK (fstK (sndK (sndK (sndK code)))))
      z rat))
    (constant _ _ [])

/-- **The pieces at the inputs as a program**: at every key of the list, the pieces at the input of its origin. -/
def inputsPiecesProgram (ins : Program I (List ℕ) eI (listBitEncoding NB)) (z : Program I RCx eI rCxB)
    (rat : Program I (List (ℕ × ℕ)) eI tableB) : Program I (List (ℕ × List (KeyPiece R))) eI (kPSB R) :=
  let k : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  let found : Program (ℕ × I) (Option KeyOrigin) (prodBitEncoding NB eI) (optionBitEncoding keyOriginBits) :=
    lookupGP k (inProgram (xKeys (zX z)))
  let ps : Program (ℕ × I) (List (KeyPiece R)) (prodBitEncoding NB eI) (listBitEncoding (keyPieceBits R)) :=
    optCase found (.word 0 0) (inPiecesOfProgram railP listOneP tl (entProgram keyOriginBits) (inProgram (inProgram z)) (inProgram (inProgram rat)))
      (constant _ _ [])
  mapWithProgram ins (k.fanout ps)

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {TP : TablePieces listOne tsrc}
  (z : Program I RCx eI rCxB) (i : I) (x : CSIn) (cn : List ℕ) (wct iwt : List (ℕ × ℕ))
  (rat adt : Program I (List (ℕ × ℕ)) eI tableB)

/-- Running the raw port program returns the raw pieces of the port. -/
theorem portRawProgram_run (q : Program I (ℕ × Bool) eI PB)
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, (cn, lensS x.1)), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (portRawProgram (R := R) q z adt).run i = (portPiecesC railP.run x.1 (tableAddr (adt.run i)) (q.run i)).map rawKey := by
  unfold portRawProgram
  rw [optCase_run, portVertexProgram_run (xVerts (zX z)) q x.1 i (by simp [hz])]
  unfold portPiecesC
  cases hpv : portVertex x.1 (q.run i) with
  | none => rfl
  | some vk =>
      obtain ⟨hv, hk, -⟩ := portVertex_spec hpv
      simp only [mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, refineRunsProgram_run, getDP_run, fstK_run,
        sndK_run, entProgram_run, inProgram_run, zVt_run, hz, vrecs_getD hv, flatMapWithProgram_run, enumProgram_run, sumTakeProgram_run,
        runLen_run]
      rw [vrecC_runs _ _ hk, vrecs_blockBounds, mapIdx_pair_eq_range _ (0, 0, false), List.map_map, List.map_map,
        runStarts_eq]
      simp only [Function.comp_def, Nat.zero_add, List.getD_eq_getElem?_getD]
      refine List.map_congr_left fun a _ => ?_
      simp only [mkStretchProgram_run, tableAddrP_run, fstK_run, sndK_run, inProgram_run, entProgram_run, notP_run, addP_run,
        runLen_run, constant_run, rawKey, ↓reduceIte]

/-- Running the raw word program returns the raw pieces of the word. -/
theorem wordRawProgram_run (v k : Program I ℕ eI NB)
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, (cn, lensS x.1)), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (wordRawProgram railP listOneP kdP tl xt bw K v k z rat).run i =
      if isOwner (vertexAt x.1 (v.run i)) then
        (((ownerPiecesK (tableAddr (rat.run i)) listOneP.run kdP.run tl xt bw K wct iwt (railP.run (0, false))
          (ctxOf railP.run x.1.1.1 (recipeOf (vertexAt x.1 (v.run i)))) (windowsOf bw x.1.1.1)
          (recipeOf (vertexAt x.1 (v.run i)))).lookup (k.run i)).getD []).map rawKey
      else [] := by
  simp only [wordRawProgram, ifProgram_run, isOwnerProgram_run, getDP_run, xVerts_run, zX_run, hz, lookupDP_run, Program.comp_run,
    Program.fanout_run, recipeOfProgram_run, ownerCtxProgram_run railP bw z i x _ _ wct iwt v hz, ownerPiecesProgram_run, constant_run,
    lookup_rawEntries, getD_map_nil]
  rfl

/-- Running the raw input word program returns the raw input pieces of the word. -/
theorem wordInRawProgram_run (v k : Program I ℕ eI NB)
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, (cn, lensS x.1)), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (wordInRawProgram (R := R) railP listOneP tl v k z rat).run i =
      if isOwner (vertexAt x.1 (v.run i)) then
        (((ownerInPiecesK (tableAddr (rat.run i)) listOneP.run tl wct iwt
          (ctxOf railP.run x.1.1.1 (recipeOf (vertexAt x.1 (v.run i)))) (recipeOf (vertexAt x.1 (v.run i)))).lookup
            (k.run i)).toList).map rawKey
      else [] := by
  simp only [wordInRawProgram, ifProgram_run, isOwnerProgram_run, getDP_run, xVerts_run, zX_run, hz, Program.comp_run,
    Program.fanout_run, recipeOfProgram_run, constant_run, optCase_run, lookupGP_run, ownerInPiecesProgram_run,
    ownerCtxProgram_run railP bw z i x _ _ wct iwt v hz, lookup_map_snd]
  simp only [vertexAt]
  by_cases hv : isOwner (x.1.1.2.2.getD (v.run i) (.inl 0, [])) = true
  · simp only [hv, ↓reduceIte]
    split
    · rename_i a heq
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp heq
      rw [hy]
      rfl
    · rename_i heq
      rw [Option.map_eq_none_iff.mp heq]
      rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- Running the origin pieces program returns the origin pieces of the key. -/
theorem originPiecesProgram_run (t : ℕ × KeyOrigin)
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, (cn, lensS x.1)), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (originPiecesProgram railP listOneP kdP tl xt bw K z rat adt).run (t, i) =
      originPiecesC railP.run x.1 (tableAddr (rat.run i)) (tableAddr (adt.run i)) listOneP.run kdP.run tl xt bw K wct
        iwt t.2 := by
  have hz' : (inProgram (eA := keyBits) (eI := eI) (eX := rCxB) z).run (t, i) = z.run i := rfl
  have hport : ∀ q : Program ((ℕ × KeyOrigin) × I) (ℕ × Bool) (prodBitEncoding keyBits eI) PB,
      (portRawProgram (R := R) q (inProgram (eA := keyBits) z) (inProgram (eA := keyBits) adt)).run (t, i) =
        (portPiecesC railP.run x.1 (tableAddr (adt.run i)) (q.run (t, i))).map rawKey := fun q =>
    portRawProgram_run railP bw (inProgram (eA := keyBits) z) (t, i) x cn wct iwt (inProgram (eA := keyBits) adt) q (hz'.trans hz)
  have hlen : ∀ q : ℕ × Bool, (lensS x.1).getD (((x.1.1.2.1).lookup q.1).getD 0) 0 = portLen x.1 q :=
    fun q => (portLen_eq q).symm
  have hmir : ∀ (n : ℕ) (l : List (RawPiece R)),
      ((l.map rawKey).map (mirrorKey n)).reverse ++ l.map rawKey = ((l.map (mirrorPiece n)).reverse ++ l).map rawKey :=
    fun n l => by simp only [List.map_append, List.map_reverse, List.map_map, Function.comp_def, rawKey_mirror]
  obtain ⟨off, o⟩ := t
  cases o with
  | word v k =>
      simp only [originPiecesProgram, Program.comp_run, renumberProgram_run, ifProgram_run, isNatProgram_run, fstK_run, keyCodeEP_run,
        KeyOrigin.code, decide_true, ↓reduceIte]
      rw [wordRawProgram_run railP listOneP kdP tl xt bw K _ _ x cn wct iwt _ _ _ (hz'.trans hz), originPiecesC_word]
      simp only [fstK_run, sndK_run, keyCodeEP_run, KeyOrigin.code, inProgram_run]
      by_cases hv : isOwner (vertexAt x.1 v) = true
      · simp only [hv, ↓reduceIte]
        exact renumberFrom_rawKey 0 _
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        rfl
  | rotCup q P =>
      simp only [originPiecesProgram, Program.comp_run, renumberProgram_run, ifProgram_run, isNatProgram_run, fstK_run, keyCodeEP_run,
        KeyOrigin.code, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 3 by omega, decide_false, Bool.false_eq_true,
        ↓reduceIte, appP_run, revProgram_run, mapWithProgram_run, mirrorKeyProgram_run, inProgram_run, entProgram_run, ribLenProgram_run, sndK_run,
        zSB_run, xTab_run, zX_run, hport, hz, hlen, hmir, renumberFrom_rawKey]
      rfl
  | rotCap q P =>
      simp only [originPiecesProgram, Program.comp_run, renumberProgram_run, ifProgram_run, isNatProgram_run, fstK_run, keyCodeEP_run,
        KeyOrigin.code, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 3 by omega, decide_false, Bool.false_eq_true,
        ↓reduceIte, appP_run, revProgram_run, mapWithProgram_run, mirrorKeyProgram_run, inProgram_run, entProgram_run, ribLenProgram_run, sndK_run,
        zSB_run, xTab_run, zX_run, hport, hz, hlen, hmir, renumberFrom_rawKey]
      rfl
  | ribCap q₀ P₀ q₁ P₁ =>
      simp only [originPiecesProgram, Program.comp_run, renumberProgram_run, ifProgram_run, isNatProgram_run, fstK_run, keyCodeEP_run,
        KeyOrigin.code, show (3 : ℕ) ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        appP_run, sndK_run, hport, ← List.map_append, renumberFrom_rawKey]
      rfl

/-- Running the origins program returns the origins of the keys. -/
theorem originsProgram_run
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, (cn, lensS x.1)), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (originsProgram railP listOneP kdP tl xt bw K z rat adt).run i =
      x.2.2.2.1.map fun t => (t.1, originPiecesC railP.run x.1 (tableAddr (rat.run i)) (tableAddr (adt.run i))
        listOneP.run kdP.run tl xt bw K wct iwt t.2) := by
  simp only [originsProgram, mapWithProgram_run, Program.fanout_run, fstK_run, entProgram_run, xKeys_run, zX_run, hz]
  refine List.map_congr_left fun t _ => ?_
  rw [originPiecesProgram_run railP listOneP kdP tl xt bw K z i x cn wct iwt rat adt t hz]

/-- Running the input pieces program returns the input pieces of the key. -/
theorem inPiecesOfProgram_run (o : Program I KeyOrigin eI keyOriginBits)
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, (cn, lensS x.1)), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (inPiecesOfProgram (R := R) railP listOneP tl o z rat).run i =
      inputPiecesC railP.run x.1 (tableAddr (rat.run i)) listOneP.run tl wct iwt (o.run i) := by
  unfold inPiecesOfProgram
  rw [ifProgram_run]
  cases ho : o.run i with
  | word v k =>
      simp only [isNatProgram_run, fstK_run, originCodeProgram_run, ho, KeyOrigin.code, decide_true, ↓reduceIte,
        Program.comp_run, renumberProgram_run]
      rw [wordInRawProgram_run railP listOneP tl bw z i x cn wct iwt rat _ _ hz, inputPiecesC_word]
      simp only [fstK_run, sndK_run, originCodeProgram_run, ho, KeyOrigin.code]
      by_cases hv : isOwner (vertexAt x.1 v) = true
      · simp only [hv, ↓reduceIte]
        exact renumberFrom_rawKey 0 _
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        rfl
  | rotCup q P => simp [isNatProgram_run, originCodeProgram_run, ho, KeyOrigin.code, inputPiecesC]
  | rotCap q P => simp [isNatProgram_run, originCodeProgram_run, ho, KeyOrigin.code, inputPiecesC]
  | ribCap q₀ P₀ q₁ P₁ => simp [isNatProgram_run, originCodeProgram_run, ho, KeyOrigin.code, inputPiecesC]

/-- Running the inputs pieces program returns the input pieces of all keys. -/
theorem inputsPiecesProgram_run (ins : Program I (List ℕ) eI (listBitEncoding NB))
    (hz : z.run i = (((List.range x.1.1.2.2.length).map (vrecC railP.run x.1 TP x.2.1 x.2.2.1),
      ((sizesC railP.run x.1, (cn, lensS x.1)), x)), (wct, (iwt, windowsOf bw x.1.1.1)))) :
    (inputsPiecesProgram (R := R) railP listOneP tl ins z rat).run i =
      (ins.run i).map fun k => (k, ((x.2.2.2.1.lookup k).map
        (inputPiecesC railP.run x.1 (tableAddr (rat.run i)) listOneP.run tl wct iwt)).getD []) := by
  simp only [inputsPiecesProgram, mapWithProgram_run, Program.fanout_run, entProgram_run]
  refine List.map_congr_left fun k _ => ?_
  rw [optCase_run]
  simp only [lookupGP_run, entProgram_run, inProgram_run, xKeys_run, zX_run, hz]
  cases x.2.2.2.1.lookup k with
  | none => rfl
  | some o =>
      simp only [Option.map_some, Option.getD_some]
      exact congrArg (Prod.mk k) (inPiecesOfProgram_run railP listOneP tl bw (TP := TP) (inProgram (inProgram z)) (o, (k, i)) x cn wct
        iwt (inProgram (inProgram rat)) (entProgram keyOriginBits) (by simp only [inProgram_run, hz]))

end Programs

/-! ## The pieces from the data of the reads -/

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP ntOneP : Program ℕ Bool NB BB) (kdP : Program ℕ ℕ NB NB) (tl : ℕ)
  (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)

/-- The table of the addresses of the recipe words of the state of the reads (`derivedRa`). -/
def raTabProgram : Program ReadsIn (List (ℕ × ℕ)) readsInB tableB :=
  DerivedProg.derivedRaTableProgram.comp (xP (fstK (Program.identity readsInB)))

/-- The table of the addresses of the words of the ribbons of the state of the reads (`wrapperAddr`). -/
def adTabProgram : Program ReadsIn (List (ℕ × ℕ)) readsInB tableB :=
  DerivedProg.wrapperTableProgram.comp (xP (fstK (Program.identity readsInB)))

/-- Running the program `raTabProgram` on `d` returns `DerivedProg.derivedRaTableProgram.run d.1.1`. -/
@[simp] theorem raTabProgram_run (d : ReadsIn) : raTabProgram.run d = DerivedProg.derivedRaTableProgram.run d.1.1 := rfl

/-- Running the program `adTabProgram` on `d` returns `DerivedProg.wrapperTableProgram.run d.1.1`. -/
@[simp] theorem adTabProgram_run (d : ReadsIn) : adTabProgram.run d = DerivedProg.wrapperTableProgram.run d.1.1 := rfl

/-- **The pieces at the keys from the data of the reads.** -/
def originsReadsProgram : Program ReadsIn (List (ℕ × List (KeyPiece R))) readsInB (kPSB R) :=
  originsProgram railP ntOneP kdP tl xt bw K (rcxProgram railP piecesP listOneP bw) raTabProgram adTabProgram

/-- **The pieces at the inputs from the data of the reads.** -/
def inputOriginsReadsProgram : Program ReadsIn (List (ℕ × List (KeyPiece R))) readsInB (kPSB R) :=
  inputsPiecesProgram railP ntOneP tl (fstK (sndK (sndK (sndK (Program.identity readsInB))))) (rcxProgram railP piecesP listOneP bw)
    raTabProgram

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
  (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
  (hL : ∀ l, listOneP.run l = listOne l)

include hrail hP hL in
/-- Running the program `originsReadsProgram railP piecesP listOneP ntOneP kdP tl xt bw K` on `d` returns
the value of `d.1.2.2.2.1.map` given in the statement. -/
theorem originsReadsProgram_run (d : ReadsIn) :
    (originsReadsProgram railP piecesP listOneP ntOneP kdP tl xt bw K).run d =
      d.1.2.2.2.1.map fun t => (t.1, originPiecesC railP.run d.1.1
        (tableAddr (DerivedProg.derivedRaTableProgram.run d.1.1))
        (tableAddr (DerivedProg.wrapperTableProgram.run d.1.1)) ntOneP.run kdP.run tl xt bw K d.2.1 d.2.2.1 t.2) := by
  unfold originsReadsProgram
  rw [originsProgram_run railP ntOneP kdP tl xt bw K (rcxProgram railP piecesP listOneP bw) d d.1 (cntsS railP.run d.1.1) d.2.1
    d.2.2.1 raTabProgram adTabProgram (rcxProgram_run railP piecesP listOneP bw TP hrail hP hL d)]
  rfl

include hrail hP hL in
/-- Running the program `inputOriginsReadsProgram railP piecesP listOneP ntOneP tl bw` on `d` returns the
value of `d.2.2.2.1.map` given in the statement. -/
theorem inputOriginsReadsProgram_run (d : ReadsIn) :
    (inputOriginsReadsProgram railP piecesP listOneP ntOneP tl bw (R := R)).run d =
      d.2.2.2.1.map fun k => (k, ((d.1.2.2.2.1.lookup k).map (inputPiecesC railP.run d.1.1
        (tableAddr (DerivedProg.derivedRaTableProgram.run d.1.1)) ntOneP.run tl d.2.1 d.2.2.1)).getD []) := by
  unfold inputOriginsReadsProgram
  rw [inputsPiecesProgram_run railP ntOneP tl bw (rcxProgram railP piecesP listOneP bw) d d.1 (cntsS railP.run d.1.1) d.2.1
    d.2.2.1 raTabProgram _ (rcxProgram_run railP piecesP listOneP bw TP hrail hP hL d)]
  rfl

end Reads

end SymPlGH.Record.Direct.CutGraph
