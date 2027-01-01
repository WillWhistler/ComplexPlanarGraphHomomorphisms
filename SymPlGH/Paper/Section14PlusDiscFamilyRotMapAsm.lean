module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapData

/-!
# The tokens of the disc of the map of a rotated form, as a program (Lemma 14.36)

The constructions round the disc of the map of the form (`adjRT`, `adjLT`, `wrapsT`, `inclLT`, `inclRT`, `pairT`),
on tokens with the length of the front, as programs (`adjRTP`, `adjLTP`, `wrapsTP`, `inclLTP`, `inclRTP`, `rotDiscTP`).
The wraps by the ports are printed port by port, the length of the front at each wrap being that of the disc inside
and twice the lengths of the ports from that wrap inwards (`wrapsT_eq`).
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
  wordLens flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run dropP dropP_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## Fields of sides and parts -/

/-- The side read where there is none. -/
def dfltSide : SRotSide P := ⟨false, ⟨.local, none, [], []⟩, ⟨.local, none, [], []⟩⟩

/-- The expressions of the local tensors of an atom. -/
def pieceLocals (a : SPiece P) : List (CExpr P.R.signature) := if a.kind = .local then a.expr.toList else []

theorem sTermLocals_atom (a : SPiece P) : sTermLocals (.atom a) = pieceLocals a := rfl

section Fields

variable {Y : Type} {eY : BitEncoding Y}

/-- The side, the inclusion and the adjoint of a symbolic side. -/
def sideFieldsP (s : Program Y (SRotSide P) eY (srotSideBits P)) :
    Program Y (Bool × SPiece P × SPiece P) eY (prodBitEncoding BB (prodBitEncoding (spieceBits P) (spieceBits P))) :=
  (castP (prodBitEncoding BB (prodBitEncoding (spieceBits P) (spieceBits P))) (Program.identity (srotSideBits P))
    (fun s => (s.side, s.incl, s.adj)) (fun _ => rfl)).comp s

@[simp] theorem sideFieldsP_run (s : Program Y (SRotSide P) eY (srotSideBits P)) (y : Y) :
    (sideFieldsP s).run y = ((s.run y).side, (s.run y).incl, (s.run y).adj) := rfl

/-- The side of a symbolic side. -/
def sSideP (s : Program Y (SRotSide P) eY (srotSideBits P)) : Program Y Bool eY BB :=
  (projectFirst BB _).comp (sideFieldsP s)

/-- The inclusion of a symbolic side. -/
def sInclP (s : Program Y (SRotSide P) eY (srotSideBits P)) : Program Y (SPiece P) eY (spieceBits P) :=
  (projectFirst (spieceBits P) (spieceBits P)).comp ((projectSecond BB _).comp (sideFieldsP s))

/-- The adjoint of a symbolic side. -/
def sAdjP (s : Program Y (SRotSide P) eY (srotSideBits P)) : Program Y (SPiece P) eY (spieceBits P) :=
  (projectSecond (spieceBits P) (spieceBits P)).comp ((projectSecond BB _).comp (sideFieldsP s))

@[simp] theorem sSideP_run (s : Program Y (SRotSide P) eY (srotSideBits P)) (y : Y) :
    (sSideP s).run y = (s.run y).side := rfl

@[simp] theorem sInclP_run (s : Program Y (SRotSide P) eY (srotSideBits P)) (y : Y) :
    (sInclP s).run y = (s.run y).incl := rfl

@[simp] theorem sAdjP_run (s : Program Y (SRotSide P) eY (srotSideBits P)) (y : Y) :
    (sAdjP s).run y = (s.run y).adj := rfl

/-- The fields of a symbolic part. -/
def pieceFieldsP (a : Program Y (SPiece P) eY (spieceBits P)) :
    Program Y (ℕ × Option (CExpr P.R.signature) × List SItem × List SItem) eY
      (prodBitEncoding NB (prodBitEncoding (optionBitEncoding (compressBits (S := P.R.signature)))
        (prodBitEncoding swBits swBits))) :=
  (castP _ (Program.identity (spieceBits P)) SPiece.fields (fun _ => rfl)).comp a

@[simp] theorem pieceFieldsP_run (a : Program Y (SPiece P) eY (spieceBits P)) (y : Y) :
    (pieceFieldsP a).run y = (a.run y).fields := rfl

/-- The source of a symbolic part. -/
def pieceSrcP (a : Program Y (SPiece P) eY (spieceBits P)) : Program Y (List SItem) eY swBits :=
  (projectFirst swBits swBits).comp ((projectSecond _ _).comp ((projectSecond NB _).comp (pieceFieldsP a)))

/-- The target of a symbolic part. -/
def pieceTgtP (a : Program Y (SPiece P) eY (spieceBits P)) : Program Y (List SItem) eY swBits :=
  (projectSecond swBits swBits).comp ((projectSecond _ _).comp ((projectSecond NB _).comp (pieceFieldsP a)))

@[simp] theorem pieceSrcP_run (a : Program Y (SPiece P) eY (spieceBits P)) (y : Y) :
    (pieceSrcP a).run y = (a.run y).src := rfl

@[simp] theorem pieceTgtP_run (a : Program Y (SPiece P) eY (spieceBits P)) (y : Y) :
    (pieceTgtP a).run y = (a.run y).tgt := rfl

/-- **The expressions of the local tensors of an atom**, as a program. -/
def pieceLocalsP (a : Program Y (SPiece P) eY (spieceBits P)) :
    Program Y (List (CExpr P.R.signature)) eY (listBitEncoding compressBits) :=
  let f := pieceFieldsP a
  let e := (projectFirst (optionBitEncoding compressBits) _).comp ((projectSecond NB _).comp f)
  ifProgram (andP (isNatProgram ((projectFirst NB _).comp f) (pieceKindCode .local)) ((optionIsSome compressBits).comp e))
    (singleProgram ((optionGetD compressBits dfltExpr).comp e)) (constant _ _ [])

theorem pieceKindCode_eq_local (k : PieceKind) : pieceKindCode k = pieceKindCode .local ↔ k = .local :=
  ⟨fun h => pieceKindCode_injective h, fun h => h ▸ rfl⟩

@[simp] theorem pieceLocalsP_run (a : Program Y (SPiece P) eY (spieceBits P)) (y : Y) :
    (pieceLocalsP a).run y = pieceLocals (a.run y) := by
  unfold pieceLocalsP pieceLocals
  rcases h : a.run y with ⟨k, e, s, t⟩
  by_cases hk : k = .local
  · subst hk; cases e <;> simp [ifProgram_run, h, SPiece.fields, constant_run]
  · have : pieceKindCode k ≠ pieceKindCode .local := fun h' => hk (pieceKindCode_injective h')
    simp [ifProgram_run, h, SPiece.fields, hk, this, constant_run]

end Fields

/-! ## The constructions round the disc -/

section Layers

variable (CP : Cat.Programs) {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits)
  (sRP sLP : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P)))

/-- A side, or the default side. -/
abbrev spOf (o : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P))) :
    Program Y (SRotSide P) eY (srotSideBits P) := (optionGetD (srotSideBits P) dfltSide).comp o

/-- Whether there is a side. -/
abbrev isSideP (o : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P))) : Program Y Bool eY BB :=
  (optionIsSome (srotSideBits P)).comp o

/-- The colour wires of a side, as a program. -/
def sRotSideColoursP (o : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P))) :
    Program Y (List SItem) eY swBits :=
  ifProgram (isSideP o) (sLetsP CP wsP (colourPairP (Cat := Cat) (sSideP (spOf o)))) (constant _ swBits [])

@[simp] theorem sRotSideColoursP_run (o : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P)))
    (y : Y) : (sRotSideColoursP CP wsP o).run y = sRotSideColours Cat (wsP.run y) (o.run y) := by
  cases h : o.run y <;> simp [sRotSideColoursP, ifProgram_run, h, sRotSideColours, constant_run]

/-- The wire at which a side is applied, as a program. -/
def sSideSrcP (o : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P))) :
    Program Y (List SItem) eY swBits :=
  ifProgram (isSideP o) (pieceSrcP (sInclP (spOf o))) (constant _ swBits [])

@[simp] theorem sSideSrcP_run (o : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P))) (y : Y) :
    (sSideSrcP o).run y = sSideSrc (o.run y) := by
  cases h : o.run y <;> simp [sSideSrcP, ifProgram_run, h, sSideSrc, constant_run]

/-- The wire of the target of a side, as a program. -/
def sSideTgtP (o : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P))) :
    Program Y (List SItem) eY swBits :=
  ifProgram (isSideP o) (pieceTgtP (sAdjP (spOf o))) (constant _ swBits [])

@[simp] theorem sSideTgtP_run (o : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P))) (y : Y) :
    (sSideTgtP o).run y = sSideTgt (o.run y) := by
  cases h : o.run y <;> simp [sSideTgtP, ifProgram_run, h, sSideTgt, constant_run]

variable (tdP : Program Y (TD P) eY (TDB P))

/-- The adjoint of the inclusion of the right side, as a program. -/
def adjRTP : Program Y (TD P) eY (TDB P) :=
  ifProgram (isSideP sRP)
    (localTP (appP (sLetsP CP wsP (colourPairP (Cat := Cat) (sSideP (spOf sRP)))) (sSideTgtP sLP))
      (tensToksP (atomToksP (sAdjP (spOf sRP))) (identToksP (sSideTgtP sLP)))
      (appP (pieceLocalsP (sAdjP (spOf sRP))) (constant _ _ [])) tdP) tdP

theorem adjRTP_run (y : Y) : (adjRTP CP wsP sRP sLP tdP).run y = adjRT Cat (wsP.run y) (sRP.run y) (sLP.run y) (tdP.run y) := by
  unfold adjRTP
  cases h : sRP.run y with
  | none => simp [ifProgram_run, h, adjRT]
  | some sp =>
      simp only [ifProgram_run, Program.comp_run, optionIsSome_run, h, Option.isSome_some, if_true, adjRT]
      refine localTP_run _ _ _ _ y (.tensor (.atom sp.adj) (.ident (sSideTgt (sLP.run y)))) ?_ ?_ |>.trans ?_
      · simp [h, stoks_tensor]
      · simp [h, sTermLocals, pieceLocals, constant_run]
      · simp [h]

/-- The adjoint of the inclusion of the left side, as a program. -/
def adjLTP : Program Y (TD P) eY (TDB P) :=
  ifProgram (isSideP sLP)
    (localTP (appP (sRotSideColoursP CP wsP sRP) (sLetsP CP wsP (colourPairP (Cat := Cat) (sSideP (spOf sLP)))))
      (tensToksP (identToksP (sRotSideColoursP CP wsP sRP)) (atomToksP (sAdjP (spOf sLP))))
      (pieceLocalsP (sAdjP (spOf sLP))) tdP) tdP

theorem adjLTP_run (y : Y) : (adjLTP CP wsP sRP sLP tdP).run y = adjLT Cat (wsP.run y) (sRP.run y) (sLP.run y) (tdP.run y) := by
  unfold adjLTP
  cases h : sLP.run y with
  | none => simp [ifProgram_run, h, adjLT]
  | some sp =>
      simp only [ifProgram_run, Program.comp_run, optionIsSome_run, h, Option.isSome_some, if_true, adjLT]
      refine localTP_run _ _ _ _ y (.tensor (.ident (sRotSideColours Cat (wsP.run y) (sRP.run y))) (.atom sp.adj)) ?_ ?_
        |>.trans ?_
      · simp [h, stoks_tensor]
      · simp [h, sTermLocals, pieceLocals]
      · simp [h]

/-- The inclusion of the left side, as a program. -/
def inclLTP : Program Y (TD P) eY (TDB P) :=
  ifProgram (isSideP sLP)
    (localTP (appP (sRotSideColoursP CP wsP sRP) (pieceSrcP (sInclP (spOf sLP))))
      (tensToksP (identToksP (sRotSideColoursP CP wsP sRP)) (atomToksP (sInclP (spOf sLP))))
      (pieceLocalsP (sInclP (spOf sLP))) tdP) tdP

theorem inclLTP_run (y : Y) : (inclLTP CP wsP sRP sLP tdP).run y = inclLT Cat (wsP.run y) (sRP.run y) (sLP.run y) (tdP.run y) := by
  unfold inclLTP
  cases h : sLP.run y with
  | none => simp [ifProgram_run, h, inclLT]
  | some sp =>
      simp only [ifProgram_run, Program.comp_run, optionIsSome_run, h, Option.isSome_some, if_true, inclLT]
      refine localTP_run _ _ _ _ y (.tensor (.ident (sRotSideColours Cat (wsP.run y) (sRP.run y))) (.atom sp.incl)) ?_ ?_
        |>.trans ?_
      · simp [h, stoks_tensor]
      · simp [h, sTermLocals, pieceLocals]
      · simp [h]

/-- The inclusion of the right side, as a program. -/
def inclRTP : Program Y (TD P) eY (TDB P) :=
  ifProgram (isSideP sRP)
    (localTP (appP (pieceSrcP (sInclP (spOf sRP))) (sSideSrcP sLP))
      (tensToksP (atomToksP (sInclP (spOf sRP))) (identToksP (sSideSrcP sLP)))
      (appP (pieceLocalsP (sInclP (spOf sRP))) (constant _ _ [])) tdP) tdP

theorem inclRTP_run (y : Y) : (inclRTP sRP sLP tdP).run y = inclRT (sRP.run y) (sLP.run y) (tdP.run y) := by
  unfold inclRTP
  cases h : sRP.run y with
  | none => simp [ifProgram_run, h, inclRT]
  | some sp =>
      simp only [ifProgram_run, Program.comp_run, optionIsSome_run, h, Option.isSome_some, if_true, inclRT]
      refine localTP_run _ _ _ _ y (.tensor (.atom sp.incl) (.ident (sSideSrc (sLP.run y)))) ?_ ?_ |>.trans ?_
      · simp [h, stoks_tensor]
      · simp [h, sTermLocals, pieceLocals, constant_run]
      · simp [h]

end Layers

/-! ## The wraps by the ports -/

variable (Cat) in
/-- **The tokens of the wraps by a list of ports**, port by port: the length of the front at the wrap by a port is that
of the disc inside and twice the lengths of the ports from that one inwards. -/
def wrapsToks (ws : WordProgram) (sR sL : Option (SRotSide P)) (D : List (ℕ × Bool)) (f0 : ℕ) : List (DTok P) :=
  (D.mapIdx fun n q => (n, q)).flatMap fun nq =>
    (2, [sRotSideColours Cat ws sR ++ sRotSideColours Cat ws sL, [nq.2]], none, [], f0 + 2 * sWLen Cat ws (D.drop nq.1)) ::
      Term.stoks (sRotChi Cat ws sR sL nq.2)

theorem sWLen_cons (ws : WordProgram) (q : SItem) (w : List SItem) :
    sWLen Cat ws (q :: w) = sWLen Cat ws [q] + sWLen Cat ws w := by
  simp [sWLen, spellW, List.flatMap_cons]

theorem sMapIdx_pair_cons {α : Type} (q : α) (D : List α) :
    ((q :: D).mapIdx fun n q => (n, q)) = (0, q) :: (D.mapIdx fun n q => (n, q)).map fun p => (p.1 + 1, p.2) := by
  simp only [List.mapIdx_cons, List.cons.injEq, true_and]
  apply List.ext_getElem <;> simp

/-- **The wraps by a list of ports**, port by port. -/
theorem wrapsT_eq (ws : WordProgram) (sR sL : Option (SRotSide P)) :
    ∀ (D : List (ℕ × Bool)) (td : TD P),
      wrapsT Cat ws sR sL D td = (wrapsToks Cat ws sR sL D td.2 ++ td.1, td.2 + 2 * sWLen Cat ws D)
  | [], td => by simp [wrapsT, wrapsToks, sWLen, spellW]
  | q :: D, td => by
      have ih := wrapsT_eq ws sR sL D td
      have e : wrapsT Cat ws sR sL (q :: D) td =
          wrapT Cat ws (sRotSideColours Cat ws sR ++ sRotSideColours Cat ws sL) [q] (sRotChi Cat ws sR sL q)
            (wrapsT Cat ws sR sL D td) := rfl
      rw [e, ih]
      simp only [wrapT, wrapsToks, sMapIdx_pair_cons, List.flatMap_cons, List.flatMap_map, List.drop_zero,
        List.drop_succ_cons, sWLen_cons ws q D, List.cons_append, List.append_assoc, Prod.mk.injEq]
      constructor
      · congr 1
        · congr 1; ring_nf
      · ring

section Wraps

variable (CP : Cat.Programs) {Z : Type} {eZ : BitEncoding Z} (wsP : Program Z WordProgram eZ programBits)
  (sRP sLP : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P))) (qP : Program Z (ℕ × Bool) eZ PB)

/-- A colour letter of the side `s`. -/
def sColourLetterP (sP : Program Z Bool eZ BB) (c : Bool) : Program Z Letter eZ PB :=
  ifProgram sP (constant _ PB (Cat.colourLetter true c)) (constant _ PB (Cat.colourLetter false c))

@[simp] theorem sColourLetterP_run (sP : Program Z Bool eZ BB) (c : Bool) (z : Z) :
    (sColourLetterP (Cat := Cat) sP c).run z = Cat.colourLetter (sP.run z) c := by
  cases h : sP.run z <;> simp [sColourLetterP, ifProgram_run, h, constant_run]

/-- The leaf of a letter, as a letter of a symbolic string. -/
def sLetP (aP : Program Z Letter eZ PB) : Program Z SItem eZ sitemBits :=
  (leafAddrP CP wsP aP).fanout (constant _ BB false)

@[simp] theorem sLetP_run (aP : Program Z Letter eZ PB) (z : Z) : (sLetP CP wsP aP).run z = sLet Cat (wsP.run z) (aP.run z) := by
  simp [sLetP, sLet]

/-- The actual compressed expression of a crossing at a fixed side. -/
def coCrossAtP (s : Bool) : Bool → Program Z (CExpr P.R.signature) eZ compressBits
  | false =>
    ofTokensP (crossRightTP CP wsP s false (singleProgram qP))
      (fun z => (Section14Composite.crossPiece Cat (wsP.run z) s [qP.run z]).expr)
      (by intro z; simp [Section14Composite.crossPiece, tokens_crossRight])
  | true =>
    let a := colourPortP CP wsP s false
    let b := idT (colourPortP CP wsP s true)
    let t := crossLeftTP CP wsP s false (singleProgram qP)
    ofTokensP (compT (tensT b (tensT (idT qP) (cupT a)))
      (compT (tensT b (tensT t b)) (tensT (capT a) (tensT (idT qP) b))))
      (fun z => (crossDualPiece Cat (wsP.run z) s [qP.run z]).expr)
      (by intro z; simp [a, b, t, crossDualPiece, crossDualExpr, CExpr.tokens, PlusCatalogue.idPorts,
        tokens_crossLeft])

/-- The compressed expression of the colour crossing, selected by the side of the symbolic port. -/
def coCrossExprP (sP : Program Z Bool eZ BB) (c : Bool) : Program Z (CExpr P.R.signature) eZ compressBits :=
  ifProgram sP (coCrossAtP CP wsP qP true c) (coCrossAtP CP wsP qP false c)

@[simp] theorem coCrossExprP_false (sP : Program Z Bool eZ BB) (z : Z) :
    (coCrossExprP CP wsP qP sP false).run z =
      (Section14Composite.crossPiece Cat (wsP.run z) (sP.run z) [qP.run z]).expr := by
  cases h : sP.run z <;> simp [coCrossExprP, ifProgram_run, h, coCrossAtP]

@[simp] theorem coCrossExprP_true (sP : Program Z Bool eZ BB) (z : Z) :
    (coCrossExprP CP wsP qP sP true).run z =
      (crossDualPiece Cat (wsP.run z) (sP.run z) [qP.run z]).expr := by
  cases h : sP.run z <;> simp [coCrossExprP, ifProgram_run, h, coCrossAtP]

/-- The colour of the side `s` passing the port `q`, symbolically, as a program. -/
def crossPieceP (sP : Program Z Bool eZ BB) (c : Bool) : Program Z (SPiece P) eZ (spieceBits P) :=
  spieceP .crossing ((optionSome compressBits).comp (coCrossExprP CP wsP qP sP c))
    (consP (sLetP CP wsP (sColourLetterP (Cat := Cat) sP c)) (singleProgram qP))
    (appP (singleProgram qP) (singleProgram (sLetP CP wsP (sColourLetterP (Cat := Cat) sP c))))

theorem crossPieceP_false (sP : Program Z Bool eZ BB) (z : Z) :
    (crossPieceP CP wsP qP sP false).run z = sCrossPiece Cat (wsP.run z) (sP.run z) [qP.run z] := by
  simp [crossPieceP, sCrossPiece, sPorts, constant_run, optionSome_run]

theorem crossPieceP_true (sP : Program Z Bool eZ BB) (z : Z) :
    (crossPieceP CP wsP qP sP true).run z = sCrossDualPiece Cat (wsP.run z) (sP.run z) [qP.run z] := by
  simp [crossPieceP, sCrossDualPiece, sPorts, constant_run, optionSome_run]

/-- The crossings of the colour wires of one side with the port `q`, as tokens. -/
def sideChiToksP (o : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P))) :
    Program Z (List (DTok P)) eZ (dtoksBits P) :=
  let sP := sSideP (spOf o)
  ifProgram (isSideP o)
    (compToksP (tensToksP (identToksP (singleProgram (sLetP CP wsP (sColourLetterP (Cat := Cat) sP true))))
        (atomToksP (crossPieceP CP wsP qP sP false)))
      (tensToksP (atomToksP (crossPieceP CP wsP qP sP true))
        (identToksP (singleProgram (sLetP CP wsP (sColourLetterP (Cat := Cat) sP false))))))
    (identToksP (singleProgram qP))

theorem sideChiToksP_run (o : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P))) (z : Z) :
    (sideChiToksP CP wsP qP o).run z = Term.stoks (sSideChi Cat (wsP.run z) (qP.run z) (o.run z)) := by
  unfold sideChiToksP
  cases h : o.run z with
  | none => simp [ifProgram_run, h, sSideChi]
  | some sp =>
      simp [ifProgram_run, h, sSideChi, stoks_comp, stoks_tensor, crossPieceP_false, crossPieceP_true, sLets]

/-- The crossings of a wrap by the port `q`, as tokens. -/
def rotChiToksP : Program Z (List (DTok P)) eZ (dtoksBits P) :=
  compToksP (tensToksP (identToksP (sRotSideColoursP CP wsP sRP)) (sideChiToksP CP wsP qP sLP))
    (tensToksP (sideChiToksP CP wsP qP sRP) (identToksP (sRotSideColoursP CP wsP sLP)))

theorem rotChiToksP_run (z : Z) :
    (rotChiToksP CP wsP sRP sLP qP).run z = Term.stoks (sRotChi Cat (wsP.run z) (sRP.run z) (sLP.run z) (qP.run z)) := by
  simp [rotChiToksP, sRotChi, stoks_comp, stoks_tensor, sideChiToksP_run]

end Wraps

section WrapsProg

variable (CP : Cat.Programs) {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits)
  (plensP : Program Y (List ℕ) eY (listBitEncoding NB))
  (sRP sLP : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P)))
  (DP : Program Y (List (ℕ × Bool)) eY RB) (tdP : Program Y (TD P) eY (TDB P))

/-- The encoding of a port with its number. -/
abbrev NQB : BitEncoding (ℕ × (ℕ × Bool)) := prodBitEncoding NB PB

/-- The tokens of the wrap by one port with its number. -/
def wrapOneP : Program ((ℕ × (ℕ × Bool)) × Y) (List (DTok P)) (prodBitEncoding NQB eY) (dtoksBits P) :=
  let q := (projectSecond NB PB).comp (entProgram (eI := eY) NQB)
  let n := (projectFirst NB PB).comp (entProgram (eI := eY) NQB)
  let f0 := (projectSecond (dtoksBits P) NB).comp (inProgram tdP)
  let rest := sWLenP (inProgram plensP) (dropP n (inProgram DP))
  consP (sdtokP (constant _ NB 2) (consP (appP (sRotSideColoursP CP (inProgram wsP) (inProgram sRP))
        (sRotSideColoursP CP (inProgram wsP) (inProgram sLP))) (singleProgram (singleProgram q)))
      (constant _ _ none) (constant _ _ []) (addP f0 (addP rest rest)))
    (rotChiToksP CP (inProgram wsP) (inProgram sRP) (inProgram sLP) q)

/-- **The wraps by a list of ports**, on tokens with the length of the front, as a program. -/
def wrapsTP : Program Y (TD P) eY (TDB P) :=
  let tot := sWLenP plensP DP
  (appP (flatMapWithProgram (enumProgram DP) (wrapOneP CP wsP plensP sRP sLP DP tdP))
    ((projectFirst (dtoksBits P) NB).comp tdP)).fanout
    (addP ((projectSecond (dtoksBits P) NB).comp tdP) (addP tot tot))

theorem wrapsTP_run (y : Y) (hl : plensP.run y = wordLens (Cat.plusProgram (wsP.run y))) :
    (wrapsTP CP wsP plensP sRP sLP DP tdP).run y = wrapsT Cat (wsP.run y) (sRP.run y) (sLP.run y) (DP.run y) (tdP.run y) := by
  rw [wrapsT_eq]
  simp only [wrapsTP, Program.fanout_run, appP_run, flatMapWithProgram_run, enumProgram_run, addP_run,
    Program.comp_run, projectFirst_run, projectSecond_run, sWLenP_run (wsP.run y) plensP DP y hl, Prod.mk.injEq]
  refine ⟨?_, by ring⟩
  congr 1
  unfold wrapsToks
  apply List.flatMap_congr
  intro nq _
  simp only [wrapOneP, consP_run, sdtokP_run, appP_run, singleProgram_run, constant_run, addP_run, Program.comp_run,
    projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, sRotSideColoursP_run, dropP_run,
    sWLenP_run (wsP.run y) (inProgram plensP) (dropP _ (inProgram DP)) (nq, y) hl, rotChiToksP_run]
  congr 2
  ring

end WrapsProg

section Disc

variable (CP : Cat.Programs) {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits)
  (plensP : Program Y (List ℕ) eY (listBitEncoding NB))
  (sRP sLP : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P)))
  (c1P c2P : Program Y (List Item) eY ItemsB) (tdP : Program Y (TD P) eY (TDB P))

/-- The ports wrapped in a rotation, as a program. -/
def rotPortsP : Program Y (List (ℕ × Bool)) eY RB :=
  let D := dualPortsP (portsP CP wsP c1P)
  ifProgram (isNatProgram (lengthProgram D) 0) (singleProgram ((emptyAddrP CP wsP).fanout (constant _ BB false))) D

@[simp] theorem rotPortsP_run (y : Y) : (rotPortsP CP wsP c1P).run y = rotPorts Cat (wsP.run y) (c1P.run y) := by
  unfold rotPortsP rotPorts
  cases h : dualPorts (Cat.ports (wsP.run y) (c1P.run y)) <;> simp [ifProgram_run, h, constant_run]

/-- The port of the disc inside the pairing, as a program. -/
def rotDPortP : Program Y (List SItem) eY swBits :=
  ifProgram (isSideP sRP) (appP (pieceSrcP (sInclP (spOf sRP))) (sSideSrcP sLP))
    (ifProgram (isSideP sLP) (pieceSrcP (sInclP (spOf sLP))) (constant _ swBits []))

@[simp] theorem rotDPortP_run (y : Y) : (rotDPortP sRP sLP).run y = rotDPort Cat (wsP.run y) (sRP.run y) (sLP.run y) := by
  unfold rotDPortP rotDPort
  cases h : sRP.run y <;> cases h' : sLP.run y <;> simp [ifProgram_run, h, h', sRotSideColours, sSideSrc, constant_run]

/-- **The tokens of the disc of the map of a rotated form**, from the tokens of the disc of the map of the form, as a
program. -/
def rotDiscTP : Program Y (TD P) eY (TDB P) :=
  let Yp := dualPortsP (portsP CP wsP c1P)
  let Rp := appP (portsP CP wsP c2P) (portsP CP wsP c1P)
  pairTP (rotDPortP sRP sLP) (constant _ swBits []) Yp Rp
    (spieceP .pairing (constant _ _ none) (appP Yp (portsP CP wsP c1P)) (constant _ swBits []))
    (sWLenP plensP (constant _ swBits [])) (sWLenP plensP Rp)
    (inclRTP sRP sLP (inclLTP CP wsP sRP sLP (wrapsTP CP wsP plensP sRP sLP (rotPortsP CP wsP c1P)
      (adjLTP CP wsP sRP sLP (adjRTP CP wsP sRP sLP tdP)))))

theorem rotDiscTP_run (y : Y) (hl : plensP.run y = wordLens (Cat.plusProgram (wsP.run y))) :
    (rotDiscTP CP wsP plensP sRP sLP c1P c2P tdP).run y =
      rotDiscT Cat (wsP.run y) (sRP.run y) (sLP.run y) (c1P.run y) (c2P.run y) (tdP.run y) := by
  unfold rotDiscTP rotDiscT
  rw [pairTP_run (wsP.run y) _ _ _ _ _ _ _ _ y (sWLenP_run (wsP.run y) plensP _ y hl) (sWLenP_run (wsP.run y) plensP _ y hl)]
  simp only [rotDPortP_run wsP, inclRTP_run, inclLTP_run, wrapsTP_run CP wsP plensP _ _ _ _ y hl, rotPortsP_run,
    adjLTP_run, adjRTP_run, constant_run, appP_run, dualPortsP_run, portsProgram_run, spieceP_run]
  rw [rotDPortP_run (Cat := Cat) wsP]
  rfl

end Disc

end SymPlGH.Paper.Section14Record
