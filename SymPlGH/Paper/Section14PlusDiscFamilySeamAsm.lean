module

public import SymPlGH.Paper.Section14PlusDiscFamilySeamData
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapAsm

/-!
# The tokens of the disc of the map of a rotated form with the seams, as a program (Lemma 14.36)

Each construction (C1) round one disc puts fixed tokens before the tokens of the disc and the token of its end after
them (`localT_eq`); so a seam puts the tokens of its inclusions and adjoints before and the tokens of their ends after
(`seamTS_eq`), and the wraps with the seams are printed port by port, the tokens of the seam between a port and the next
after those of the wrap by the port and the tokens of the ends of the seams after the disc inside, the innermost first
(`wrapsTS_eq`). As programs: `wrapsTSP`, `rotDiscTSP`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  wordLens flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run dropP dropP_run lengthProgram
  lengthProgram_run revProgram revProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  ltP ltP_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## The tokens in closed form -/

section Closed

variable (Cat) (ws : WordProgram)

/-- The tokens put before the disc by a construction (C1) with the local tensor `l` in its port `p`, the front of the
disc inside of length `f`. -/
def layerPre (p : List SItem) (l : STerm P) (f : ℕ) : List (DTok P) :=
  (1, [p], none, sTermLocals l, f) :: (Term.stoks l ++ [tokBodyDisc])

/-- **The tokens put before the disc by a seam**: the adjoint and the inclusion at the left side, then at the right
side. -/
def seamPreToks (sR sL : Option (SRotSide P)) (s : SSeam P) (f : ℕ) : List (DTok P) :=
  (match s.2 with
    | none => []
    | some sp => layerPre (sRotSideColours Cat ws sR ++ sLets Cat ws (colourPair Cat sp.side))
          (.tensor (.ident (sRotSideColours Cat ws sR)) (.atom sp.adj)) f ++
        layerPre (sRotSideColours Cat ws sR ++ sp.incl.src) (.tensor (.ident (sRotSideColours Cat ws sR)) (.atom sp.incl)) f) ++
  (match s.1 with
    | none => []
    | some sp => layerPre (sLets Cat ws (colourPair Cat sp.side) ++ sRotSideColours Cat ws sL)
          (.tensor (.atom sp.adj) (.ident (sRotSideColours Cat ws sL))) f ++
        layerPre (sp.incl.src ++ sRotSideColours Cat ws sL) (.tensor (.atom sp.incl) (.ident (sRotSideColours Cat ws sL))) f)

/-- **The tokens put after the disc by a seam**: the ends of its constructions. -/
def seamSuf (s : SSeam P) : List (DTok P) :=
  (match s.1 with | none => [] | some _ => [tokBodyNil, tokBodyNil]) ++
    (match s.2 with | none => [] | some _ => [tokBodyNil, tokBodyNil])

/-- The token of the wrap by the port `q`, the front of length `f`. -/
def wrapTok (sR sL : Option (SRotSide P)) (q : ℕ × Bool) (f : ℕ) : DTok P :=
  (2, [sRotSideColours Cat ws sR ++ sRotSideColours Cat ws sL, [q]], none, [], f)

/-- **The tokens before the disc of the wraps with the seams**, port by port. -/
def wrapsPreS (sR sL : Option (SRotSide P)) (ss : List (SSeam P)) (D : List (ℕ × Bool)) (f0 : ℕ) : List (DTok P) :=
  (D.mapIdx fun n q => (n, q)).flatMap fun nq =>
    (wrapTok Cat ws sR sL nq.2 (f0 + 2 * sWLen Cat ws (D.drop nq.1)) :: Term.stoks (sRotChi Cat ws sR sL nq.2)) ++
      (if nq.1 + 1 < D.length then seamPreToks Cat ws sR sL (ss.getD nq.1 (none, none))
        (f0 + 2 * sWLen Cat ws (D.drop (nq.1 + 1))) else [])

/-- **The tokens after the disc of the wraps with the seams**, the innermost seam first. -/
def wrapsSufS (ss : List (SSeam P)) (D : List (ℕ × Bool)) : List (DTok P) :=
  (D.mapIdx fun n q => (n, q)).reverse.flatMap fun nq =>
    if nq.1 + 1 < D.length then seamSuf (ss.getD nq.1 (none, none)) else []

variable {Cat ws}

theorem localT_eq (p : List SItem) (l : STerm P) (td : TD P) :
    localT p l td = (layerPre p l td.2 ++ td.1 ++ [tokBodyNil], td.2) := by
  simp [localT, layerPre]

theorem seamTS_eq (sR sL : Option (SRotSide P)) (s : SSeam P) (td : TD P) :
    seamTS Cat ws sR sL s td = (seamPreToks Cat ws sR sL s td.2 ++ td.1 ++ seamSuf s, td.2) := by
  obtain ⟨s1, s2⟩ := s
  cases s1 <;> cases s2 <;>
    simp [seamTS, adjLT, inclLT, seamAdjRT, seamInclRT, localT_eq, seamPreToks, seamSuf, List.append_assoc]

theorem getD_tail_seam (ss : List (SSeam P)) (n : ℕ) : ss.tail.getD n (none, none) = ss.getD (n + 1) (none, none) := by
  cases ss <;> simp

theorem headD_seam (ss : List (SSeam P)) : ss.headD (none, none) = ss.getD 0 (none, none) := by
  cases ss <;> simp

theorem wrapsPreS_cons (sR sL : Option (SRotSide P)) (ss : List (SSeam P)) (q q' : ℕ × Bool) (rest : List (ℕ × Bool))
    (f0 : ℕ) :
    wrapsPreS Cat ws sR sL ss (q :: q' :: rest) f0 =
      (wrapTok Cat ws sR sL q (f0 + 2 * sWLen Cat ws (q :: q' :: rest)) :: Term.stoks (sRotChi Cat ws sR sL q)) ++
        seamPreToks Cat ws sR sL (ss.getD 0 (none, none)) (f0 + 2 * sWLen Cat ws (q' :: rest)) ++
        wrapsPreS Cat ws sR sL ss.tail (q' :: rest) f0 := by
  unfold wrapsPreS
  rw [sMapIdx_pair_cons, List.flatMap_cons, List.flatMap_map]
  simp only [List.drop_zero, List.length_cons, Nat.zero_add, show 1 < rest.length + 1 + 1 by omega, ite_true,
    List.drop_succ_cons, getD_tail_seam, List.append_assoc]
  congr 2
  apply List.flatMap_congr
  intro nq _
  simp only [Nat.add_lt_add_iff_right]

theorem wrapsSufS_cons (ss : List (SSeam P)) (q q' : ℕ × Bool) (rest : List (ℕ × Bool)) :
    wrapsSufS ss (q :: q' :: rest) = wrapsSufS ss.tail (q' :: rest) ++ seamSuf (ss.getD 0 (none, none)) := by
  unfold wrapsSufS
  rw [sMapIdx_pair_cons, List.reverse_cons, List.flatMap_append, ← List.map_reverse, List.flatMap_map]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, Nat.zero_add,
    show 1 < rest.length + 1 + 1 by omega, ite_true, getD_tail_seam]
  congr 1
  apply List.flatMap_congr
  intro nq _
  simp only [Nat.add_lt_add_iff_right]

/-- **The wraps with the seams, port by port.** -/
theorem wrapsTS_eq (sR sL : Option (SRotSide P)) :
    ∀ (ss : List (SSeam P)) (D : List (ℕ × Bool)) (td : TD P),
      wrapsTS Cat ws sR sL ss D td =
        (wrapsPreS Cat ws sR sL ss D td.2 ++ td.1 ++ wrapsSufS ss D, td.2 + 2 * sWLen Cat ws D)
  | _, [], td => by simp [wrapsTS, wrapsPreS, wrapsSufS, sWLen, spellW]
  | _, [q], td => by
      simp only [wrapsTS, wrapOneT, wrapT, wrapsPreS, wrapsSufS, List.mapIdx_cons, List.mapIdx_nil,
        List.flatMap_cons, List.flatMap_nil, List.length_singleton, Nat.zero_add, Nat.lt_irrefl, ite_false,
        List.append_nil, List.reverse_singleton, List.drop_zero, wrapTok, Prod.mk.injEq]
      constructor
      · simp only [List.cons_append]; congr 2; ring
      · ring
  | ss, q :: q' :: rest, td => by
      have ih := wrapsTS_eq sR sL ss.tail (q' :: rest) td
      have e : wrapsTS Cat ws sR sL ss (q :: q' :: rest) td = wrapOneT Cat ws sR sL q
          (seamTS Cat ws sR sL (ss.headD (none, none)) (wrapsTS Cat ws sR sL ss.tail (q' :: rest) td)) := rfl
      rw [e, ih, seamTS_eq, wrapsPreS_cons, wrapsSufS_cons, headD_seam]
      simp only [wrapOneT, wrapT, wrapTok, sWLen_cons ws q (q' :: rest), List.cons_append, List.append_assoc,
        Prod.mk.injEq]
      constructor
      · congr 2; ring
      · ring

end Closed

/-! ## The programs -/

section Prog

variable (CP : Cat.Programs) {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits)
  (plensP : Program Y (List ℕ) eY (listBitEncoding NB))
  (sRP sLP : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P)))

/-- The encoding of a seam. -/
abbrev SSeamB (P : PlusData) : BitEncoding (SSeam P) :=
  prodBitEncoding (optionBitEncoding (srotSideBits P)) (optionBitEncoding (srotSideBits P))

/-- The tokens before the disc of a construction (C1), as a program. -/
def layerPreP {Z : Type} {eZ : BitEncoding Z} (pP : Program Z (List SItem) eZ swBits)
    (lP : Program Z (List (DTok P)) eZ (dtoksBits P)) (locP : Program Z (List (CExpr P.R.signature)) eZ (listBitEncoding compressBits))
    (fP : Program Z ℕ eZ NB) : Program Z (List (DTok P)) eZ (dtoksBits P) :=
  consP (sdtokP (constant eZ NB 1) (singleProgram pP) (constant eZ _ none) locP fP)
    (appP lP (singleProgram (constant eZ (dtokBits P) tokBodyDisc)))

theorem layerPreP_run {Z : Type} {eZ : BitEncoding Z} (pP : Program Z (List SItem) eZ swBits)
    (lP : Program Z (List (DTok P)) eZ (dtoksBits P)) (locP : Program Z (List (CExpr P.R.signature)) eZ (listBitEncoding compressBits))
    (fP : Program Z ℕ eZ NB) (z : Z) (l : STerm P) (hl : lP.run z = Term.stoks l) (hloc : locP.run z = sTermLocals l) :
    (layerPreP pP lP locP fP).run z = layerPre (pP.run z) l (fP.run z) := by
  simp [layerPreP, layerPre, hl, hloc, constant_run]

section Seam

variable {Z : Type} {eZ : BitEncoding Z} (wsZ : Program Z WordProgram eZ programBits)
  (rZ lZ : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P)))
  (sZ : Program Z (SSeam P) eZ (SSeamB P)) (fZ : Program Z ℕ eZ NB)

/-- The left side of a seam. -/
abbrev seamLP : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P)) := (projectSecond _ _).comp sZ
/-- The right side of a seam. -/
abbrev seamRP : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P)) := (projectFirst _ _).comp sZ

/-- **The tokens before the disc of a seam**, as a program. -/
def seamPreTokP : Program Z (List (DTok P)) eZ (dtoksBits P) :=
  let sl := seamLP sZ
  let sr := seamRP sZ
  appP
    (ifProgram (isSideP sl)
      (appP
        (layerPreP (appP (sRotSideColoursP CP wsZ rZ) (sLetsP CP wsZ (colourPairP (Cat := Cat) (sSideP (spOf sl)))))
          (tensToksP (identToksP (sRotSideColoursP CP wsZ rZ)) (atomToksP (sAdjP (spOf sl))))
          (pieceLocalsP (sAdjP (spOf sl))) fZ)
        (layerPreP (appP (sRotSideColoursP CP wsZ rZ) (pieceSrcP (sInclP (spOf sl))))
          (tensToksP (identToksP (sRotSideColoursP CP wsZ rZ)) (atomToksP (sInclP (spOf sl))))
          (pieceLocalsP (sInclP (spOf sl))) fZ))
      (constant _ _ []))
    (ifProgram (isSideP sr)
      (appP
        (layerPreP (appP (sLetsP CP wsZ (colourPairP (Cat := Cat) (sSideP (spOf sr)))) (sRotSideColoursP CP wsZ lZ))
          (tensToksP (atomToksP (sAdjP (spOf sr))) (identToksP (sRotSideColoursP CP wsZ lZ)))
          (appP (pieceLocalsP (sAdjP (spOf sr))) (constant _ _ [])) fZ)
        (layerPreP (appP (pieceSrcP (sInclP (spOf sr))) (sRotSideColoursP CP wsZ lZ))
          (tensToksP (atomToksP (sInclP (spOf sr))) (identToksP (sRotSideColoursP CP wsZ lZ)))
          (appP (pieceLocalsP (sInclP (spOf sr))) (constant _ _ [])) fZ))
      (constant _ _ []))

theorem seamPreTokP_run (z : Z) :
    (seamPreTokP CP wsZ rZ lZ sZ fZ).run z = seamPreToks Cat (wsZ.run z) (rZ.run z) (lZ.run z) (sZ.run z) (fZ.run z) := by
  unfold seamPreTokP seamPreToks
  rcases h : sZ.run z with ⟨s1, s2⟩
  have h1 : (seamRP sZ).run z = s1 := by simp [h]
  have h2 : (seamLP sZ).run z = s2 := by simp [h]
  rw [appP_run]
  congr 1
  · cases s2 with
    | none => simp [ifProgram_run, h, constant_run]
    | some sp =>
        simp only [ifProgram_run, Program.comp_run, optionIsSome_run, h, seamLP, seamRP, projectFirst_run, projectSecond_run, Option.isSome_some, ite_true, appP_run]
        rw [layerPreP_run _ _ _ _ z (.tensor (.ident (sRotSideColours Cat (wsZ.run z) (rZ.run z))) (.atom sp.adj))
            (by simp [h, stoks_tensor]) (by simp [h, sTermLocals, pieceLocals]),
          layerPreP_run _ _ _ _ z (.tensor (.ident (sRotSideColours Cat (wsZ.run z) (rZ.run z))) (.atom sp.incl))
            (by simp [h, stoks_tensor]) (by simp [h, sTermLocals, pieceLocals])]
        simp [h]
  · cases s1 with
    | none => simp [ifProgram_run, h, constant_run]
    | some sp =>
        simp only [ifProgram_run, Program.comp_run, optionIsSome_run, h, seamLP, seamRP, projectFirst_run, projectSecond_run, Option.isSome_some, ite_true, appP_run]
        rw [layerPreP_run _ _ _ _ z (.tensor (.atom sp.adj) (.ident (sRotSideColours Cat (wsZ.run z) (lZ.run z))))
            (by simp [h, stoks_tensor]) (by simp [h, sTermLocals, pieceLocals, constant_run]),
          layerPreP_run _ _ _ _ z (.tensor (.atom sp.incl) (.ident (sRotSideColours Cat (wsZ.run z) (lZ.run z))))
            (by simp [h, stoks_tensor]) (by simp [h, sTermLocals, pieceLocals, constant_run])]
        simp [h]

/-- **The tokens after the disc of a seam**, as a program. -/
def seamSufP : Program Z (List (DTok P)) eZ (dtoksBits P) :=
  let two := consP (constant eZ (dtokBits P) tokBodyNil) (singleProgram (constant eZ (dtokBits P) tokBodyNil))
  appP (ifProgram (isSideP (seamRP sZ)) two (constant _ _ [])) (ifProgram (isSideP (seamLP sZ)) two (constant _ _ []))

theorem seamSufP_run (z : Z) : (seamSufP sZ).run z = seamSuf (sZ.run z) := by
  unfold seamSufP seamSuf
  rcases h : sZ.run z with ⟨s1, s2⟩
  cases s1 <;> cases s2 <;> simp [ifProgram_run, h, constant_run]

end Seam

variable (ssP : Program Y (List (SSeam P)) eY (listBitEncoding (SSeamB P))) (DP : Program Y (List (ℕ × Bool)) eY RB)
  (tdP : Program Y (TD P) eY (TDB P))

/-- The seam after the port numbered `n`. -/
abbrev seamAtNP : Program ((ℕ × (ℕ × Bool)) × Y) (SSeam P) (prodBitEncoding NQB eY) (SSeamB P) :=
  getDP ((projectFirst NB PB).comp (entProgram (eI := eY) NQB)) (inProgram ssP) (none, none)

/-- Whether there is a port after the port numbered `n`. -/
abbrev hasNextP : Program ((ℕ × (ℕ × Bool)) × Y) Bool (prodBitEncoding NQB eY) BB :=
  ltP (addP ((projectFirst NB PB).comp (entProgram (eI := eY) NQB)) (natProgram 1)) (lengthProgram (inProgram DP))

/-- The tokens before the disc of the wrap by one port with its number, and of the seam after it. -/
def wrapOneSP : Program ((ℕ × (ℕ × Bool)) × Y) (List (DTok P)) (prodBitEncoding NQB eY) (dtoksBits P) :=
  let n := (projectFirst NB PB).comp (entProgram (eI := eY) NQB)
  let f0 := (projectSecond (dtoksBits P) NB).comp (inProgram tdP)
  let rest := sWLenP (inProgram plensP) (dropP n (inProgram DP))
  let rest1 := sWLenP (inProgram plensP) (dropP (addP n (natProgram 1)) (inProgram DP))
  appP (wrapOneP CP wsP plensP sRP sLP DP tdP)
    (ifProgram (hasNextP DP)
      (seamPreTokP CP (inProgram wsP) (inProgram sRP) (inProgram sLP) (seamAtNP ssP) (addP f0 (addP rest1 rest1)))
      (constant _ _ []))

/-- The tokens after the disc of the seam after one port with its number. -/
def sufOneSP : Program ((ℕ × (ℕ × Bool)) × Y) (List (DTok P)) (prodBitEncoding NQB eY) (dtoksBits P) :=
  ifProgram (hasNextP DP) (seamSufP (seamAtNP ssP)) (constant _ _ [])

/-- **The wraps by a list of ports with the seams between them**, on tokens with the length of the front, as a
program. -/
def wrapsTSP : Program Y (TD P) eY (TDB P) :=
  let tot := sWLenP plensP DP
  (appP (appP (flatMapWithProgram (enumProgram DP) (wrapOneSP CP wsP plensP sRP sLP ssP DP tdP))
      ((projectFirst (dtoksBits P) NB).comp tdP))
    (flatMapWithProgram (revProgram (enumProgram DP)) (sufOneSP ssP DP))).fanout
    (addP ((projectSecond (dtoksBits P) NB).comp tdP) (addP tot tot))

theorem wrapsTSP_run (y : Y) (hl : plensP.run y = wordLens (Cat.plusProgram (wsP.run y))) :
    (wrapsTSP CP wsP plensP sRP sLP ssP DP tdP).run y =
      wrapsTS Cat (wsP.run y) (sRP.run y) (sLP.run y) (ssP.run y) (DP.run y) (tdP.run y) := by
  rw [wrapsTS_eq]
  simp only [wrapsTSP, Program.fanout_run, appP_run, flatMapWithProgram_run, enumProgram_run, revProgram_run,
    addP_run, Program.comp_run, projectFirst_run, projectSecond_run, sWLenP_run (wsP.run y) plensP DP y hl,
    Prod.mk.injEq]
  refine ⟨?_, by ring⟩
  congr 1
  · congr 1
    unfold wrapsPreS
    apply List.flatMap_congr
    intro nq _
    simp only [wrapOneSP, appP_run, ifProgram_run, ltP_run, addP_run, lengthProgram_run, Program.comp_run,
      projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, natProgram_run, constant_run, getDP_run,
      decide_eq_true_eq]
    congr 1
    · simp only [wrapOneP, consP_run, sdtokP_run, appP_run, singleProgram_run, constant_run, addP_run,
        Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, sRotSideColoursP_run,
        dropP_run, sWLenP_run (wsP.run y) (inProgram plensP) (dropP _ (inProgram DP)) (nq, y) hl, rotChiToksP_run,
        wrapTok]
      congr 2
      ring
    · split_ifs
      · rw [seamPreTokP_run]
        simp only [addP_run, Program.comp_run, projectSecond_run, inProgram_run, getDP_run, entProgram_run,
          projectFirst_run, natProgram_run,
          sWLenP_run (wsP.run y) (inProgram plensP) (dropP _ (inProgram DP)) (nq, y) hl, dropP_run]
        congr 1
        ring
      · rfl
  · unfold wrapsSufS
    apply List.flatMap_congr
    intro nq _
    simp only [sufOneSP, ifProgram_run, ltP_run, addP_run, lengthProgram_run, Program.comp_run, projectFirst_run,
      entProgram_run, inProgram_run, natProgram_run, constant_run, decide_eq_true_eq]
    split_ifs
    · rw [seamSufP_run]; simp [getDP_run]
    · rfl

variable (c1P c2P : Program Y (List Item) eY ItemsB)

/-- **The tokens of the disc of the map of a rotated form with the seams**, from the tokens of the disc of the map of
the form, as a program. -/
def rotDiscTSP : Program Y (TD P) eY (TDB P) :=
  let Yp := dualPortsP (portsP CP wsP c1P)
  let Rp := appP (portsP CP wsP c2P) (portsP CP wsP c1P)
  pairTP (rotDPortP sRP sLP) (constant _ swBits []) Yp Rp
    (spieceP .pairing (constant _ _ none) (appP Yp (portsP CP wsP c1P)) (constant _ swBits []))
    (sWLenP plensP (constant _ swBits [])) (sWLenP plensP Rp)
    (inclRTP sRP sLP (inclLTP CP wsP sRP sLP (wrapsTSP CP wsP plensP sRP sLP ssP (rotPortsP CP wsP c1P)
      (adjLTP CP wsP sRP sLP (adjRTP CP wsP sRP sLP tdP)))))

theorem rotDiscTSP_run (y : Y) (hl : plensP.run y = wordLens (Cat.plusProgram (wsP.run y))) :
    (rotDiscTSP CP wsP plensP sRP sLP ssP tdP c1P c2P).run y =
      rotDiscTS Cat (wsP.run y) (sRP.run y) (sLP.run y) (ssP.run y) (c1P.run y) (c2P.run y) (tdP.run y) := by
  unfold rotDiscTSP rotDiscTS
  rw [pairTP_run (wsP.run y) _ _ _ _ _ _ _ _ y (sWLenP_run (wsP.run y) plensP _ y hl) (sWLenP_run (wsP.run y) plensP _ y hl)]
  simp only [rotDPortP_run wsP, inclRTP_run, inclLTP_run, wrapsTSP_run CP wsP plensP _ _ _ _ _ y hl, rotPortsP_run,
    adjLTP_run, adjRTP_run, constant_run, appP_run, dualPortsP_run, portsProgram_run, spieceP_run]
  rw [rotDPortP_run (Cat := Cat) wsP]
  rfl

end Prog

end SymPlGH.Paper.Section14Record
