module

public import SymPlGH.Even.Direct.TD.TDOracleMergeP
public import SymPlGH.Even.Direct.RailIndices
public import SymPlGH.Even.Direct.Cut.CutOriginsP
public import SymPlGH.Even.Direct.Cut.CutBuildTrans
public import SymPlGH.Even.Direct.TrackElimMoves
public import SymPlGH.Even.Direct.PieceBlocksProgram
public import SymPlGH.Even.Direct.Leaf.LeafBorn

/-!
# The merged values of the keys as one program

Lemmas 14.34, 14.36 and 14.37, at the typed datum of Lemmas 14.24 and 14.37.
A pure piece is one program (`pieceBlocksPW`); so a key and the table of all keys are programs of maps and prefix sums
(`piecePW`, `keyPW`, `mergedToksProgram`), their values those of the merged table where every piece is pure (`keyPW_run`,
`mergedToksProgram_run`). Whether every piece of the table is pure is a program too (`piecePureProgram`, `allPureP`), and the
merged table with its members as addresses of the extended words, guarded by it, is one program (`mergedTurnsProgram`,
`mergedTurnsP_run`): the merged table where every piece is pure, the empty table otherwise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run lensOf lensProgram lensProgram_run prefOffProgram
  prefOffProgram_run)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  enumProgram enumProgram_run takeP takeP_run flattenProgram flattenProgram_run lookupDP lookupDP_run map_mapIdx_eq)
open SymPlGH.Record.Direct.CutGraph (keyPieceCode keyPieceBits kPCB pieceCodeProgram pieceCodeProgram_run fstK fstK_run sndK
  sndK_run dualNodeP dualNodeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok decoTokBits decoSelBits selWordBits gwBits getDP getDP_run isNatProgram
  isNatProgram_run singleProgram singleProgram_run notP notP_run ltP ltP_run addP addP_run appP appP_run andBP andBP_run)

/-! ## A piece as a program -/

section Piece

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

variable (R₀) in
/-- **The tokens and the appended words of a piece**, as a program: the explicit word of a literal piece, the one
block of a pure stretch otherwise (`pieceBlocksPW`). -/
abbrev piecePW : Program (PieceIn R₀) (List (DecoTok R₀ ℕ) × List GroupWordNode) (pieceInB R₀)
    (prodBitEncoding (decoTokListB R₀) gwlB) :=
  pieceBlocksPW R₀

/-- **The program gives the tokens of the term of a pure piece and the words it appends.** -/
theorem piecePW_run (rail : Letter → Bool) (hrail : ∀ a, rail (dualLetter a) = rail a) (P : DecoProgram)
    (ws₀ : List GroupWordNode) (τ : DecoSel R₀ ℕ) (q : KeyPiece R₀) (N : ℕ) (hq : PiecePure P rail q) :
    (piecePW R₀).run (((P, lensOf P, ws₀), ((railLabelled rail P, railLabelled (fun l => !rail l) P), partToks τ)),
      (q, N)) = ((pieceTermV P ws₀ rail τ q N).1.tokens, (pieceTermV P ws₀ rail τ q N).2) :=
  pieceBlocksPW_run rail hrail P ws₀ τ q N hq

end Piece

/-! ## A key as a program -/

section Key

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- Folding disjunction over a mapped list from `acc` is `acc` or `any`. -/
theorem foldl_or_map {α : Type} (f : α → Bool) : ∀ (l : List α) (acc : Bool),
    (l.map f).foldl (fun a v => a || v) acc = (acc || l.any f)
  | [], acc => by simp
  | a :: l, acc => by
      rw [List.map_cons, List.foldl_cons, foldl_or_map f l, List.any_cons, Bool.or_assoc]

variable (R₀) in
/-- The context of the keys: the program, its lengths, the shared words, the two labelled programs, the compact
values and the pieces of the table. -/
abbrev KeyCtx := ((DecoProgram × List ℕ × List GroupWordNode) × (DecoProgram × DecoProgram)) ×
  (List (ℕ × DecoSel R₀ ℕ) × List (ℕ × List (KeyPiece R₀)))

variable (R₀) in
/-- The encoding of the context of the keys. -/
abbrev keyCtxB : BitEncoding (KeyCtx R₀) := prodBitEncoding (prodBitEncoding (prodBitEncoding decoProgramBits
  (prodBitEncoding LNB gwlB)) (prodBitEncoding decoProgramBits decoProgramBits))
  (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB)))
    (listBitEncoding (prodBitEncoding NB (listBitEncoding (keyPieceBits R₀)))))

variable (R₀) in
/-- The input of a key: the context, the key and the number of words before its appended words. -/
abbrev KeyIn := KeyCtx R₀ × (ℕ × ℕ)

variable (R₀) in
/-- The encoding of the input of a key. -/
abbrev keyInB : BitEncoding (KeyIn R₀) := prodBitEncoding (keyCtxB R₀) (prodBitEncoding NB NB)

/-- The fields of the input of a key. -/
def kiBase : Program (KeyIn R₀) (DecoProgram × List ℕ × List GroupWordNode) (keyInB R₀)
    (prodBitEncoding decoProgramBits (prodBitEncoding LNB gwlB)) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst (keyCtxB R₀) _))
/-- The program reading the group word program of a key input. -/
def kiWs0 : Program (KeyIn R₀) (List GroupWordNode) (keyInB R₀) gwlB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp kiBase)
/-- The program reading the two labelled programs of a key input. -/
def kiLab : Program (KeyIn R₀) (DecoProgram × DecoProgram) (keyInB R₀)
    (prodBitEncoding decoProgramBits decoProgramBits) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst (keyCtxB R₀) _))
/-- The program reading the turns of a key input. -/
def kiTurns : Program (KeyIn R₀) (List (ℕ × DecoSel R₀ ℕ)) (keyInB R₀)
    (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst (keyCtxB R₀) _))
/-- The program reading the origins of a key input. -/
def kiOrigs : Program (KeyIn R₀) (List (ℕ × List (KeyPiece R₀))) (keyInB R₀)
    (listBitEncoding (prodBitEncoding NB (listBitEncoding (keyPieceBits R₀)))) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst (keyCtxB R₀) _))
/-- The program reading the offset of a key input. -/
def kiOff : Program (KeyIn R₀) ℕ (keyInB R₀) NB := (projectFirst _ _).comp (projectSecond (keyCtxB R₀) _)
/-- The program reading the word count of a key input. -/
def kiN : Program (KeyIn R₀) ℕ (keyInB R₀) NB := (projectSecond _ _).comp (projectSecond (keyCtxB R₀) _)

/-- Running the program `kiBase` on `z` returns `z.1.1.1`. -/
@[simp] theorem kiBase_run (z : KeyIn R₀) : kiBase.run z = z.1.1.1 := rfl
/-- Running the program `kiWs0` on `z` returns `z.1.1.1.2.2`. -/
@[simp] theorem kiWs0_run (z : KeyIn R₀) : kiWs0.run z = z.1.1.1.2.2 := rfl
/-- Running the program `kiLab` on `z` returns `z.1.1.2`. -/
@[simp] theorem kiLab_run (z : KeyIn R₀) : kiLab.run z = z.1.1.2 := rfl
/-- Running the program `kiTurns` on `z` returns `z.1.2.1`. -/
@[simp] theorem kiTurns_run (z : KeyIn R₀) : kiTurns.run z = z.1.2.1 := rfl
/-- Running the program `kiOrigs` on `z` returns `z.1.2.2`. -/
@[simp] theorem kiOrigs_run (z : KeyIn R₀) : kiOrigs.run z = z.1.2.2 := rfl
/-- Running the program `kiOff` on `z` returns `z.2.1`. -/
@[simp] theorem kiOff_run (z : KeyIn R₀) : kiOff.run z = z.2.1 := rfl
/-- Running the program `kiN` on `z` returns `z.2.2`. -/
@[simp] theorem kiN_run (z : KeyIn R₀) : kiN.run z = z.2.2 := rfl

/-- The tokens of a term with members as addresses, read off its encoding. -/
def selToksW : Program (DecoSel R₀ ℕ) (List (DecoTok R₀ ℕ)) (decoSelBits NB) (decoTokListB R₀) :=
  Program.ofEncodedWord _ (encodeAsBits (decoSelBits (R := R₀) NB)) DecoSel.tokens fun _ => rfl

/-- Running the program `selToksW` on `σ` returns `σ.tokens`. -/
@[simp] theorem selToksW_run (σ : DecoSel R₀ ℕ) : selToksW.run σ = σ.tokens := rfl

/-- Whether a token is a part, not a concatenation. -/
def tokPartProgram : Program (DecoTok R₀ ℕ) Bool (decoTokBits NB) BB := notP (isNatProgram (tokTagOfProgram (Program.identity _)) 2)

/-- The part test of a token tests that its tag is not two. -/
theorem tokPartProgram_run : (tokPartProgram (R₀ := R₀)).run = fun t => !decide (t.1 = 2) :=
  funext fun t => by
    simp only [tokPartProgram, notP_run, isNatProgram_run, tokTagOfProgram_run, Program.identity_run]
    rfl

/-- The compact value of the key. -/
def kiTau : Program (KeyIn R₀) (DecoSel R₀ ℕ) (keyInB R₀) (decoSelBits NB) :=
  lookupDP kiOff kiTurns (constant _ _ (.lit []))

/-- The pieces of the key. -/
def kiPieces : Program (KeyIn R₀) (List (KeyPiece R₀)) (keyInB R₀) (listBitEncoding (keyPieceBits R₀)) :=
  lookupDP kiOff kiOrigs (constant _ _ [])

/-- Running the program `kiTau` on `z` returns `(z.1.2.1.lookup z.2.1).getD (.lit [])`. -/
@[simp] theorem kiTau_run (z : KeyIn R₀) : kiTau.run z = (z.1.2.1.lookup z.2.1).getD (.lit []) := by
  simp [kiTau]

/-- Running the program `kiPieces` on `z` returns `(z.1.2.2.lookup z.2.1).getD []`. -/
@[simp] theorem kiPieces_run (z : KeyIn R₀) : kiPieces.run z = (z.1.2.2.lookup z.2.1).getD [] := by
  simp [kiPieces]

/-- The context of the pieces of the key. -/
def kiPCtx : Program (KeyIn R₀) (PieceCtx R₀) (keyInB R₀) (pieceCtxB R₀) :=
  kiBase.fanout (kiLab.fanout ((filterFramedList tokPartProgram).comp (selToksW.comp kiTau)))

/-- Running the program `kiPCtx` on `z` returns `(z.1.1.1, (z.1.1.2, partToks ((z.1.2.1.lookup
z.2.1).getD (.lit []))))`. -/
@[simp] theorem kiPCtx_run (z : KeyIn R₀) :
    kiPCtx.run z = (z.1.1.1, (z.1.1.2, partToks ((z.1.2.1.lookup z.2.1).getD (.lit [])))) := by
  simp only [kiPCtx, Program.fanout_run, Program.comp_run, kiBase_run, kiLab_run, filterFramedList_run,
    tokPartProgram_run, selToksW_run, kiTau_run, partToks]

/-- The numbers of words appended by the pieces of the key. -/
def kiCounts : Program (KeyIn R₀) (List ℕ) (keyInB R₀) (listBitEncoding NB) :=
  mapWithProgram kiPieces (lengthProgram ((projectSecond _ _).comp ((piecePW R₀).comp ((inProgram kiPCtx).fanout
    ((entProgram _).fanout (natProgram 0))))))

/-- Whether the pieces of the key carry a rail. -/
def kiRails : Program (KeyIn R₀) (List Bool) (keyInB R₀) (listBitEncoding BB) :=
  mapWithProgram kiPieces (pieceRailProgram.comp ((inProgram kiPCtx).fanout ((entProgram _).fanout (natProgram 0))))

/-- The tokens and the appended words of the pieces of the key, each at its own place. -/
def kiOuts : Program (KeyIn R₀) (List (List (DecoTok R₀ ℕ) × List GroupWordNode)) (keyInB R₀)
    (listBitEncoding (prodBitEncoding (decoTokListB R₀) gwlB)) :=
  mapWithProgram (enumProgram kiPieces) ((piecePW R₀).comp ((inProgram kiPCtx).fanout (((projectSecond NB _).comp (entProgram _)).fanout
    (addP (inProgram kiN) (naturalListSum.comp (takeP ((projectFirst NB _).comp (entProgram _)) (inProgram kiCounts)))))))

/-- A token of the compact value with its member guarded. -/
def kiGuardTokProgram : Program (DecoTok R₀ ℕ × KeyIn R₀) (DecoTok R₀ ℕ) (prodBitEncoding (decoTokBits NB) (keyInB R₀))
    (decoTokBits NB) :=
  let t : Program _ (DecoTok R₀ ℕ) (prodBitEncoding (decoTokBits NB) (keyInB R₀)) (decoTokBits NB) := entProgram _
  (tokTagOfProgram t).fanout ((tokSelOfProgram t).fanout ((tokNodeOfProgram t).fanout ((ifProgram (EvenProg.orBP (isNatProgram (tokTagOfProgram t) 1)
    (isNatProgram (tokTagOfProgram t) 3)) (ifProgram (ltP (tokMemOfProgram t) (lengthProgram (inProgram kiWs0))) (tokMemOfProgram t) (natProgram 0)) (natProgram 0)).fanout
      (tokObOfProgram t))))

/-- A token of a compact value with its member guarded. -/
theorem mapTok_guardAddr (ws₀ : List GroupWordNode) (t : DecoTok R₀ ℕ) :
    DecoSel.mapTok (guardAddr ws₀) t =
      (t.1, t.2.1, t.2.2.1, if t.1 = 1 ∨ t.1 = 3 then guardAddr ws₀ t.2.2.2.1 else 0, t.2.2.2.2) := rfl

/-- Two indexed maps agreeing at every member of the list. -/
theorem mapIdx_congr_mem {α β : Type} {l : List α} {f g : ℕ → α → β} (h : ∀ j q, q ∈ l → f j q = g j q) :
    l.mapIdx f = l.mapIdx g :=
  List.ext_getElem (by simp) fun j _ _ => by
    simp only [List.getElem_mapIdx]
    exact h j _ (List.getElem_mem _)

variable (R₀) in
/-- **The tokens and the appended words of the value of a key with its rails put back**, as a program: the pieces at
their places when one carries a rail, the compact value with its members guarded otherwise. -/
def keyPW : Program (KeyIn R₀) (List (DecoTok R₀ ℕ) × List GroupWordNode) (keyInB R₀)
    (prodBitEncoding (decoTokListB R₀) gwlB) :=
  let anyR : Program (KeyIn R₀) Bool (keyInB R₀) BB := anyBoolFramedListProgram.comp kiRails
  let railToks := appP (appP (flattenProgram ((mapFramedList (projectFirst (decoTokListB R₀) gwlB)).comp kiOuts))
    (constant _ (decoTokListB R₀) [nilTokW]))
    ((mapFramedList (constant (keyPieceBits R₀) (decoTokBits NB) catTokW)).comp kiPieces)
  (ifProgram anyR railToks (mapWithProgram (selToksW.comp kiTau) kiGuardTokProgram)).fanout
    (ifProgram anyR (flattenProgram ((mapFramedList (projectSecond (decoTokListB R₀) gwlB)).comp kiOuts)) (constant _ gwlB []))

/-- **The program gives the tokens of the value of a key with its rails put back and the words it appends.** -/
theorem keyPW_run (rail : Letter → Bool) (hrail : ∀ a, rail (dualLetter a) = rail a) (P : DecoProgram)
    (ws₀ : List GroupWordNode) (z : KeyIn R₀) (hP : z.1.1.1 = (P, lensOf P, ws₀))
    (hL : z.1.1.2 = (railLabelled rail P, railLabelled (fun l => !rail l) P))
    (hq : ∀ q ∈ (z.1.2.2.lookup z.2.1).getD [], PiecePure P rail q) :
    (keyPW R₀).run z =
      ((mergeKeyV P ws₀ rail ((z.1.2.1.lookup z.2.1).getD (.lit [])) ((z.1.2.2.lookup z.2.1).getD []) z.2.2).1.tokens,
        (mergeKeyV P ws₀ rail ((z.1.2.1.lookup z.2.1).getD (.lit [])) ((z.1.2.2.lookup z.2.1).getD [])
          z.2.2).2) := by
  have hctx : kiPCtx.run z = ((P, lensOf P, ws₀), ((railLabelled rail P, railLabelled (fun l => !rail l) P),
      partToks ((z.1.2.1.lookup z.2.1).getD (.lit [])))) := by
    rw [kiPCtx_run, hP, hL]
  have hrails : kiRails.run z = ((z.1.2.2.lookup z.2.1).getD []).map (pieceHasRail P rail) := by
    simp only [kiRails, mapWithProgram_run, kiPieces_run, Program.comp_run, Program.fanout_run, inProgram_run, entProgram_run,
      natProgram_run, hctx]
    exact List.map_congr_left fun q _ => pieceRailProgram_run rail hrail P (lensOf P) ws₀ _ q 0
  have hcounts : kiCounts.run z = ((z.1.2.2.lookup z.2.1).getD []).map
      (pieceCount P ws₀ rail ((z.1.2.1.lookup z.2.1).getD (.lit []))) := by
    simp only [kiCounts, mapWithProgram_run, kiPieces_run, lengthProgram_run, Program.comp_run, Program.fanout_run, inProgram_run,
      entProgram_run, natProgram_run, projectSecond_run, hctx]
    exact List.map_congr_left fun q hqm => by rw [piecePW_run rail hrail _ _ _ _ _ (hq q hqm)]; rfl
  have houts : kiOuts.run z = ((z.1.2.2.lookup z.2.1).getD []).mapIdx fun j q =>
      ((pieceTermV P ws₀ rail ((z.1.2.1.lookup z.2.1).getD (.lit [])) q (z.2.2 + ((((z.1.2.2.lookup z.2.1).getD
        []).take j).map (pieceCount P ws₀ rail ((z.1.2.1.lookup z.2.1).getD (.lit [])))).sum)).1.tokens,
        (pieceTermV P ws₀ rail ((z.1.2.1.lookup z.2.1).getD (.lit [])) q (z.2.2 + ((((z.1.2.2.lookup z.2.1).getD
          []).take j).map (pieceCount P ws₀ rail ((z.1.2.1.lookup z.2.1).getD (.lit [])))).sum)).2) := by
    simp only [kiOuts, mapWithProgram_run, enumProgram_run, kiPieces_run, Program.comp_run, Program.fanout_run, inProgram_run,
      entProgram_run, addP_run, kiN_run, naturalListSum_run, takeP_run, projectFirst_run, projectSecond_run, hcounts,
      hctx]
    rw [map_mapIdx_eq]
    exact mapIdx_congr_mem fun j q hqm => by rw [piecePW_run rail hrail _ _ _ _ _ (hq q hqm), ← List.map_take]
  have hany : (anyBoolFramedListProgram.comp kiRails).run z =
      ((z.1.2.2.lookup z.2.1).getD []).any (pieceHasRail P rail) := by
    rw [Program.comp_run, hrails, anyBoolFramedListProgram_run, foldl_or_map, Bool.false_or]
  unfold mergeKeyV
  simp only [keyPW, Program.fanout_run, ifProgram_run, hany]
  split_ifs with h
  · rw [piecesV_eq, tokens_catTerms]
    simp only [appP_run, flattenProgram_run, Program.comp_run, mapFramedList_run, houts, constant_run_eq, kiPieces_run,
      List.map_const', List.length_mapIdx, map_mapIdx_eq, projectFirst_run, projectSecond_run]
  · simp only [mapWithProgram_run, Program.comp_run, selToksW_run, kiTau_run, constant_run, DecoSel.tokens_map]
    refine Prod.ext ?_ rfl
    refine List.map_congr_left fun t _ => ?_
    obtain ⟨a, s, i, g, b⟩ := t
    by_cases h1 : a = 1
    · subst h1
      simp [kiGuardTokProgram, mapTok_guardAddr, guardAddr, hP]
    by_cases h3 : a = 3
    · subst h3
      simp [kiGuardTokProgram, mapTok_guardAddr, guardAddr, hP]
    · simp [kiGuardTokProgram, mapTok_guardAddr, h1, h3]

end Key

/-! ## The table of all keys as a program -/

section Table

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

variable (R₀) in
/-- The input of the table: the program and the shared words, the compact values and the pieces. -/
abbrev TableIn := (DecoProgram × List GroupWordNode) × (List (ℕ × DecoSel R₀ ℕ) × List (ℕ × List (KeyPiece R₀)))

variable (R₀) in
/-- The encoding of the input of the table. -/
abbrev tableInB : BitEncoding (TableIn R₀) := prodBitEncoding (prodBitEncoding decoProgramBits gwlB)
  (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB)))
    (listBitEncoding (prodBitEncoding NB (listBitEncoding (keyPieceBits R₀)))))

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)

/-- The context of the keys from the input of the table: the lengths and the two labelled programs computed. -/
def miCtx : Program (TableIn R₀) (KeyCtx R₀) (tableInB R₀) (keyCtxB R₀) :=
  let P : Program (TableIn R₀) DecoProgram (tableInB R₀) decoProgramBits := (projectFirst _ _).comp (projectFirst _ _)
  let ws0 : Program (TableIn R₀) (List GroupWordNode) (tableInB R₀) gwlB := (projectSecond _ _).comp (projectFirst _ _)
  ((P.fanout ((lensProgram.comp P).fanout ws0)).fanout (((railLabelledProgram railP).comp P).fanout
    ((railLabelledProgram (notP railP)).comp P))).fanout (projectSecond _ _)

/-- Running the merge context program returns the context of the merge. -/
theorem miCtx_run (z : TableIn R₀) :
    (miCtx (R₀ := R₀) railP).run z = (((z.1.1, lensOf z.1.1, z.1.2), (railLabelled railP.run z.1.1,
      railLabelled (fun l => !railP.run l) z.1.1)), z.2) := by
  simp only [miCtx, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, lensProgram_run,
    railLabelledProgram_run]
  rfl

/-- The keys of the table: those of the compact values, then those of the pieces. -/
def miKeys : Program (TableIn R₀) (List ℕ) (tableInB R₀) (listBitEncoding NB) :=
  appP ((mapFramedList (projectFirst NB _)).comp ((projectFirst _ _).comp (projectSecond _ _)))
    ((mapFramedList (projectFirst NB _)).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- Running the program `miKeys` on `z` returns `mergeKeys z.2.1 z.2.2`. -/
@[simp] theorem miKeys_run (z : TableIn R₀) : miKeys.run z = mergeKeys z.2.1 z.2.2 := by
  simp only [miKeys, appP_run, Program.comp_run, mapFramedList_run, projectFirst_run, projectSecond_run, mergeKeys]
  rfl

/-- The numbers of words appended at the keys. -/
def miCounts : Program (TableIn R₀) (List ℕ) (tableInB R₀) (listBitEncoding NB) :=
  mapWithProgram miKeys (lengthProgram ((projectSecond _ _).comp ((keyPW R₀).comp ((inProgram (miCtx railP)).fanout
    ((entProgram _).fanout (natProgram 0))))))

/-- The value of the key of an entry of the enumerated keys, at its place. -/
def miKeyAt : Program ((ℕ × ℕ) × TableIn R₀) (List (DecoTok R₀ ℕ) × List GroupWordNode)
    (prodBitEncoding (prodBitEncoding NB NB) (tableInB R₀)) (prodBitEncoding (decoTokListB R₀) gwlB) :=
  (keyPW R₀).comp ((inProgram (miCtx railP)).fanout (((projectSecond NB NB).comp (entProgram _)).fanout
    (addP (lengthProgram (inProgram ((projectSecond _ _).comp (projectFirst _ _))))
      (naturalListSum.comp (takeP ((projectFirst NB NB).comp (entProgram _)) (inProgram (miCounts railP)))))))

variable (R₀) in
/-- **The tokens of the merged table and the extended words**, as a program. -/
def mergedToksProgram : Program (TableIn R₀) (List (ℕ × List (DecoTok R₀ ℕ)) × List GroupWordNode) (tableInB R₀)
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoTokListB R₀))) gwlB) :=
  (mapWithProgram (enumProgram miKeys) (((projectSecond NB NB).comp (entProgram _)).fanout
    ((projectFirst _ _).comp (miKeyAt railP)))).fanout
    (appP ((projectSecond _ _).comp (projectFirst _ _))
      (flattenProgram (mapWithProgram (enumProgram miKeys) ((projectSecond _ _).comp (miKeyAt railP)))))

/-- Running the merged tokens program returns the merged tokens of the keys. -/
theorem mergedToksProgram_run (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (P : DecoProgram)
    (ws₀ : List GroupWordNode) (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀)))
    (hq : ∀ x ∈ origs, ∀ q ∈ x.2, PiecePure P railP.run q) :
    (mergedToksProgram R₀ railP).run ((P, ws₀), (turns, origs)) =
      ((mergeTurnsW P ws₀ railP.run turns origs (mergeKeys turns origs) ws₀).1.map fun t => (t.1, t.2.tokens),
        (mergeTurnsW P ws₀ railP.run turns origs (mergeKeys turns origs) ws₀).2) := by
  have hkey : ∀ off N, (keyPW R₀).run ((miCtx railP).run ((P, ws₀), (turns, origs)), (off, N)) =
      ((mergeKeyV P ws₀ railP.run ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) N).1.tokens,
        (mergeKeyV P ws₀ railP.run ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) N).2) := by
    intro off N
    exact keyPW_run railP.run hrail P ws₀ _ (by rw [miCtx_run]) (by rw [miCtx_run]) fun q hqm => by
      obtain ⟨x, hx, hqx⟩ := mem_of_mem_lookup_getD hqm
      exact hq x hx q hqx
  have hcounts : (miCounts railP).run ((P, ws₀), (turns, origs)) =
      (mergeKeys turns origs).map (keyCountAt P ws₀ railP.run turns origs) := by
    simp only [miCounts, mapWithProgram_run, miKeys_run, lengthProgram_run, Program.comp_run, Program.fanout_run, inProgram_run,
      entProgram_run, natProgram_run]
    exact List.map_congr_left fun off _ => by simp only [hkey, projectSecond_run, length_mergeKeyV, keyCountAt]
  rw [mergeTurnsW_eq, turnsV_eq]
  simp only [mergedToksProgram, Program.fanout_run, mapWithProgram_run, enumProgram_run, miKeys_run, map_mapIdx_eq, miKeyAt,
    Program.comp_run, entProgram_run, inProgram_run, addP_run, lengthProgram_run, projectFirst_run, projectSecond_run,
    naturalListSum_run, takeP_run, hcounts, hkey, appP_run, flattenProgram_run, List.map_take]

/-- **A stretch is pure exactly when it does not carry both a rail and a letter off the rails.** -/
theorem stretchPure_iff (rail : Letter → Bool) (W : DecoWord) (s e : ℕ) :
    StretchPure rail W s e ↔ ¬ ((((W.drop s).take (e - s)).any fun t => rail t.1) = true ∧
      (((W.drop s).take (e - s)).any fun t => !rail t.1) = true) := by
  constructor
  · rintro ⟨f, hf⟩ ⟨h1, h2⟩
    obtain ⟨t, ht, h1⟩ := List.any_eq_true.mp h1
    obtain ⟨t', ht', h2⟩ := List.any_eq_true.mp h2
    rw [hf t ht] at h1
    rw [hf t' ht'] at h2
    simp_all
  · intro h
    by_cases hr : (((W.drop s).take (e - s)).any fun t => rail t.1) = true
    · refine ⟨true, fun t ht => ?_⟩
      by_contra hne
      exact h ⟨hr, List.any_eq_true.mpr ⟨t, ht, by simpa using hne⟩⟩
    · refine ⟨false, fun t ht => ?_⟩
      by_contra hne
      exact hr (List.any_eq_true.mpr ⟨t, ht, by simpa using hne⟩)

/-- **Whether a piece is pure**, as a program: an explicit word is, a stretch is when it does not carry both a rail
and a letter off the rails. -/
def piecePureProgram : Program (PieceIn R₀) Bool (pieceInB R₀) BB :=
  ifProgram pcStr (notP (andBP (pieceOffProgram piPr) (pieceOffProgram piPl))) (constant _ BB true)

open Classical in
/-- Under `hrail`, running the program `piecePureProgram` on `(((P, lens, ws₀), ((railLabelled rail P,
railLabelled (fun l => !rail l) P), toks)), (q, N))` returns `decide (PiecePure P rail q)`. -/
theorem piecePureProgram_run (rail : Letter → Bool) (hrail : ∀ a, rail (dualLetter a) = rail a) (P : DecoProgram)
    (lens : List ℕ) (ws₀ : List GroupWordNode) (toks : List (DecoTok R₀ ℕ)) (q : KeyPiece R₀) (N : ℕ) :
    piecePureProgram.run (((P, lens, ws₀), ((railLabelled rail P, railLabelled (fun l => !rail l) P), toks)), (q, N)) =
      decide (PiecePure P rail q) := by
  have hrail' : ∀ a, (fun l => !rail l) (dualLetter a) = (fun l => !rail l) a := fun a => by simp only [hrail a]
  rcases q with s | ⟨w, b, s, e, p⟩
  · rw [decide_eq_true (show PiecePure P rail (.inl s) from trivial)]
    simp [piecePureProgram, keyPieceCode]
  · have h1 := pieceOffProgram_run (fun l => !rail l) hrail' piPr
      (((P, lens, ws₀), ((railLabelled rail P, railLabelled (fun l => !rail l) P), toks)),
        ((.inr (w, b, s, e, p) : KeyPiece R₀), N)) w b s e p rfl rfl
    have h2 := pieceOffProgram_run rail hrail piPl
      (((P, lens, ws₀), ((railLabelled rail P, railLabelled (fun l => !rail l) P), toks)),
        ((.inr (w, b, s, e, p) : KeyPiece R₀), N)) w b s e p rfl rfl
    rw [← railIn_eq_offIn] at h1
    have hpure : PiecePure (R₀ := R₀) P rail (.inr (w, b, s, e, p)) ↔
        ¬ (railIn P rail w b s e = true ∧ offIn P rail w b s e = true) :=
      stretchPure_iff rail _ s e
    simp only [piecePureProgram, ifProgram_run, pcStr_run, keyPieceCode, Option.isSome_none, Bool.not_false, ↓reduceIte,
      notP_run, andBP_run, h1, h2]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hpure]
    cases railIn P rail w b s e <;> simp

/-- The pieces of all keys of the table. -/
def miPieces : Program (TableIn R₀) (List (KeyPiece R₀)) (tableInB R₀) (listBitEncoding (keyPieceBits R₀)) :=
  flattenProgram ((mapFramedList (projectSecond NB _)).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- Running the program `miPieces` on `z` returns `(z.2.2.map Prod.snd).flatten`. -/
@[simp] theorem miPieces_run (z : TableIn R₀) : miPieces.run z = (z.2.2.map Prod.snd).flatten := by
  simp only [miPieces, flattenProgram_run, Program.comp_run, mapFramedList_run, projectSecond_run]
  rfl

/-- The context of the pieces of the table: the context of the keys without the compact tokens. -/
def miPCtx : Program (TableIn R₀) (PieceCtx R₀) (tableInB R₀) (pieceCtxB R₀) :=
  ((projectFirst _ _).comp ((projectFirst _ _).comp (miCtx railP))).fanout
    (((projectSecond _ _).comp ((projectFirst _ _).comp (miCtx railP))).fanout (constant _ (decoTokListB R₀) []))

/-- **Whether a piece of the table is not pure**, as a program. -/
def anyImpureProgram : Program (TableIn R₀) Bool (tableInB R₀) BB :=
  anyBoolFramedListProgram.comp (mapWithProgram miPieces (notP (piecePureProgram.comp ((inProgram (miPCtx railP)).fanout
    ((entProgram _).fanout (natProgram 0))))))

/-- Every piece of the table is pure. -/
def AllPure (z : TableIn R₀) (rail : Letter → Bool) : Prop := ∀ x ∈ z.2.2, ∀ q ∈ x.2, PiecePure z.1.1 rail q

open Classical in
/-- Under `hrail`, running the program `anyImpureProgram railP` on `z` returns `!decide (AllPure z
railP.run)`. -/
theorem anyImpureProgram_run (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (z : TableIn R₀) :
    (anyImpureProgram railP).run z = !decide (AllPure z railP.run) := by
  have hp : ∀ q, piecePureProgram.run ((miPCtx railP).run z, q, 0) = decide (PiecePure z.1.1 railP.run q) := fun q => by
    simp only [Program.comp_run, Program.fanout_run, miPCtx, miCtx_run, projectFirst_run, projectSecond_run,
      constant_run]
    exact piecePureProgram_run railP.run hrail z.1.1 _ z.1.2 [] q 0
  simp only [anyImpureProgram, Program.comp_run, mapWithProgram_run, notP_run, anyBoolFramedListProgram_run, foldl_or_map,
    Bool.false_or, miPieces_run]
  by_cases hA : AllPure z railP.run
  · rw [decide_eq_true hA, Bool.not_true, List.any_eq_false]
    intro q hqm
    obtain ⟨l, hl, hq⟩ := List.mem_flatten.mp hqm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    simp only [Program.fanout_run, inProgram_run, entProgram_run, natProgram_run, hp]
    simp [decide_eq_true (hA x hx q hq)]
  · rw [decide_eq_false hA, Bool.not_false, List.any_eq_true]
    simp only [AllPure, not_forall] at hA
    obtain ⟨x, hx, q, hq, hn⟩ := hA
    refine ⟨q, List.mem_flatten.mpr ⟨x.2, List.mem_map.mpr ⟨x, hx, rfl⟩, hq⟩, ?_⟩
    simp only [Program.fanout_run, inProgram_run, entProgram_run, natProgram_run, hp]
    simp [decide_eq_false hn]

open Classical in
/-- **The merged table of a table input**: the merged table of the keys with their rails put back and the extended
words where every piece is pure, the empty table otherwise. -/
def mergedOf (z : TableIn R₀) : List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode :=
  if AllPure z railP.run then mergeTurnsW z.1.1 z.1.2 railP.run z.2.1 z.2.2 (mergeKeys z.2.1 z.2.2) z.1.2 else ([], [])

variable (R₀) in
/-- The tokens of the merged table, the guard of purity first. -/
def mergedToksG : Program (TableIn R₀) (List (ℕ × List (DecoTok R₀ ℕ)) × List GroupWordNode) (tableInB R₀)
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoTokListB R₀))) gwlB) :=
  ifProgram (anyImpureProgram railP) (constant _ _ ([], [])) (mergedToksProgram R₀ railP)

open Classical in
/-- Under `hrail`, running the program `mergedToksG R₀ railP` on `z` returns `((mergedOf railP
z).1.map fun t => (t.1, t.2.tokens), (mergedOf railP z).2)`. -/
theorem mergedToksG_run (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (z : TableIn R₀) :
    (mergedToksG R₀ railP).run z =
      ((mergedOf railP z).1.map fun t => (t.1, t.2.tokens), (mergedOf railP z).2) := by
  obtain ⟨⟨P, ws₀⟩, turns, origs⟩ := z
  simp only [mergedToksG, ifProgram_run, anyImpureProgram_run railP hrail, mergedOf]
  by_cases h : AllPure ((P, ws₀), (turns, origs)) railP.run
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact mergedToksProgram_run railP hrail P ws₀ turns origs h
  · simp [h]

variable (R₀) in
/-- **The merged table of the keys with their rails put back and the extended words**, as one program: at the keys
of the compact values and of the pieces, the values with their members as addresses of the extended words, where every
piece is pure. -/
def mergedTurnsProgram (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) :
    Program (TableIn R₀) (List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode) (tableInB R₀)
      (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) gwlB) :=
  Program.ofEncodedWord _ ((encodeAsBits _).comp (mergedToksG R₀ railP)) (mergedOf railP) fun z => by
      rw [Program.comp_run, encodeAsBits_run, mergedToksG_run railP hrail, prodBitEncoding_encode,
        prodBitEncoding_encode]
      rw [listBitEncoding_encode_map_of_encode_eq (prodBitEncoding NB (decoSelBits NB))
        (prodBitEncoding NB (decoTokListB R₀)) (fun t => (t.1, t.2.tokens)) (fun _ => rfl)]

/-- **The program gives the merged table of the keys and the extended words** where every piece is pure, the rails
closed under the dual (Lemmas 14.36 and 14.37: every stretch read at a key of the route is pure). -/
theorem mergedTurnsP_run (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (P : DecoProgram)
    (ws₀ : List GroupWordNode) (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀)))
    (hq : ∀ x ∈ origs, ∀ q ∈ x.2, PiecePure P railP.run q) :
    (mergedTurnsProgram R₀ railP hrail).run ((P, ws₀), (turns, origs)) =
      mergeTurnsW P ws₀ railP.run turns origs (mergeKeys turns origs) ws₀ := by
  simp only [mergedTurnsProgram, Program.ofEncodedWord_run, mergedOf]
  exact ite_eq_left hq

end Table

end SymPlGH.Record.Direct
