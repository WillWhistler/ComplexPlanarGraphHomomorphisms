module

public import SymPlGH.Even.Direct.TD.TDOracleMergeP
public import SymPlGH.Even.Direct.RailIndices
public import SymPlGH.Even.Direct.Cut.CutOriginsP
public import SymPlGH.Even.Direct.Cut.CutBuildTrans
public import SymPlGH.Even.Direct.TrackElimMoves
public import SymPlGH.Even.Direct.StretchPure

/-!
# A pure piece as a program

Lemmas 14.34, 14.36 and 14.37, at the typed datum of Lemmas 14.24 and 14.37.
A stretch carries a letter off the rails exactly when the count of the letters off the rails grows across it
(`any_drop_take`), the counts read on the program labelled by the off-rail bits, the node of the stretch read forward
or through a dual node appended after the program (`labelledAt`, `offIn_eq_prefOff`); it carries a rail exactly when
it carries a letter off the complementary rails (`railIn_eq_offIn`). The member and the reference of a part of a
compact value are read off its tokens without the concatenations (`partToks`, `leafMember_eq`, `leafRef_eq`).

A pure stretch, all of its letters on the rails or all off them, is one block from its first place with no letter
off the rails before it (`railBlocks_of_pure`); its flag is whether it carries a rail (`railIn_of_pure`). So the term
of a pure piece is the explicit word of a literal piece, the empty word for an empty stretch, and otherwise the one
block of its stretch: on the rails the stretch of its node under the first word, off the rails the stretch of the
reference of its part at the places among the letters off the rails, under the guarded member of the part
(`blockArgsW_eq_toks`, `pieceTermV_pure`). It is one descent of a stretch (`sliceAllProgram`) on fields read off the
piece and the tokens of the parts (`pieceBlocksPW`, `pieceBlocksPW_run`).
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

/-! ## Stretches through counts -/

section Counts

/-- `any` holds exactly when the count is positive. -/
theorem any_eq_decide_countP {α : Type} (f : α → Bool) (l : List α) : l.any f = decide (0 < l.countP f) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.countP_pos_iff, List.any_eq_true]

/-- A longer prefix splits at a shorter one. -/
theorem take_eq_take_append_drop {α : Type} (l : List α) {s e : ℕ} (h : s ≤ e) :
    l.take e = l.take s ++ (l.take e).drop s := by
  conv_lhs => rw [← List.take_append_drop s (l.take e)]
  rw [List.take_take, Nat.min_eq_left h]

/-- **A stretch has a letter passing a test iff the count of the letters passing it grows across the stretch.** -/
theorem any_drop_take {α : Type} (f : α → Bool) (l : List α) (s e : ℕ) :
    ((l.drop s).take (e - s)).any f = decide ((l.take s).countP f < (l.take e).countP f) := by
  rw [← List.drop_take, any_eq_decide_countP]
  by_cases h : s ≤ e
  · have hc := congrArg (List.countP f) (take_eq_take_append_drop l h)
    rw [List.countP_append] at hc
    rw [hc, decide_eq_decide]
    omega
  · have h1 : (l.take e).drop s = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    have hc := congrArg (List.countP f) (take_eq_take_append_drop l (show e ≤ s by omega))
    rw [List.countP_append] at hc
    rw [h1, hc, decide_eq_decide, List.countP_nil]
    omega

end Counts

/-! ## The labelled program at the node of a stretch -/

section Labelled

variable (rail : Letter → Bool)

/-- **The program labelled by the off-rail bits with the node of a stretch in its orientation**: the node itself read
forward, its dual appended after the program read otherwise. -/
def labelledAt (P : DecoProgram) (w : ℕ) (b : Bool) : DecoProgram × ℕ :=
  if b then (railLabelled rail P, w) else (railLabelled rail P ++ [.dual w], P.length)

variable {rail}

/-- Dualizing commutes with the off-rail label, when duals have the same rail. -/
theorem dual_offLabel (hrail : ∀ a, rail (dualLetter a) = rail a) (t : DecoLetter) :
    DecoLetter.dual (offLabel rail t) = offLabel rail (DecoLetter.dual t) := by
  obtain ⟨⟨a, o⟩, l, d⟩ := t
  have h := hrail (a, o)
  simp only [dualLetter] at h
  simp only [DecoLetter.dual, offLabel, offBit, h]

/-- **The word of the labelled program at the node of a stretch is the word read in its orientation, labelled.** -/
theorem word_labelledAt (hrail : ∀ a, rail (dualLetter a) = rail a) (P : DecoProgram) (w : ℕ) (b : Bool) :
    (labelledAt rail P w b).1.word (labelledAt rail P w b).2 = (decoWordAt P w b).map (offLabel rail) := by
  cases b
  · have hlen : (railLabelled rail P).length = P.length := by simp [railLabelled]
    simp only [labelledAt, Bool.false_eq_true, ↓reduceIte, decoWordAt]
    rw [← hlen, DecoProgram.word_push]
    simp only [DecoNode.read, word_railLabelled hrail, List.map_reverse, List.map_map]
    exact congrArg List.reverse (List.map_congr_left fun t _ => dual_offLabel hrail t)
  · simp only [labelledAt, ↓reduceIte, decoWordAt]
    exact word_railLabelled hrail P w

/-- The prefix offset of the labelled word is the off-rail count of the prefix. -/
theorem prefOff_labelledAt (hrail : ∀ a, rail (dualLetter a) = rail a) (P : DecoProgram) (w : ℕ) (b : Bool)
    (j : ℕ) : prefOff (labelledAt rail P w b).1 (labelledAt rail P w b).2 j =
      ((decoWordAt P w b).take j).countP fun t => !rail t.1 := by
  rw [prefOff_eq_take, word_labelledAt hrail, ← List.map_take, offCount_offLabel]

/-- **A stretch of a node carries a letter off the rails iff the count of the letters off the rails grows across
it**, read on the labelled program at the node of the stretch. -/
theorem offIn_eq_prefOff (hrail : ∀ a, rail (dualLetter a) = rail a) (P : DecoProgram) (w : ℕ) (b : Bool)
    (s e : ℕ) : offIn P rail w b s e = decide (prefOff (labelledAt rail P w b).1 (labelledAt rail P w b).2 s <
      prefOff (labelledAt rail P w b).1 (labelledAt rail P w b).2 e) := by
  rw [prefOff_labelledAt hrail, prefOff_labelledAt hrail]
  exact any_drop_take _ _ s e

/-- **A stretch carries a rail iff it carries a letter off the complementary rails.** -/
theorem railIn_eq_offIn (P : DecoProgram) (w : ℕ) (b : Bool) (s e : ℕ) :
    railIn P rail w b s e = offIn P (fun l => !rail l) w b s e := by
  simp only [railIn, offIn, Bool.not_not]

end Labelled

/-! ## The members of the parts -/

section Parts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The tokens of the parts of a compact value**: its tokens other than the concatenations. -/
def partToks (τ : DecoSel R₀ ℕ) : List (DecoTok R₀ ℕ) := τ.tokens.filter fun t => !decide (t.1 = 2)

/-- The token of a part. -/
def partTok (σ : DecoSel R₀ ℕ) : DecoTok R₀ ℕ := σ.tokens.headD (0, [], 0, 0, false)

/-- The part tokens are the tokens of the parts. -/
theorem partToks_eq : ∀ τ : DecoSel R₀ ℕ, partToks τ = (partsOf τ).map partTok
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .dupRef _ _ _ _ => rfl
  | .cat x y => by
      have hx := partToks_eq x
      have hy := partToks_eq y
      unfold partToks at hx hy ⊢
      simp [DecoSel.tokens, hx, hy, partsOf]

/-- No part is a concatenation. -/
theorem partsOf_not_cat : ∀ (τ σ : DecoSel R₀ ℕ), σ ∈ partsOf τ → ∀ x y, σ ≠ .cat x y
  | .lit _, σ, h, x, y => by
      simp only [partsOf, List.mem_singleton] at h
      subst h
      simp
  | .ref _ _ _, σ, h, x, y => by
      simp only [partsOf, List.mem_singleton] at h
      subst h
      simp
  | .dupRef _ _ _ _, σ, h, x, y => by
      simp only [partsOf, List.mem_singleton] at h
      subst h
      simp
  | .cat a c, σ, h, x, y => by
      simp only [partsOf, List.mem_append] at h
      rcases h with h | h
      · exact partsOf_not_cat a σ h x y
      · exact partsOf_not_cat c σ h x y

end Parts

/-! ## The fields of the tokens as programs -/

section Codes

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {I : Type} {eI : BitEncoding I}

/-- The tag of a token computed from the input, as a program. -/
def tokTagOfProgram (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) : Program I ℕ eI NB := (projectFirst NB _).comp t

/-- The explicit word of a token computed from the input, as a program. -/
def tokSelOfProgram (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) : Program I (SelWord R₀) eI selWordBits :=
  (projectFirst selWordBits _).comp ((projectSecond NB _).comp t)

/-- The node of a token computed from the input, as a program. -/
def tokNodeOfProgram (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) : Program I ℕ eI NB :=
  (projectFirst NB _).comp ((projectSecond selWordBits _).comp ((projectSecond NB _).comp t))

/-- The member of a token computed from the input, as a program. -/
def tokMemOfProgram (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) : Program I ℕ eI NB :=
  (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond selWordBits _).comp ((projectSecond NB _).comp
    t)))

/-- The orientation of a token computed from the input, as a program. -/
def tokObOfProgram (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) : Program I Bool eI BB :=
  (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond selWordBits _).comp ((projectSecond NB _).comp
    t)))

/-- Running the program `tokTagOfProgram t` on `i` returns `(t.run i).1`. -/
@[simp] theorem tokTagOfProgram_run (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) (i : I) :
    (tokTagOfProgram t).run i = (t.run i).1 := rfl
/-- Running the program `tokSelOfProgram t` on `i` returns `(t.run i).2.1`. -/
@[simp] theorem tokSelOfProgram_run (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) (i : I) :
    (tokSelOfProgram t).run i = (t.run i).2.1 := rfl
/-- Running the program `tokNodeOfProgram t` on `i` returns `(t.run i).2.2.1`. -/
@[simp] theorem tokNodeOfProgram_run (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) (i : I) :
    (tokNodeOfProgram t).run i = (t.run i).2.2.1 := rfl
/-- Running the program `tokMemOfProgram t` on `i` returns `(t.run i).2.2.2.1`. -/
@[simp] theorem tokMemOfProgram_run (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) (i : I) :
    (tokMemOfProgram t).run i = (t.run i).2.2.2.1 := rfl
/-- Running the program `tokObOfProgram t` on `i` returns `(t.run i).2.2.2.2`. -/
@[simp] theorem tokObOfProgram_run (t : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB)) (i : I) :
    (tokObOfProgram t).run i = (t.run i).2.2.2.2 := rfl

/-- The token of an explicit word, as a program. -/
def litTokProgram (sel : Program I (SelWord R₀) eI selWordBits) : Program I (DecoTok R₀ ℕ) eI (decoTokBits NB) :=
  (natProgram 0).fanout (sel.fanout ((natProgram 0).fanout ((natProgram 0).fanout (constant eI BB false))))

/-- Running the program `litTokProgram sel` on `i` returns `(0, sel.run i, 0, 0, false)`. -/
@[simp] theorem litTokProgram_run (sel : Program I (SelWord R₀) eI selWordBits) (i : I) :
    (litTokProgram sel).run i = (0, sel.run i, 0, 0, false) := by
  simp only [litTokProgram, Program.fanout_run, natProgram_run, constant_run]

end Codes

/-! ## A piece as a program -/

section Piece

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

variable (R₀) in
/-- The context of the pieces of a key: the program, its lengths, the shared words, the program labelled by the
off-rail bits and by the complementary bits, and the tokens of the parts of the compact value of the key. -/
abbrev PieceCtx := (DecoProgram × List ℕ × List GroupWordNode) × ((DecoProgram × DecoProgram) × List (DecoTok R₀ ℕ))

variable (R₀) in
/-- The encoding of the context of the pieces. -/
abbrev pieceCtxB : BitEncoding (PieceCtx R₀) :=
  prodBitEncoding (prodBitEncoding decoProgramBits (prodBitEncoding LNB gwlB))
    (prodBitEncoding (prodBitEncoding decoProgramBits decoProgramBits) (decoTokListB R₀))

variable (R₀) in
/-- The input of a piece: the context, the piece and the number of words before its appended words. -/
abbrev PieceIn := PieceCtx R₀ × (KeyPiece R₀ × ℕ)

variable (R₀) in
/-- The encoding of the input of a piece. -/
abbrev pieceInB : BitEncoding (PieceIn R₀) := prodBitEncoding (pieceCtxB R₀) (prodBitEncoding (keyPieceBits R₀) NB)

/-- The fields of the input of a piece. -/
def piProgram : Program (PieceIn R₀) DecoProgram (pieceInB R₀) decoProgramBits :=
  (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst (pieceCtxB R₀) _))
/-- The program reading the lengths of the input of a piece. -/
def piLens : Program (PieceIn R₀) (List ℕ) (pieceInB R₀) LNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst (pieceCtxB R₀) _)))
/-- The program reading the group word program of the input of a piece. -/
def piWs0 : Program (PieceIn R₀) (List GroupWordNode) (pieceInB R₀) gwlB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst (pieceCtxB R₀) _)))
/-- The program reading the left decorated program of the input of a piece. -/
def piPl : Program (PieceIn R₀) DecoProgram (pieceInB R₀) decoProgramBits :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst (pieceCtxB R₀) _)))
/-- The program reading the right decorated program of the input of a piece. -/
def piPr : Program (PieceIn R₀) DecoProgram (pieceInB R₀) decoProgramBits :=
  (projectSecond _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst (pieceCtxB R₀) _)))
/-- The program reading the tokens of the input of a piece. -/
def piToks : Program (PieceIn R₀) (List (DecoTok R₀ ℕ)) (pieceInB R₀) (decoTokListB R₀) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst (pieceCtxB R₀) _))
/-- The program reading the code of the key piece of the input. -/
def piC : Program (PieceIn R₀) (Option (SelWord R₀) × ℕ × Bool × ℕ × ℕ × Option ℕ) (pieceInB R₀) (kPCB R₀) :=
  pieceCodeProgram ((projectFirst _ _).comp (projectSecond (pieceCtxB R₀) _))
/-- The program reading the word count of the input of a piece. -/
def piWords : Program (PieceIn R₀) ℕ (pieceInB R₀) NB := (projectSecond _ _).comp (projectSecond (pieceCtxB R₀) _)

/-- Running the program `piProgram` on `z` returns `z.1.1.1`. -/
@[simp] theorem piProgram_run (z : PieceIn R₀) : piProgram.run z = z.1.1.1 := rfl
/-- Running the program `piLens` on `z` returns `z.1.1.2.1`. -/
@[simp] theorem piLens_run (z : PieceIn R₀) : piLens.run z = z.1.1.2.1 := rfl
/-- Running the program `piWs0` on `z` returns `z.1.1.2.2`. -/
@[simp] theorem piWs0_run (z : PieceIn R₀) : piWs0.run z = z.1.1.2.2 := rfl
/-- Running the program `piPl` on `z` returns `z.1.2.1.1`. -/
@[simp] theorem piPl_run (z : PieceIn R₀) : piPl.run z = z.1.2.1.1 := rfl
/-- Running the program `piPr` on `z` returns `z.1.2.1.2`. -/
@[simp] theorem piPr_run (z : PieceIn R₀) : piPr.run z = z.1.2.1.2 := rfl
/-- Running the program `piToks` on `z` returns `z.1.2.2`. -/
@[simp] theorem piToks_run (z : PieceIn R₀) : piToks.run z = z.1.2.2 := rfl
/-- Running the program `piC` on `z` returns `keyPieceCode z.2.1`. -/
@[simp] theorem piC_run (z : PieceIn R₀) : piC.run z = keyPieceCode z.2.1 := rfl
/-- Running the program `piWords` on `z` returns `z.2.2`. -/
@[simp] theorem piWords_run (z : PieceIn R₀) : piWords.run z = z.2.2 := rfl

/-- The fields of the code of a piece: whether it is a stretch, its explicit word, the node, the orientation, the two
places, whether it carries a part and the part. -/
def pcStr : Program (PieceIn R₀) Bool (pieceInB R₀) BB := notP ((optionIsSome _).comp (fstK piC))
/-- The program reading the explicit word of the code of a piece. -/
def pcSel : Program (PieceIn R₀) (SelWord R₀) (pieceInB R₀) selWordBits := (optionGetD _ []).comp (fstK piC)
/-- The program reading the node of the code of a piece. -/
def pcNode : Program (PieceIn R₀) ℕ (pieceInB R₀) NB := fstK (sndK piC)
/-- The program reading the orientation of the code of a piece. -/
def pcO : Program (PieceIn R₀) Bool (pieceInB R₀) BB := fstK (sndK (sndK piC))
/-- The program reading the start place of the code of a piece. -/
def pcS : Program (PieceIn R₀) ℕ (pieceInB R₀) NB := fstK (sndK (sndK (sndK piC)))
/-- The program reading the end place of the code of a piece. -/
def pcE : Program (PieceIn R₀) ℕ (pieceInB R₀) NB := fstK (sndK (sndK (sndK (sndK piC))))
/-- The program reading whether the code of a piece carries a part. -/
def pcHp : Program (PieceIn R₀) Bool (pieceInB R₀) BB := (optionIsSome NB).comp (sndK (sndK (sndK (sndK (sndK piC)))))
/-- The program reading the part of the code of a piece. -/
def pcPi : Program (PieceIn R₀) ℕ (pieceInB R₀) NB := (optionGetD NB 0).comp (sndK (sndK (sndK (sndK (sndK piC)))))

/-- Running the program `pcStr` on `z` returns `!(keyPieceCode z.2.1).1.isSome`. -/
@[simp] theorem pcStr_run (z : PieceIn R₀) : pcStr.run z = !(keyPieceCode z.2.1).1.isSome := by
  simp only [pcStr, notP_run, Program.comp_run, optionIsSome_run, fstK_run, piC_run]
/-- Running the program `pcSel` on `z` returns `(keyPieceCode z.2.1).1.getD []`. -/
@[simp] theorem pcSel_run (z : PieceIn R₀) : pcSel.run z = (keyPieceCode z.2.1).1.getD [] := by
  simp only [pcSel, Program.comp_run, optionGetD_run]
  rfl
/-- Running the program `pcNode` on `z` returns `(keyPieceCode z.2.1).2.1`. -/
@[simp] theorem pcNode_run (z : PieceIn R₀) : pcNode.run z = (keyPieceCode z.2.1).2.1 := rfl
/-- Running the program `pcO` on `z` returns `(keyPieceCode z.2.1).2.2.1`. -/
@[simp] theorem pcO_run (z : PieceIn R₀) : pcO.run z = (keyPieceCode z.2.1).2.2.1 := rfl
/-- Running the program `pcS` on `z` returns `(keyPieceCode z.2.1).2.2.2.1`. -/
@[simp] theorem pcS_run (z : PieceIn R₀) : pcS.run z = (keyPieceCode z.2.1).2.2.2.1 := rfl
/-- Running the program `pcE` on `z` returns `(keyPieceCode z.2.1).2.2.2.2.1`. -/
@[simp] theorem pcE_run (z : PieceIn R₀) : pcE.run z = (keyPieceCode z.2.1).2.2.2.2.1 := rfl
/-- Running the program `pcHp` on `z` returns `(keyPieceCode z.2.1).2.2.2.2.2.isSome`. -/
@[simp] theorem pcHp_run (z : PieceIn R₀) : pcHp.run z = (keyPieceCode z.2.1).2.2.2.2.2.isSome := by
  simp only [pcHp, Program.comp_run, optionIsSome_run, sndK_run, piC_run]
/-- Running the program `pcPi` on `z` returns `(keyPieceCode z.2.1).2.2.2.2.2.getD 0`. -/
@[simp] theorem pcPi_run (z : PieceIn R₀) : pcPi.run z = (keyPieceCode z.2.1).2.2.2.2.2.getD 0 := by
  simp only [pcPi, Program.comp_run, optionGetD_run, sndK_run, piC_run]

/-- The labelled program at the node of the stretch of a piece, from a labelled program of the context. -/
def pieceLabProgram (Plx : Program (PieceIn R₀) DecoProgram (pieceInB R₀) decoProgramBits) :
    Program (PieceIn R₀) (DecoProgram × ℕ) (pieceInB R₀) (prodBitEncoding decoProgramBits NB) :=
  ifProgram pcO (Plx.fanout pcNode) ((appP Plx (singleProgram (dualNodeP pcNode))).fanout (lengthProgram piProgram))

/-- The count of a labelled program at the node of a stretch, among the first letters. -/
def pieceCountProgram (Lp : Program (PieceIn R₀) (DecoProgram × ℕ) (pieceInB R₀) (prodBitEncoding decoProgramBits NB))
    (j : Program (PieceIn R₀) ℕ (pieceInB R₀) NB) : Program (PieceIn R₀) ℕ (pieceInB R₀) NB :=
  prefOffProgram.comp (((projectFirst _ _).comp Lp).fanout (((projectSecond _ _).comp Lp).fanout j))

/-- Whether the stretch of a piece carries a letter off the rails labelling a program of the context. -/
def pieceOffProgram (Plx : Program (PieceIn R₀) DecoProgram (pieceInB R₀) decoProgramBits) :
    Program (PieceIn R₀) Bool (pieceInB R₀) BB :=
  ltP (pieceCountProgram (pieceLabProgram Plx) pcS) (pieceCountProgram (pieceLabProgram Plx) pcE)

/-- Under `hrail` and `hz` and `hP`, running the program `pieceOffProgram Plx` on `z` returns `offIn
z.1.1.1 rail w b s e`. -/
theorem pieceOffProgram_run (rail : Letter → Bool) (hrail : ∀ a, rail (dualLetter a) = rail a)
    (Plx : Program (PieceIn R₀) DecoProgram (pieceInB R₀) decoProgramBits) (z : PieceIn R₀) (w : ℕ) (b : Bool) (s e : ℕ)
    (p : Option ℕ) (hz : z.2.1 = .inr (w, b, s, e, p)) (hP : Plx.run z = railLabelled rail z.1.1.1) :
    (pieceOffProgram Plx).run z = offIn z.1.1.1 rail w b s e := by
  rw [offIn_eq_prefOff hrail]
  have hl : (pieceLabProgram Plx).run z = labelledAt rail z.1.1.1 w b := by
    simp only [pieceLabProgram, ifProgram_run, pcO_run, Program.fanout_run, pcNode_run, appP_run, singleProgram_run, dualNodeP_run,
      lengthProgram_run, piProgram_run, hz, hP, keyPieceCode, labelledAt]
  simp only [pieceOffProgram, ltP_run, pieceCountProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, prefOffProgram_run, hl, pcS_run, pcE_run, hz, keyPieceCode]

/-- **Whether a piece carries a rail**, as a program. -/
def pieceRailProgram : Program (PieceIn R₀) Bool (pieceInB R₀) BB := ifProgram pcStr (pieceOffProgram piPr) (constant _ BB true)

/-- Under `hrail`, running the program `pieceRailProgram` on `(((P, lens, ws₀), ((railLabelled rail P,
railLabelled (fun l => !rail l) P), toks)), (q, N))` returns `pieceHasRail P rail q`. -/
theorem pieceRailProgram_run (rail : Letter → Bool) (hrail : ∀ a, rail (dualLetter a) = rail a) (P : DecoProgram)
    (lens : List ℕ) (ws₀ : List GroupWordNode) (toks : List (DecoTok R₀ ℕ)) (q : KeyPiece R₀) (N : ℕ) :
    pieceRailProgram.run (((P, lens, ws₀), ((railLabelled rail P, railLabelled (fun l => !rail l) P), toks)), (q, N)) =
      pieceHasRail P rail q := by
  have hrail' : ∀ a, (fun l => !rail l) (dualLetter a) = (fun l => !rail l) a := fun a => by simp only [hrail a]
  rcases q with s | ⟨w, b, s, e, p⟩
  · simp [pieceRailProgram, keyPieceCode, pieceHasRail]
  · simp only [pieceRailProgram, ifProgram_run, pcStr_run, keyPieceCode, Option.isSome_none, Bool.not_false, ↓reduceIte,
      pieceHasRail, railIn_eq_offIn]
    exact pieceOffProgram_run (fun l => !rail l) hrail' piPr _ w b s e p rfl rfl

end Piece

/-! ## The reference of a part read off the tokens -/

section Refs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The reference of a part read off the tokens of the parts**: its node, member and orientation where the token
of the part is a reference. -/
theorem leafRef_eq (τ : DecoSel R₀ ℕ) (i : ℕ) :
    leafRef τ i = if ((partToks τ).getD i (0, [], 0, 0, false)).1 = 1 then
      some (((partToks τ).getD i (0, [], 0, 0, false)).2.2.1, ((partToks τ).getD i (0, [], 0, 0, false)).2.2.2.1,
        ((partToks τ).getD i (0, [], 0, 0, false)).2.2.2.2) else none := by
  unfold leafRef
  rw [partToks_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases h : (partsOf τ)[i]? with _ | σ
  · simp
  · have hσ := partsOf_not_cat τ σ (List.mem_of_getElem? h)
    simp only [Option.map_some, Option.getD_some]
    rcases σ with s | ⟨j, m, b⟩ | ⟨x, y⟩ | ⟨t, j, m, b⟩
    · simp [partTok, DecoSel.tokens]
    · simp [partTok, DecoSel.tokens]
    · exact absurd rfl (hσ x y)
    · simp [partTok, DecoSel.tokens]

end Refs

/-! ## A pure stretch is one block -/

section Pure

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The node, member address, orientation and places of a block, read off the tokens of the parts**: at a block
off the rails whose part is a reference, the node, guarded member and orientation of the reference, at the places of
the block among the letters off the rails. -/
theorem blockArgsW_eq_toks (ws₀ : List GroupWordNode) (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ)
    (f : Bool) (x n k : ℕ) :
    blockArgsW ws₀ τ w b p (f, x, n, k) =
      if (!f && (p.isSome && decide (((partToks τ).getD (p.getD 0) (0, [], 0, 0, false)).1 = 1))) then
        (((partToks τ).getD (p.getD 0) (0, [], 0, 0, false)).2.2.1,
          guardAddr ws₀ ((partToks τ).getD (p.getD 0) (0, [], 0, 0, false)).2.2.2.1,
          ((partToks τ).getD (p.getD 0) (0, [], 0, 0, false)).2.2.2.2, k, k + n)
      else (w, 0, b, x, x + n) := by
  cases f with
  | true => simp [blockArgsW]
  | false =>
      rcases p with _ | i
      · simp [blockArgsW]
      · simp only [blockArgsW, Option.bind_some, leafRef_eq, Option.isSome_some, Option.getD_some, Bool.not_false,
          Bool.true_and]
        split_ifs with h1 h2 h2
        · rfl
        · simp at h2
          exact absurd h1 h2
        · simp at h2
          exact absurd h2 h1
        · rfl

/-- **The term of a pure stretch piece and the words it appends**: none for an empty stretch, otherwise its one
block. -/
theorem pieceTermV_pure (P : DecoProgram) (ws₀ : List GroupWordNode) (rail : Letter → Bool) (τ : DecoSel R₀ ℕ)
    (w : ℕ) (b : Bool) (s e : ℕ) (p : Option ℕ) (N : ℕ) {f : Bool}
    (hf : ∀ t ∈ ((decoWordAt P w b).drop s).take (e - s), rail t.1 = f) :
    pieceTermV P ws₀ rail τ (.inr (w, b, s, e, p)) N =
      if min e (P.len w) - s = 0 then (.lit [], [])
      else (catTerms [(blockTermV P ws₀ τ w b p (f, s, min e (P.len w) - s, 0) N).1],
        (blockTermV P ws₀ τ w b p (f, s, min e (P.len w) - s, 0) N).2) := by
  have hlen : (((decoWordAt P w b).drop s).take (e - s)).length = min e (P.len w) - s := by
    simp only [List.length_take, List.length_drop, length_decoWordAt]
    omega
  have hnil : (((decoWordAt P w b).drop s).take (e - s) = []) ↔ min e (P.len w) - s = 0 := by
    rw [← List.length_eq_zero_iff, hlen]
  simp only [pieceTermV, railBlocks_of_pure rail _ s e hf, hlen]
  by_cases h0 : min e (P.len w) - s = 0
  · simp only [hnil.2 h0, ↓reduceIte, h0]
    rfl
  · simp only [mt hnil.1 h0, ↓reduceIte, h0, blocksV, List.append_nil]

/-- **The flag of a nonempty pure stretch is whether it carries a rail.** -/
theorem railIn_of_pure (P : DecoProgram) (rail : Letter → Bool) (w : ℕ) (b : Bool) (s e : ℕ) {f : Bool}
    (hf : ∀ t ∈ ((decoWordAt P w b).drop s).take (e - s), rail t.1 = f)
    (hne : ((decoWordAt P w b).drop s).take (e - s) ≠ []) : railIn P rail w b s e = f := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
  unfold railIn
  cases f with
  | true => exact List.any_eq_true.2 ⟨t, ht, hf t ht⟩
  | false => exact List.any_eq_false.2 fun u hu => by simp [hf u hu]

end Pure

/-! ## A piece as a program -/

section PieceProgram

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

open SymPlGH.Evaluation.Odd.Record.EvenProg (leP leP_run subP subP_run)

/-- The length of the stretch of a piece: its end, at most the length of its node, after its first place. -/
def pbLenProgram : Program (PieceIn R₀) ℕ (pieceInB R₀) NB :=
  let lw : Program (PieceIn R₀) ℕ (pieceInB R₀) NB := getDP pcNode piLens 0
  subP (ifProgram (leP pcE lw) pcE lw) pcS

/-- The token of the part of a piece. -/
def pbTok : Program (PieceIn R₀) (DecoTok R₀ ℕ) (pieceInB R₀) (decoTokBits NB) :=
  getDP pcPi piToks (0, [], 0, 0, false)

/-- Whether the block of a piece is read from the reference of its part: off the rails, with a reference as part. -/
def pbRefProgram : Program (PieceIn R₀) Bool (pieceInB R₀) BB :=
  andBP (notP (pieceOffProgram piPr)) (andBP pcHp (isNatProgram (tokTagOfProgram pbTok) 1))

/-- The input of the stretch of the block of a piece: the context, then its node, member address, orientation and
places, with no words appended before. -/
def pbSliceIn : Program (PieceIn R₀) SliceIn (pieceInB R₀) sliceInB :=
  let wctx : Program (PieceIn R₀) WDCtx (pieceInB R₀) wdcB := piProgram.fanout (piLens.fanout (piWs0.fanout piWords))
  let node := ifProgram pbRefProgram (tokNodeOfProgram pbTok) pcNode
  let mem := ifProgram pbRefProgram (ifProgram (ltP (tokMemOfProgram pbTok) (lengthProgram piWs0)) (tokMemOfProgram pbTok) (natProgram 0)) (natProgram 0)
  let ob := ifProgram pbRefProgram (tokObOfProgram pbTok) pcO
  let st := ifProgram pbRefProgram (natProgram 0) pcS
  let en := ifProgram pbRefProgram pbLenProgram (addP pcS pbLenProgram)
  wctx.fanout (node.fanout (mem.fanout (ob.fanout (st.fanout (en.fanout (constant _ gwlB []))))))

variable (R₀) in
/-- The tokens and the appended words of the block of a piece. -/
def pbBlockProgram : Program (PieceIn R₀) (List (DecoTok R₀ ℕ) × List GroupWordNode) (pieceInB R₀)
    (prodBitEncoding (decoTokListB R₀) gwlB) :=
  (sliceAllProgram R₀).comp pbSliceIn

variable (R₀) in
/-- The tokens and the appended words of a nonempty pure stretch piece: its one block, closed as a concatenation of
one term. -/
def pbOneProgram : Program (PieceIn R₀) (List (DecoTok R₀ ℕ) × List GroupWordNode) (pieceInB R₀)
    (prodBitEncoding (decoTokListB R₀) gwlB) :=
  (appP ((projectFirst _ _).comp (pbBlockProgram R₀)) (constant _ (decoTokListB R₀) [nilTokW, catTokW])).fanout
    ((projectSecond _ _).comp (pbBlockProgram R₀))

variable (R₀) in
/-- The tokens and the appended words of a pure stretch piece: the empty word for an empty stretch. -/
def pbStrProgram : Program (PieceIn R₀) (List (DecoTok R₀ ℕ) × List GroupWordNode) (pieceInB R₀)
    (prodBitEncoding (decoTokListB R₀) gwlB) :=
  ifProgram (isNatProgram pbLenProgram 0) ((constant _ (decoTokListB R₀) [nilTokW]).fanout (constant _ gwlB [])) (pbOneProgram R₀)

variable (R₀) in
/-- **The tokens and the appended words of a pure piece**, as a program: the explicit word of a literal piece; the
empty word for an empty stretch; otherwise the one block of the stretch, closed as a concatenation of one term. -/
def pieceBlocksPW : Program (PieceIn R₀) (List (DecoTok R₀ ℕ) × List GroupWordNode) (pieceInB R₀)
    (prodBitEncoding (decoTokListB R₀) gwlB) :=
  ifProgram pcStr (pbStrProgram R₀) ((singleProgram (litTokProgram pcSel)).fanout (constant _ gwlB []))

/-- Running the program `pbOneProgram R₀` on `z` returns `(((pbBlockProgram R₀).run z).1 ++ [nilTokW, catTokW],
((pbBlockProgram R₀).run z).2)`. -/
theorem pbOneProgram_run (z : PieceIn R₀) :
    (pbOneProgram R₀).run z = (((pbBlockProgram R₀).run z).1 ++ [nilTokW, catTokW], ((pbBlockProgram R₀).run z).2) := by
  simp only [pbOneProgram, Program.fanout_run, appP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    constant_run]

/-- Running the stretch program returns the empty token for length zero and the piece otherwise. -/
theorem pbStrProgram_run (z : PieceIn R₀) :
    (pbStrProgram R₀).run z = if pbLenProgram.run z = 0 then ([nilTokW], []) else (pbOneProgram R₀).run z := by
  simp only [pbStrProgram, ifProgram_run, isNatProgram_run, Program.fanout_run, constant_run, decide_eq_true_eq]

section Runs

variable (rail : Letter → Bool) (P : DecoProgram) (ws₀ : List GroupWordNode) (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool)
  (s e : ℕ) (p : Option ℕ) (N : ℕ)

/-- The input of a stretch piece. -/
abbrev pbIn : PieceIn R₀ :=
  (((P, lensOf P, ws₀), ((railLabelled rail P, railLabelled (fun l => !rail l) P), partToks τ)),
    (.inr (w, b, s, e, p), N))

/-- Running the program `pbLenProgram` on `(pbIn rail P ws₀ τ w b s e p N)` returns `min e (P.len w) - s`. -/
theorem pbLenProgram_run : pbLenProgram.run (pbIn rail P ws₀ τ w b s e p N) = min e (P.len w) - s := by
  simp only [pbLenProgram, subP_run, ifProgram_run, leP_run, getDP_run, pcNode_run, piLens_run, pcE_run, pcS_run, keyPieceCode,
    SymPlGH.Record.Direct.CompileProg.lensOf_getD]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    rw [Nat.min_eq_left h]
  · simp only [decide_eq_true_eq] at h
    rw [Nat.min_eq_right (by omega)]

/-- Running the reference program decides whether the piece is a pure reference. -/
theorem pbRefProgram_run (hrail : ∀ a, rail (dualLetter a) = rail a) :
    pbRefProgram.run (pbIn rail P ws₀ τ w b s e p N) =
      (!railIn P rail w b s e && (p.isSome && decide (((partToks τ).getD (p.getD 0) (0, [], 0, 0, false)).1 = 1))) := by
  have hrail' : ∀ a, (fun l => !rail l) (dualLetter a) = (fun l => !rail l) a := fun a => by simp only [hrail a]
  have ho := pieceOffProgram_run (fun l => !rail l) hrail' piPr (pbIn rail P ws₀ τ w b s e p N) w b s e p rfl rfl
  rw [← railIn_eq_offIn] at ho
  simp only [pbRefProgram, andBP_run, notP_run, ho, pcHp_run, isNatProgram_run, tokTagOfProgram_run, pbTok, getDP_run, pcPi_run,
    piToks_run, keyPieceCode]

/-- Running the slice input program returns the context and the block arguments of the piece. -/
theorem pbSliceIn_run (hrail : ∀ a, rail (dualLetter a) = rail a) :
    pbSliceIn.run (pbIn rail P ws₀ τ w b s e p N) =
      ((P, lensOf P, ws₀, N),
        ((blockArgsW ws₀ τ w b p (railIn P rail w b s e, s, min e (P.len w) - s, 0)).1,
          (blockArgsW ws₀ τ w b p (railIn P rail w b s e, s, min e (P.len w) - s, 0)).2.1,
          (blockArgsW ws₀ τ w b p (railIn P rail w b s e, s, min e (P.len w) - s, 0)).2.2.1,
          (blockArgsW ws₀ τ w b p (railIn P rail w b s e, s, min e (P.len w) - s, 0)).2.2.2.1,
          (blockArgsW ws₀ τ w b p (railIn P rail w b s e, s, min e (P.len w) - s, 0)).2.2.2.2, [])) := by
  have hr := pbRefProgram_run rail P ws₀ τ w b s e p N hrail
  have hn := pbLenProgram_run rail P ws₀ τ w b s e p N
  rw [blockArgsW_eq_toks]
  simp only [pbSliceIn, Program.fanout_run, ifProgram_run, hr, hn, piProgram_run, piLens_run, piWs0_run, piWords_run,
    tokNodeOfProgram_run, tokMemOfProgram_run, tokObOfProgram_run, pbTok, getDP_run, pcPi_run, piToks_run, pcNode_run, pcO_run, pcS_run,
    ltP_run, lengthProgram_run, natProgram_run, addP_run, constant_run, keyPieceCode, guardAddr, decide_eq_true_eq]
  split_ifs <;> simp

end Runs

/-- **The program gives the tokens of the term of a pure piece and the words it appends.** -/
theorem pieceBlocksPW_run (rail : Letter → Bool) (hrail : ∀ a, rail (dualLetter a) = rail a) (P : DecoProgram)
    (ws₀ : List GroupWordNode) (τ : DecoSel R₀ ℕ) (q : KeyPiece R₀) (N : ℕ) (hq : PiecePure P rail q) :
    (pieceBlocksPW R₀).run (((P, lensOf P, ws₀), ((railLabelled rail P, railLabelled (fun l => !rail l) P),
      partToks τ)), (q, N)) = ((pieceTermV P ws₀ rail τ q N).1.tokens, (pieceTermV P ws₀ rail τ q N).2) := by
  rcases q with s | ⟨w, b, s, e, p⟩
  · simp only [pieceBlocksPW, ifProgram_run, pcStr_run, keyPieceCode, Option.isSome_some, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Program.fanout_run, singleProgram_run, litTokProgram_run, pcSel_run, Option.getD_some,
      constant_run, pieceTermV]
    rfl
  · obtain ⟨f, hf⟩ := hq
    have hn := pbLenProgram_run rail P ws₀ τ w b s e p N
    rw [pieceTermV_pure P ws₀ rail τ w b s e p N hf]
    have e1 : (pieceBlocksPW R₀).run (pbIn rail P ws₀ τ w b s e p N) =
        if min e (P.len w) - s = 0 then ([nilTokW], [])
        else (((pbBlockProgram R₀).run (pbIn rail P ws₀ τ w b s e p N)).1 ++ [nilTokW, catTokW],
          ((pbBlockProgram R₀).run (pbIn rail P ws₀ τ w b s e p N)).2) := by
      have hs : pcStr.run (pbIn rail P ws₀ τ w b s e p N) = true := by
        simp only [pcStr_run, keyPieceCode, Option.isSome_none, Bool.not_false]
      rw [pieceBlocksPW, ifProgram_run, hs, pbStrProgram_run, hn, pbOneProgram_run]
      simp only [↓reduceIte]
    rw [e1]
    by_cases h0 : min e (P.len w) - s = 0
    · simp only [h0, ↓reduceIte]
      rfl
    · have hne : ((decoWordAt P w b).drop s).take (e - s) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_drop, length_decoWordAt, List.length_nil] at this
        omega
      have hfr := railIn_of_pure P rail w b s e hf hne
      have hb : (pbBlockProgram R₀).run (pbIn rail P ws₀ τ w b s e p N) =
          ((blockTermV P ws₀ τ w b p (f, s, min e (P.len w) - s, 0) N).1.tokens,
            (blockTermV P ws₀ τ w b p (f, s, min e (P.len w) - s, 0) N).2) := by
        simp only [pbBlockProgram, Program.comp_run, pbSliceIn_run rail P ws₀ τ w b s e p N hrail, sliceAllProgram_run,
          List.length_nil, Nat.add_zero, List.nil_append, hfr, blockTermV]
      simp only [h0, ↓reduceIte, hb, tokens_catTerms, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_cons, List.length_nil, List.append_assoc,
        List.singleton_append]
      rfl

end PieceProgram

end SymPlGH.Record.Direct
