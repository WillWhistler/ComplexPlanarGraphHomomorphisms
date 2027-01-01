module

public import SymPlGH.Even.Direct.LetterFitElim
public import SymPlGH.Even.Direct.NodeDecoState

/-!
# The letters at the nodes of a state

Lemmas 14.34 and 14.37 (the oracle values of the word nodes of a node), Lemma 14.23 (the
read cups and caps of a recipe), Lemma 14.34 (the readers of the read inputs of a table), Lemma 14.37 (the genuine caps
of the rail words).

The word nodes of the reader layers, of the readers of fresh pieces (the read inputs and the fresh outputs of a table)
and of an occurrence are identities (`IdOnly`), which read nothing; they carry no value. An owner is read through its
recipe (`passLetters`): a table of list `1`, after the readers of its read inputs, carries the letters read by its
entry when its value does (`TablesLetters`, the hypothesis at the tables); a
read cup carries the letters of its word and its dual under the members of its creator, one per segment, as its
segments spell its word; a read cap carries the dual of its word and the word under the members arriving on its two
halves, or nothing at a genuine cap of a rail word, which reads nothing; the read layers of its cuts carry nothing. So
every node of a state, started with the decorations of its ports and the oracle values of its recipe, carries its
letters (`nodeLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Expressions whose word nodes are identities -/

section IdOnly

/-- **The word nodes of an expression are identities.** -/
def IdOnly : CExpr R.signature → Prop
  | .comp f g => IdOnly f ∧ IdOnly g
  | .tensor f g => IdOnly f ∧ IdOnly g
  | .identity _ => True
  | .occ _ => True
  | .read _ => True
  | .select _ => True
  | .table _ _ _ => False
  | .cup _ => False
  | .cap _ => False

variable {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram}

/-- **The identities read no letter**: values without letters carry the letters read by an expression whose word nodes
are identities. -/
theorem lettersAt_idOnly {G : Type} {O : ℕ → DecoSel R G} : ∀ (c : CExpr R.signature) (off : ℕ), IdOnly c →
    (∀ k, off ≤ k → k < off + nWord c → decoSelLetters X.letterOf P (O k) = []) → LettersReadAt X ws P O c off
  | .comp f g, off, hc, h =>
      ⟨lettersAt_idOnly f off hc.1 fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        lettersAt_idOnly g _ hc.2 fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)⟩
  | .tensor f g, off, hc, h =>
      ⟨lettersAt_idOnly f off hc.1 fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        lettersAt_idOnly g _ hc.2 fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)⟩
  | .identity _, off, _, h => lettersRead_identity _ (h off le_rfl (by simp [nWord]))
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .table _ _ _, _, hc, _ => hc.elim
  | .cup _, _, hc, _ => hc.elim
  | .cap _, _, hc, _ => hc.elim

/-- A fresh layer consists of identities. -/
theorem idOnly_of_isFreshLayer {r : CExpr R.signature} (h : IsFreshLayer r) : IdOnly r := by
  induction h with
  | id q => trivial
  | read q a => exact ⟨trivial, trivial⟩
  | tensor _ _ ihf ihg => exact ⟨ihf, ihg⟩

/-- A read piece consists of identities. -/
theorem idOnly_readPiece (a : Fin R.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    IdOnly (readPiece (S := R.signature) a u) :=
  ⟨trivial, ⟨trivial, trivial⟩, trivial⟩

/-- A read layer consists of identities. -/
theorem idOnly_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (a : Fin R.letters)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    ∀ row : List (ℕ × Bool), IdOnly (readLayer (S := R.signature) e0 addr q0 (readPiece a u) row)
  | [] => trivial
  | q :: row => by
      refine ⟨?_, idOnly_readLayer e0 addr q0 a u row⟩
      split_ifs
      · exact idOnly_readPiece a u
      · trivial

/-- **The reads of a node carry no letter**: the letters of a node carrying no value after its word nodes are kept
by its reads. -/
theorem lettersAt_withReads (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) {G : Type} (O : ℕ → DecoSel R G) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (∀ k, wordCount c ≤ k → decoSelLetters X.letterOf P (O k) = []) →
      LettersReadAt X ws P O c 0 → LettersReadAt X ws P O (withReads letter endOf e0 addr row pieces c) 0
  | [], _, _, h => h
  | st :: rest, c, hO, h => by
      by_cases hin : readPort endOf st ∈ row
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp only [withReads, List.foldl_cons, hin, ite_true]
        rw [hW]
        refine lettersAt_withReads letter endOf e0 addr row O rest _
          (fun k hk => hO k (le_trans (by simp only [wordCount]; omega) hk)) ⟨h, ?_⟩
        exact lettersAt_idOnly _ _ (idOnly_readLayer e0 addr _ _ _ row) fun k h1 _ =>
          hO k (by rw [nWord_eq_wordCount] at h1; omega)
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        rw [hW]
        exact lettersAt_withReads letter endOf e0 addr row O rest c hO h

/-- **A compiled cap carries the letters of its cap**, the read layers of its cuts carrying no letter. -/
theorem lettersAt_cutCap (letter : ℕ × Bool → Fin R.letters) (A : ℕ) {G : Type} (O : ℕ → DecoSel R G) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (off : ℕ), (∀ k, off ≤ k → k < off + 4 * ts.length →
      decoSelLetters X.letterOf P (O k) = []) →
      LettersRead X ws P (.cap (A, false)) (O (off + 4 * ts.length)) →
      LettersReadAt X ws P O (cutCap (S := R.signature) letter A ts) off
  | [], off, _, h => by
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at h
      exact h
  | t :: ts, off, hO, h => by
      refine ⟨lettersAt_idOnly _ off (idOnly_of_isFreshLayer (isFreshLayer_cutLayer _ A t)) fun k h1 h2 => hO k h1
        (by rw [nWord_eq_wordCount, wordCount_cutLayer] at h2; simp only [List.length_cons]; omega), ?_⟩
      rw [nWord_eq_wordCount, wordCount_cutLayer]
      refine lettersAt_cutCap letter A O ts (off + 4) (fun k h1 h2 => hO k (by omega)
        (by simp only [List.length_cons]; omega)) ?_
      rw [show off + 4 + 4 * ts.length = off + 4 * (t :: ts).length by simp only [List.length_cons]; ring]
      exact h

/-- An occurrence expression consists of identities. -/
theorem idOnly_occExpr (k : Fin R.signature.coupons) : IdOnly (occExpr (S := R.signature) k) :=
  ⟨trivial, trivial, trivial⟩

/-- A decoder expression consists of identities. -/
theorem idOnly_decoderExpr (k : Fin R.signature.coupons) (r : ℕ) : IdOnly (decoderExpr (S := R.signature) k r) :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- **An occurrence of a recipe has identities for its word nodes**: an occurrence, a decoder beside the identity of
its leg, or an identity. -/
theorem idOnly_couponExpr_of_occ {NT : NodeTables R.signature} {l : ℕ} (hL : NT.listOne l = false) (s t : ℕ) :
    IdOnly (couponExpr NT ws l s t) := by
  unfold couponExpr
  simp only [hL, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · exact idOnly_decoderExpr _ _
    · exact idOnly_occExpr _
  · trivial

end IdOnly

/-! ## The letters of the segments of a word -/

section Segs

variable (lo : Letter → Fin R.letters) (P : DecoProgram)

/-- **The letters of the selection of a list of segments, one member per segment**, are those of the decorated words of
the segments. -/
theorem decoSelLetters_segSel {G : Type} : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G), l.length = ms.length →
    decoSelLetters lo P (segSel (R := R) l ms) = (segDecoWord P l).map fun t => lo t.1
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: l, m :: ms, h => by
      have ih := decoSelLetters_segSel l ms (by simpa using h)
      simp only [segSel, List.zipWith_cons_cons, catSels, decoSelLetters] at ih ⊢
      rw [ih]
      simp [segDecoWord, List.map_map, Function.comp_def]

variable {lo P} {ws : WordProgram}

/-- The letters of a labelled selection are the word at its address. -/
theorem decoSelLetters_labelled (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {a : ℕ}
    {l : List (ℕ × Bool × Bool × ℕ)} (hlab : segDecoWord P l = P.word a) {G : Type} (ms : List G)
    (hl : l.length = ms.length) :
    decoSelLetters lo P (segSel (R := R) l ms) = (ws.word a).map lo := by
  rw [decoSelLetters_segSel lo P l ms hl, hlab, ← hws, List.map_map]
  rfl

/-- The letters of a dual labelled selection are the word at its address. -/
theorem decoSelLetters_labelled_dual (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {a : ℕ}
    {l : List (ℕ × Bool × Bool × ℕ)} (hlab : segDecoWord P l = P.word a) {G : Type} (ms : List G)
    (hl : (dualSegs l).length = ms.length) :
    decoSelLetters lo P (segSel (R := R) (dualSegs l) ms) = (WordNode.dualWord (ws.word a)).map lo := by
  rw [decoSelLetters_segSel lo P _ ms hl, segDecoWord_dualSegs, hlab, ← hws]
  simp [WordNode.dualWord, List.map_reverse, List.map_map, DecoLetter.dual, Function.comp_def]

end Segs

/-! ## The letters of a recipe -/

section Pass

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The tables of a recipe carry the letters read by their entries** (Lemmas 14.34 and 14.37): at
every list-1 coupon, the
value of the table, at any input members and with the members of the segments of its target as output members, has the
letters read by the entry of the table. -/
def TablesLetters : Recipe → Prop
  | .coupon l s t => NT.listOne l = true → ∀ msIn : List AccTerm,
      LettersRead X ws P (.table l (ra s, false) (ra t, false))
        ((tabV l (ra s) (ra t) msIn ((segs (ra t)).map mem)).getD (.lit []))
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .comp f g => TablesLetters f ∧ TablesLetters g
  | .tensor f g => TablesLetters f ∧ TablesLetters g

/-- A coupon expression with an occurrence has a variable. -/
theorem one_le_nVars_couponExpr_of_occ {l s t : ℕ} {k : Fin R.signature.coupons} (hL : NT.listOne l = false)
    (hk : NT.occOf l (ws.word s) (ws.word t) = some k) : 0 < nVars (couponExpr NT ws l s t) := by
  cases hd : decoderLeg NT ws l t k with
  | none =>
      have hc : couponExpr NT ws l s t = occExpr k := by simp [couponExpr, hL, hk, hd]
      rw [hc]
      simp only [occExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      omega
  | some r =>
      have hc : couponExpr NT ws l s t = decoderExpr k r := by simp [couponExpr, hL, hk, hd]
      rw [hc]
      simp only [decoderExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      omega

/-- **The members threaded through a recipe have one member per target segment**, the creators read off the
decorations of their targets. -/
theorem length_memOut_creators : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r → CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
    ms.length = (r.segSrc segs ra).length →
    (memOut NT ws ra cutsAt segs cw cv r offW offV ms).length = (r.segTgt segs ra).length
  | .coupon l s t, offW, offV, ms, hW, hC, _ => by
      obtain ⟨hcw, hcv⟩ := hC
      cases hL : NT.listOne l
      · obtain ⟨-, -, h, -⟩ := hW
        obtain ⟨k, hk, -⟩ := h hL
        have e := hcv offV le_rfl (by
          have := one_le_nVars_couponExpr_of_occ NT ws hL hk
          show offV < offV + nVars (couponExpr NT ws l (ra s) (ra t))
          omega)
        simp only [cvAt, hL, and_self, ite_true] at e
        simp only [memOut, hL, hk, Bool.false_eq_true, ite_false, Expr.segTgt, e, List.length_map]
      · have hn := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
        have hw : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
            inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
          wordCount_couponExpr_listOne hL
        have e := hcw (offW + inWords NT ws l (ra s) (ra t)) (by omega) (by omega)
        simp only [cwAt, hL, and_self, ite_true] at e
        simp only [memOut, hL, ite_true, Expr.segTgt, e, List.length_map]
  | .identity _, _, _, _, _, _, hl => hl
  | .cup w, offW, _, _, _, hC, _ => by
      have e := hC.1 offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])
      simp only [cwAt, ite_true] at e
      simp [memOut, Expr.segTgt, dualSegs, e]
  | .cap _, _, _, _, _, _, _ => by simp [memOut, Expr.segTgt]
  | .comp f g, offW, offV, ms, hW, hC, hl => by
      obtain ⟨hWf, hWg, ht⟩ := hW
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      simp only [memOut, Expr.segTgt]
      exact length_memOut_creators g _ _ _ hWg hCg
        (by rw [length_memOut_creators f offW offV ms hWf hCf hl, length_eq_of_key ht])
  | .tensor f g, offW, offV, ms, hW, hC, hl => by
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      simp only [Expr.segSrc, List.length_append] at hl
      simp only [memOut, Expr.segTgt, List.length_append]
      rw [length_memOut_creators f _ _ _ hW.1 hCf (by simp [armIn]; omega),
        length_memOut_creators g _ _ _ hW.2 hCg (by simp; omega)]

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
include hws

/-- **The oracle values of a recipe carry the letters read by its word nodes**
(Lemmas 14.34 and 14.37), with the values of the
recipe at its word nodes read at any lists and frames: the tables by their letters, the read cups by the letters of the
segments of their words, the read caps by those of the segments of their two halves when they read slots, and nothing
elsewhere. -/
theorem passLetters (hcup : CupLetters X) (hcapL : CapLettersRead X) (leaf fr : ℕ → R.Perms)
    (O : ℕ → DecoSel R R.Perms) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), RecipeCapsRead ws ra rail X letterCup r →
      WordsOK NT ws ra cutsAt segs P X carries r → CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
      TablesLetters NT ws ra segs mem tabV P X r → ms.length = (r.segSrc segs ra).length →
      (∀ k, offW ≤ k → k < offW + wordCount (recipeC NT ws ra cutsAt r) →
        O k = (((passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms).lookup k).getD (.lit [])).map
          (AccTerm.eval leaf fr)) →
      LettersReadAt X ws P O (recipeC NT ws ra cutsAt r) offW
  | .coupon l s t, offW, offV, ms, _, _, hC, hT, _, hO => by
      cases hL : NT.listOne l
      · refine lettersAt_idOnly _ offW (idOnly_couponExpr_of_occ hL _ _) fun k h1 h2 => ?_
        rw [hO k h1 (by rw [← nWord_eq_wordCount]; exact h2)]
        simp [passTurns, hL, DecoSel.map, decoSelLetters]
      · have hwc := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
        have hwc' : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
            inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
          wordCount_couponExpr_listOne hL
        have e := hC.1 (offW + inWords NT ws l (ra s) (ra t)) (by omega) (by omega)
        simp only [cwAt, hL, and_self, ite_true] at e
        have hO0 : O (offW + inWords NT ws l (ra s) (ra t)) =
            ((tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t)))).getD (.lit [])).map
              (AccTerm.eval leaf fr) := by
          rw [hO _ (by omega) (by omega)]
          simp only [passTurns, hL, ite_true]
          cases tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) <;> simp
        have hOk : ∀ k, offW ≤ k → k < offW + wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) →
            k ≠ offW + inWords NT ws l (ra s) (ra t) → decoSelLetters X.letterOf P (O k) = [] := by
          intro k h1 h2 h3
          rw [hO k h1 h2]
          have hk : (k == offW + inWords NT ws l (ra s) (ra t)) = false := by simpa using h3
          simp only [passTurns, hL, ite_true]
          cases tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) <;>
            simp [List.lookup, hk, DecoSel.map, decoSelLetters]
        have hT' : LettersRead X ws P (.table l (ra s, false) (ra t, false))
            (O (offW + inWords NT ws l (ra s) (ra t))) := by
          refine (lettersRead_congr ?_).mpr (hT hL ms)
          rw [hO0, decoSelLetters_map, e]
        -- the table and the readers of its fresh outputs, after the readers of the read inputs
        have hTE : LettersReadAt X ws P O (tableExpr NT ws l (ra s) (ra t)) (offW + inWords NT ws l (ra s) (ra t)) := by
          cases hrd : freshReadOf NT ws l (ra s) (ra t) with
          | none =>
              rw [tableExpr_of_none hrd]
              exact hT'
          | some r =>
              have hwcT : wordCount (tableExpr NT ws l (ra s) (ra t)) = 1 + wordCount r := by
                rw [tableExpr_of_some hrd]; simp [wordCount]
              rw [tableExpr_of_some hrd]
              refine ⟨hT', lettersAt_idOnly _ _ (idOnly_of_isFreshLayer (isFreshLayer_freshReadOf hrd))
                fun k h1 h2 => hOk k (by simp only [nWord] at h1; omega) ?_ (by simp only [nWord] at h1; omega)⟩
              simp only [nWord, nWord_eq_wordCount] at h1 h2
              omega
        cases hi : inReadOf NT ws l (ra s) (ra t) with
        | none =>
            have hc : recipeC NT ws ra cutsAt (.coupon l s t) = tableExpr NT ws l (ra s) (ra t) :=
              couponExpr_of_noIn hL hi
            rw [hc]
            rw [inWords_of_none hi, Nat.add_zero] at hTE
            exact hTE
        | some ri =>
            have hc : recipeC NT ws ra cutsAt (.coupon l s t) = .comp ri (tableExpr NT ws l (ra s) (ra t)) :=
              couponExpr_of_in hL hi
            have hiw : inWords NT ws l (ra s) (ra t) = wordCount ri := by simp [inWords, hi]
            rw [hc]
            refine ⟨lettersAt_idOnly _ _ (idOnly_of_isFreshLayer (isFreshLayer_inReadOf hi)) fun k h1 h2 =>
              hOk k h1 ?_ ?_, ?_⟩
            · rw [nWord_eq_wordCount] at h2
              omega
            · rw [nWord_eq_wordCount] at h2
              omega
            · rw [nWord_eq_wordCount, ← hiw]
              exact hTE
  | .identity w, offW, offV, ms, _, _, _, _, _, hO => by
      refine lettersRead_identity _ ?_
      rw [hO offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])]
      simp [passTurns, DecoSel.map, decoSelLetters]
  | .cup w, offW, offV, ms, _, hW, hC, _, _, hO => by
      simp only [WordsOK] at hW
      have e := hC.1 offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])
      simp only [cwAt, ite_true] at e
      have hO0 : O offW = (segSel (segs (ra w) ++ dualSegs (segs (ra w))) (cw offW ++ (cw offW).reverse)).map
          (AccTerm.eval leaf fr) := by
        rw [hO offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])]
        simp [passTurns]
      have hl : (segs (ra w)).length = (cw offW).length := by rw [e, List.length_map]
      intro E ps hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨c, hc, rfl, -⟩ := hE
      rw [hcup _ c hc, hO0, decoSelLetters_map,
        decoSelLetters_segSel X.letterOf P _ _ (by simp [dualSegs, hl]), segDecoWord_append, List.map_append,
        ← decoSelLetters_segSel X.letterOf P _ _ hl,
        ← decoSelLetters_segSel X.letterOf P _ ((cw offW).reverse) (by simp [dualSegs, hl]),
        decoSelLetters_labelled hws hW _ hl, decoSelLetters_labelled_dual hws hW _ (by simp [dualSegs, hl]),
        List.map_append]
      rfl
  | .cap w, offW, offV, ms, hcr, hW, _, _, hl, hO => by
      simp only [RecipeCapsRead] at hcr
      have hOl := oracle_cutLayers NT ws ra cutsAt segs cw cv tabV rail leaf fr O w offW offV ms hO
      have hO' := oracle_cutCap_key NT ws ra cutsAt segs cw cv tabV rail leaf fr O w offW offV ms hO
      set ts := (cutsAt w).map Prod.snd
      have hc : recipeC NT ws ra cutsAt (.cap w) = cutCap (readLetterAt NT ws) (ra w) ts := rfl
      rw [hc]
      refine lettersAt_cutCap (readLetterAt NT ws) (ra w) O ts offW
        (fun k h1 h2 => by rw [hOl k h1 h2]; rfl) ?_
      cases hrw : railWord rail (portWordAt ws (ra w, false))
      swap
      · -- the genuine cap of a rail word reads no slot and has no oracle value
        simp only [hrw, ↓reduceIte] at hcr
        have hO0 : O (offW + 4 * ts.length) = .lit [] := by
          rw [hO']
          simp [hrw, DecoSel.map]
        intro E ps hE
        simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
        obtain ⟨c, hc, rfl, -⟩ := hE
        have h0 : (readSlots c).length = 0 := by
          have h := (show (turnCoords X letterCup ws (.cap (ra w, false))).length = 0 from hcr)
          rwa [turnCoords_cap_of hc] at h
        rw [hO0]
        exact (List.eq_nil_of_length_eq_zero (by rw [length_readLetters, h0])).symm
      · simp only [hrw, Bool.false_eq_true, ↓reduceIte] at hcr
        have hl' : ms.length = (segs (ra w)).length + (segs (ra w)).length := by
          simpa [Expr.segSrc, dualSegs] using hl
        have hO0 : O (offW + 4 * ts.length) = (segSel (dualSegs (segs (ra w)) ++ segs (ra w)) ms).map
            (AccTerm.eval leaf fr) := by
          rw [hO']
          simp [hrw]
        have hcapW := capLetters_of_read letterCup hcapL (q := (ra w, false)) hcr
        intro E ps hE
        simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
        obtain ⟨c, hc, rfl, -⟩ := hE
        rw [hcapW c hc, hO0, decoSelLetters_map,
          decoSelLetters_segSel X.letterOf P _ _ (by simp [dualSegs, hl']), segDecoWord_append, List.map_append,
          ← decoSelLetters_segSel X.letterOf P _ (ms.take (segs (ra w)).length) (by simp [dualSegs]; omega),
          ← decoSelLetters_segSel X.letterOf P _ (ms.drop (segs (ra w)).length) (by simp; omega),
          decoSelLetters_labelled_dual hws hW.1 _ (by simp [dualSegs]; omega),
          decoSelLetters_labelled hws hW.1 _ (by simp; omega), List.map_append]
        rfl
  | .comp f g, offW, offV, ms, hcr, hW, hC, hT, hl, hO => by
      obtain ⟨hWf, hWg, htyped⟩ := hW
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      have hcT : recipeC NT ws ra cutsAt (.comp f g) =
          .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      rw [hcT] at hO ⊢
      have wC : wordCount (CExpr.comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) =
          wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
      have kf := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV ms
      have kg := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g
        (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW offV ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut_creators NT ws ra cutsAt segs mem cw cv P X carries f offW offV ms hWf hCf hl,
          length_eq_of_key htyped]
      refine ⟨passLetters hcup hcapL leaf fr O f offW offV ms hcr.1 hWf hCf hT.1 hl fun k h1 h2 => ?_, ?_⟩
      · rw [hO k h1 (by rw [wC]; omega)]
        simp only [passTurns]
        rw [lookup_append_left_of _ _ k fun e he => by have := kg e he; omega]
      · rw [nWord_eq_wordCount]
        refine passLetters hcup hcapL leaf fr O g _ _ _ hcr.2 hWg hCg hT.2 hlg fun k h1 h2 => ?_
        rw [hO k (by omega) (by rw [wC]; omega)]
        simp only [passTurns]
        rw [lookup_append_right_of _ _ k fun e he => by have := kf e he; omega]
  | .tensor f g, offW, offV, ms, hcr, hW, hC, hT, hl, hO => by
      obtain ⟨hWf, hWg⟩ := hW
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      have hcT : recipeC NT ws ra cutsAt (.tensor f g) =
          .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      rw [hcT] at hO ⊢
      have wC : wordCount (CExpr.tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) =
          wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have kf := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV
        (armIn NT ws ra cutsAt segs f g offV ms)
      have kg := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g
        (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length)
      have hlf : (armIn NT ws ra cutsAt segs f g offV ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp; omega
      refine ⟨passLetters hcup hcapL leaf fr O f offW offV _ hcr.1 hWf hCf hT.1 hlf fun k h1 h2 => ?_, ?_⟩
      · rw [hO k h1 (by rw [wC]; omega)]
        simp only [passTurns]
        rw [lookup_append_left_of _ _ k fun e he => by have := kg e he; omega]
      · rw [nWord_eq_wordCount]
        refine passLetters hcup hcapL leaf fr O g _ _ _ hcr.2 hWg hCg hT.2 hlg fun k h1 h2 => ?_
        rw [hO k (by omega) (by rw [wC]; omega)]
        simp only [passTurns]
        rw [lookup_append_right_of _ _ k fun e he => by have := kf e he; omega]

end Pass

/-! ## The nodes of a state -/

section Nodes

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm) (rdOf : MacroState → ℕ × Bool → List Bool)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool) (carries : Fin R.signature.coupons → Bool)
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **Every node of a state carries its letters** (Lemmas 14.34 and 14.37): started with the decorations of its ports as
members and the oracle values of its recipe, a coupon node of an occurrence carries no value at its identities, and an
owner typed by segments from the empty word, its caps read off the rail words and its tables carrying the letters read
by their entries, carries the letters read by its word nodes; the run counts of the ports and the keys hold. -/
theorem nodeLetters (hcup : CupLetters X) (hcapL : CapLettersRead X) (p : MacroState) (v : MacroVertex)
    (hcoupon : ∀ l, v.1 = .inl l → NT.listOne l = false)
    (howner : ∀ recipe, v.1 = .inr recipe →
      RecipeCapsRead (compressWords progOf addrOf p) (raOf p) rail X letterCup recipe ∧
      WordsOK NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) (compressDeco progOf addrOf p) X
        carries recipe ∧
      recipe.segSrc (segsAt p) (raOf p) = [] ∧
      TablesLetters NT (compressWords progOf addrOf p) (raOf p) (segsAt p) (memOf p v) (tabVOf p v)
        (compressDeco progOf addrOf p) X recipe) :
    ElimLetters X (compressWords progOf addrOf p) (compressDeco progOf addrOf p)
      (fun e => segPairs (segsAt p (addrOf p e))) v.2
      (nodeW X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf)
        (nodePortsDeco addrOf segsAt memOf rdOf)
        (nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf)
          (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf) tabVOf rail) nodeCarried p v) := by
  set ws := compressWords progOf addrOf p with hws_def
  set P := compressDeco progOf addrOf p with hP_def
  have hws : ∀ a, (P.word a).map Prod.fst = ws.word a := fun a => word_eraseDecorated _ a
  -- the run counts of the ports
  have hlen : List.Forall₂ (fun q ms => ms.length = (segPairs (segsAt p (addrOf p q.1))).length) v.2
      (nodePortsDeco addrOf segsAt memOf rdOf p v) := by
    refine (forall₂_enterFrames (portSegsAt (segsAt p) (addrOf p)) (rdOf p) 0 v.2 _
      (forall₂_runsDeco (segsAt p) (addrOf p) (memOf p v) v.2)).imp fun q ms h => ?_
    rw [h, length_portSegsAt]
    simp [segPairs]
  obtain ⟨vk, row⟩ := v
  cases vk with
  | inl l =>
      have hL := hcoupon l rfl
      have hT : nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf)
          (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf) tabVOf rail p (.inl l, row) = [] := rfl
      refine ⟨hlen, ⟨?_, fun t ht => ?_⟩, ?_⟩
      · change ((nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt
          (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf) (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf)
          tabVOf rail p (.inl l, row)).map Prod.fst).Nodup
        rw [hT]
        exact List.nodup_nil
      · change t ∈ nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt
          (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf) (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf)
          tabVOf rail p (.inl l, row) at ht
        rw [hT] at ht
        exact absurd ht List.not_mem_nil
      have hO : ∀ k, valueW (nodeW X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf)
          (nodePortsDeco addrOf segsAt memOf rdOf) (nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt
            (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf)
            (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf) tabVOf rail) nodeCarried p (.inl l, row)) k =
            .lit [] := fun k => by
        simp only [valueW, nodeW, hT, List.lookup_nil, Option.getD_none]
      refine lettersAt_withReads _ _ _ _ row _ _ _ (fun k _ => by rw [hO k]; rfl) ?_
      refine lettersAt_idOnly _ 0 ?_ fun k _ _ => by rw [hO k]; rfl
      show IdOnly (nodeExpr NT T p.1.1 ws (addrOf p) (raOf p) (.inl l, row))
      unfold nodeExpr
      simp only [hL, Bool.false_eq_true, ↓reduceIte]
      split
      · exact idOnly_occExpr _
      · trivial
  | inr recipe =>
      obtain ⟨hcr, hW, hsrc, hTab⟩ := howner recipe rfl
      have hT : nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf)
          (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf) tabVOf rail p (.inr recipe, row) =
          passTurns NT ws (raOf p) (cutsAtOf p) (segsAt p)
            (cwAt NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) recipe 0)
            (cvAt NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) recipe 0)
            (tabVOf p (.inr recipe, row)) rail recipe 0 0 [] := rfl
      have hE : nodeExprC NT T p.1.1 ws (addrOf p) (raOf p) (cutCapsOf NT progOf addrOf raOf cutsAtOf p)
          (.inr recipe, row) = recipeC NT ws (raOf p) (cutsAtOf p) recipe := rfl
      have hkeys := passTurns_keys NT ws (raOf p) (cutsAtOf p) (segsAt p)
        (cwAt NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) recipe 0)
        (cvAt NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) recipe 0)
        (tabVOf p (.inr recipe, row)) rail recipe 0 0 []
      refine ⟨hlen, ⟨?_, fun t ht => ?_⟩, ?_⟩
      · show ((nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf)
          (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf) tabVOf rail p (.inr recipe, row)).map Prod.fst).Nodup
        rw [hT]
        exact passTurns_nodup NT ws (raOf p) (cutsAtOf p) (segsAt p) _ _ (tabVOf p (.inr recipe, row)) rail recipe
          0 0 []
      · have ht' : t ∈ passTurns NT ws (raOf p) (cutsAtOf p) (segsAt p)
            (cwAt NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) recipe 0)
            (cvAt NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) recipe 0)
            (tabVOf p (.inr recipe, row)) rail recipe 0 0 [] := by rw [← hT]; exact ht
        have := (hkeys t ht').2
        show t.1 < wordCount (withReads _ _ _ _ row _ (nodeExprC NT T p.1.1 ws (addrOf p) (raOf p)
          (cutCapsOf NT progOf addrOf raOf cutsAtOf p) (.inr recipe, row)))
        rw [hE]
        exact lt_of_lt_of_le (by simpa using this) (wordCount_le_withReads _ _ _ _ row _ _)
      · rw [lettersW_iff_nodeO (fun _ => (1 : R.Perms)) (fun _ => 1)]
        have hO : ∀ k, nodeO (fun _ => (1 : R.Perms)) (fun _ => 1) (nodeW X NT T progOf addrOf raOf
            (cutCapsOf NT progOf addrOf raOf cutsAtOf) (nodePortsDeco addrOf segsAt memOf rdOf)
            (nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf)
              (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf) tabVOf rail) nodeCarried p (.inr recipe, row)) k =
            (((passTurns NT ws (raOf p) (cutsAtOf p) (segsAt p)
              (cwAt NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) recipe 0)
              (cvAt NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) recipe 0)
              (tabVOf p (.inr recipe, row)) rail recipe 0 0 []).lookup k).getD (.lit [])).map
              (AccTerm.eval (fun _ => 1) (fun _ => 1)) := fun k => by
          rw [nodeO_eq_valueW]
          simp only [valueW, nodeW, hT]
        show LettersReadAt X ws P _ (withReads _ _ _ _ row _ (nodeExprC NT T p.1.1 ws (addrOf p) (raOf p)
          (cutCapsOf NT progOf addrOf raOf cutsAtOf p) (.inr recipe, row))) 0
        rw [hE]
        refine lettersAt_withReads _ _ _ _ row _ _ _ (fun k hk => ?_) ?_
        · rw [hO k, lookup_eq_none_of_keys (fun t ht => by have := (hkeys t ht).2; omega) hk]
          rfl
        · exact passLetters NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) _ _
            (tabVOf p (.inr recipe, row)) rail P X carries letterCup hws hcup hcapL _ _ _ recipe 0 0 [] hcr hW
            (creatorsAt_self NT ws (raOf p) (cutsAtOf p) (segsAt p) (memOf p (.inr recipe, row)) recipe) hTab
            (by rw [hsrc]; rfl) fun k _ _ => hO k

end Nodes

end SymPlGH.Record.Direct
