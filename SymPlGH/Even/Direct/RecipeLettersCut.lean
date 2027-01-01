module

public import SymPlGH.Even.Direct.OwnerRecipe
public import SymPlGH.Even.Direct.OwnerCuts
public import SymPlGH.Even.Direct.OwnerReads

/-!
# The letters of a compiled recipe with the readers of its cuts

Lemma 14.34 (the compiled caps of the circles, cut at their first read and
read there).

A compiled recipe typed by segments carries the letters of its segments, also when its caps carry the readers of their
cuts (`letters_recipeC_cuts`, extending `letters_recipeC`): the readers of the fresh outputs and of the read inputs of a
table pass the letters of its words (`letters_freshPieces`, `letters_couponExpr_table`), and a compiled cap reads the
dual word and the word of its cap and passes the letters of every read layer (`letters_cutCap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Letters

variable (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- **The readers of the pieces of a word pass its letters and are typed**, when every read piece is one letter read
at its letter. -/
theorem letters_freshPieces (rl : Letter → Fin R.letters) (hrl : ∀ a, rl a = X.letterOf a) :
    ∀ (fl : List Bool) (ps : List ℕ), fl.length = ps.length →
      (∀ j c, ps[j]? = some c → fl.getD j false = true → (ws.word c).length = 1) →
      ∀ r, tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r →
        inLettersC X ws r = (ps.flatMap ws.word).map X.letterOf ∧
          outLettersC X ws r = (ps.flatMap ws.word).map X.letterOf ∧ LetTyped X ws r
  | [], [], _, _, r, h => by simp [tensorList] at h
  | b :: fl, c :: ps, hl, hone, r, h => by
      have piece : inLettersC X ws (freshPiece rl ws b c) = (ws.word c).map X.letterOf ∧
          outLettersC X ws (freshPiece rl ws b c) = (ws.word c).map X.letterOf ∧
          LetTyped X ws (freshPiece rl ws b c) := by
        unfold freshPiece
        cases b
        · exact ⟨by simp [inLettersC, portWordAt], by simp [outLettersC, portWordAt], trivial⟩
        · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hone 0 c rfl rfl)
          simp only [↓reduceIte, hx, List.headD_cons, hrl]
          exact ⟨by simp [inLettersC, portWordAt, hx], by simp [outLettersC],
            ⟨trivial, trivial, by simp [outLettersC, inLettersC, portWordAt, hx]⟩⟩
      cases ps with
      | nil =>
          cases fl with
          | nil =>
              simp only [List.zipWith_cons_cons, List.zipWith_nil_left, tensorList, Option.some.injEq] at h
              subst h
              simpa using piece
          | cons _ _ => simp at hl
      | cons c' ps' =>
          cases fl with
          | nil => simp at hl
          | cons b' fl' =>
              simp only [List.zipWith_cons_cons] at h
              unfold tensorList at h
              cases hr : tensorList (freshPiece rl ws b' c' :: List.zipWith (freshPiece rl ws) fl' ps') with
              | none => rw [hr] at h; simp at h
              | some r' =>
                  rw [hr] at h
                  simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  have ih := letters_freshPieces rl hrl (b' :: fl') (c' :: ps') (by simpa using hl)
                    (fun j c₀ hj hf => hone (j + 1) c₀ (by simpa using hj) (by simpa using hf)) r'
                    (by simp only [List.zipWith_cons_cons]; exact hr)
                  refine ⟨?_, ?_, piece.2.2, ih.2.2⟩
                  · show inLettersC X ws (freshPiece rl ws b c) ++ inLettersC X ws r' = _
                    rw [piece.1, ih.1]
                    simp
                  · show outLettersC X ws (freshPiece rl ws b c) ++ outLettersC X ws r' = _
                    rw [piece.2.1, ih.2.1]
                    simp
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl

/-- **A compiled cap passes the letters of its read layers and is typed** (Lemma 14.34): it reads the dual word and the
word of its cap and writes nothing, when the pieces of every cut make up the word and its letter is read at its
letter. -/
theorem letters_cutCap (letter : ℕ × Bool → Fin R.letters) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, ∃ x, ws.word t.2.1 = [x] ∧ ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word A ∧
      letter (t.2.1, false) = X.letterOf x) →
      inLettersC X ws (cutCap letter A ts) = (WordNode.dualWord (ws.word A) ++ ws.word A).map X.letterOf ∧
        outLettersC X ws (cutCap letter A ts) = [] ∧ LetTyped X ws (cutCap letter A ts)
  | [], _ => ⟨by simp [cutCap, inLettersC, portWordAt], rfl, trivial⟩
  | t :: ts, hts => by
      obtain ⟨x, hx, hW, hlx⟩ := hts t List.mem_cons_self
      have ih := letters_cutCap letter A ts fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
      have hlay : outLettersC X ws (cutLayer (letter (t.2.1, false)) A t) =
          (WordNode.dualWord (ws.word A) ++ ws.word A).map X.letterOf := by
        simp [cutLayer, readPiece, outLettersC, portWordAt, ← hW, hlx]
      refine ⟨by simp [cutCap, cutLayer, readPiece, inLettersC, portWordAt, ← hW, hx], ih.2.1, ?_, ih.2.2,
        hlay.trans ih.1.symm⟩
      exact ⟨trivial, letTyped_readPiece X ws _ _ (by simp [portWordAt, hx, hlx])⟩

end Letters

section Coupons

variable (NT : NodeTables R.signature) (ws : WordProgram) (P : DecoProgram) (X : CompressedExpansion R.signature)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **A table of list `1` with the readers of its fresh outputs and of its read inputs passes the letters of its words
and is typed**, when its fresh and read pieces are one letter each and the readers read the letters. -/
theorem letters_couponExpr_table (hrl : ∀ a, NT.readLetter a = X.letterOf a) {l a b : ℕ} (hL : NT.listOne l = true)
    (hF : FreshAligned NT ws P segs l a b) :
    inLettersC X ws (couponExpr NT ws l a b) = (ws.word a).map X.letterOf ∧
      outLettersC X ws (couponExpr NT ws l a b) = (ws.word b).map X.letterOf ∧
      LetTyped X ws (couponExpr NT ws l a b) := by
  have htab : inLettersC X ws (tableExpr NT ws l a b) = (ws.word a).map X.letterOf ∧
      outLettersC X ws (tableExpr NT ws l a b) = (ws.word b).map X.letterOf ∧
      LetTyped X ws (tableExpr NT ws l a b) := by
    unfold tableExpr
    cases hr : freshReadOf NT ws l a b with
    | none => exact ⟨by simp [inLettersC, portWordAt], by simp [outLettersC, portWordAt], trivial⟩
    | some r =>
        have h := letters_freshPieces X ws NT.readLetter hrl (pieceFlags NT ws l a b) (spinePieces ws b) hF.flags
          hF.piece r (freshReadOf_some hr).2
        rw [flatMap_spinePieces] at h
        exact ⟨by simp [inLettersC, portWordAt], h.2.1, trivial, h.2.2,
          by rw [h.1]; simp [outLettersC, portWordAt]⟩
  unfold couponExpr
  simp only [hL, ↓reduceIte]
  cases hi : inReadOf NT ws l a b with
  | none => exact htab
  | some ri =>
      have hlen : (pieceInFlags NT ws l a b).length = (spinePieces ws a).length := by simp [pieceInFlags]
      have h := letters_freshPieces X ws NT.readLetter hrl (pieceInFlags NT ws l a b) (spinePieces ws a) hlen
        (hF.inPiece (by rw [hi]; rfl)) ri (inReadOf_some hi).2.2
      rw [flatMap_spinePieces] at h
      exact ⟨h.1, htab.2.1, h.2.2, htab.2.2, h.2.1.trans htab.1.symm⟩

end Coupons

section Recipes

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram) (X : CompressedExpansion R.signature)
  (carries : Fin R.signature.coupons → Bool)

/-- **The pieces of a cut make up the word of its cap** (Lemma 14.34): the prefix, the cut letter and the suffix of a
word typed by segments, the cut letter one letter. -/
theorem cutPieces_of_wordsOK (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {w : ℕ}
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.cap w)) :
    ∀ c ∈ cutsAt w, ∃ x, ws.word c.2.2.1 = [x] ∧ ws.word c.2.1 ++ ([x] ++ ws.word c.2.2.2) = ws.word (ra w) := by
  intro c hc
  obtain ⟨hword, hcuts⟩ := hW
  obtain ⟨hlt, hpre, hlet, hsuf, hone⟩ := hcuts c hc
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hone
  refine ⟨t.1, by rw [← hws, ht]; rfl, ?_⟩
  have hsplit : segs (ra w) = (segs (ra w)).take c.1 ++ ([(segs (ra w)).getD c.1 (0, false, false, 0)] ++
      (segs (ra w)).drop (c.1 + 1)) := by
    rw [List.getD_eq_getElem _ _ hlt, List.singleton_append, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hseg := congrArg (segDecoWord P) hsplit
  rw [segDecoWord_append, segDecoWord_append, hpre, hlet, hsuf, hword, ht] at hseg
  have hm := congrArg (List.map Prod.fst) hseg
  simp only [List.map_append, List.map_cons, List.map_nil, hws] at hm
  exact hm.symm

/-- **A compiled recipe typed by segments carries the letters of its segments, also with the readers of its cuts**
(Lemma 14.34): its input letters are those of the decorated word of its source segments, its output letters those of its
target segments, and it is typed by letters. -/
theorem letters_recipeC_cuts (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) :
    ∀ r : Recipe, WordsOK NT ws ra cutsAt segs P X carries r →
      inLettersC X ws (recipeC NT ws ra cutsAt r) = (segDecoWord P (r.segSrc segs ra)).map
        (fun t => X.letterOf t.1) ∧
        outLettersC X ws (recipeC NT ws ra cutsAt r) = (segDecoWord P (r.segTgt segs ra)).map
          (fun t => X.letterOf t.1) ∧
        LetTyped X ws (recipeC NT ws ra cutsAt r)
  | .coupon l s t, hW => by
      have hc : inLettersC X ws (couponExpr NT ws l (ra s) (ra t)) = (ws.word (ra s)).map X.letterOf ∧
          outLettersC X ws (couponExpr NT ws l (ra s) (ra t)) = (ws.word (ra t)).map X.letterOf ∧
          LetTyped X ws (couponExpr NT ws l (ra s) (ra t)) := by
        cases hL : NT.listOne l
        · obtain ⟨k, hk, hin, hout, -⟩ := hW.2.2.1 hL
          exact letters_couponExpr_occ NT ws X hL hk hin hout
        · exact letters_couponExpr_table NT ws P X segs hrl hL (hW.2.2.2 hL)
      obtain ⟨h1, h2, h3⟩ := hc
      refine ⟨?_, ?_, h3⟩
      · rw [show recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) from rfl, h1,
          show (Expr.coupon l s t).segSrc segs ra = segs (ra s) from rfl, hW.1, ← hws, List.map_map]
        rfl
      · rw [show recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) from rfl, h2,
          show (Expr.coupon l s t).segTgt segs ra = segs (ra t) from rfl, hW.2.1, ← hws, List.map_map]
        rfl
  | .identity w, hW => by
      have e : (segDecoWord P (segs (ra w))).map (fun t => X.letterOf t.1) = (ws.word (ra w)).map X.letterOf := by
        rw [show segDecoWord P (segs (ra w)) = P.word (ra w) from hW, ← hws, List.map_map]
        rfl
      refine ⟨?_, ?_, trivial⟩
      · show (portWordAt ws (ra w, false)).map X.letterOf = _
        rw [show (Expr.identity w).segSrc segs ra = segs (ra w) from rfl, e]
        simp [portWordAt]
      · show (portWordAt ws (ra w, false)).map X.letterOf = _
        rw [show (Expr.identity w).segTgt segs ra = segs (ra w) from rfl, e]
        simp [portWordAt]
  | .cup w, hW => by
      have e : (segDecoWord P (segs (ra w))).map (fun t => X.letterOf t.1) = (ws.word (ra w)).map X.letterOf := by
        rw [show segDecoWord P (segs (ra w)) = P.word (ra w) from hW, ← hws, List.map_map]
        rfl
      refine ⟨rfl, ?_, trivial⟩
      show ((portWordAt ws (ra w, false) ++ WordNode.dualWord (portWordAt ws (ra w, false))).map X.letterOf) = _
      rw [show (Expr.cup w).segTgt segs ra = segs (ra w) ++ dualSegs (segs (ra w)) from rfl, segDecoWord_append]
      simp only [List.map_append]
      rw [letters_segDecoWord_dualSegs, e, show segDecoWord P (segs (ra w)) = P.word (ra w) from hW, hws]
      simp [portWordAt]
  | .cap w, hW => by
      have e : (segDecoWord P (segs (ra w))).map (fun t => X.letterOf t.1) = (ws.word (ra w)).map X.letterOf := by
        rw [show segDecoWord P (segs (ra w)) = P.word (ra w) from hW.1, ← hws, List.map_map]
        rfl
      have hts : ∀ t ∈ (cutsAt w).map Prod.snd, ∃ x, ws.word t.2.1 = [x] ∧
          ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word (ra w) ∧
          readLetterAt NT ws (t.2.1, false) = X.letterOf x := by
        intro t ht
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        obtain ⟨x, hx, hw⟩ := cutPieces_of_wordsOK NT ws ra cutsAt segs P X carries hws hW c hc
        exact ⟨x, hx, hw, by simp [readLetterAt, portWordAt, hx, hrl]⟩
      obtain ⟨hi, ho, ht⟩ := letters_cutCap X ws (readLetterAt NT ws) (ra w) _ hts
      refine ⟨?_, ho, ht⟩
      rw [show recipeC NT ws ra cutsAt (.cap w) = cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)
        from rfl, hi, show (Expr.cap w).segSrc segs ra = dualSegs (segs (ra w)) ++ segs (ra w) from rfl,
        segDecoWord_append, List.map_append, List.map_append, letters_segDecoWord_dualSegs, e,
        show segDecoWord P (segs (ra w)) = P.word (ra w) from hW.1, hws]
  | .comp f g, hW => by
      obtain ⟨hWf, hWg, hkey⟩ := hW
      obtain ⟨fi, fo, ft⟩ := letters_recipeC_cuts hws hrl f hWf
      obtain ⟨gi, go, gt⟩ := letters_recipeC_cuts hws hrl g hWg
      refine ⟨fi, go, ft, gt, ?_⟩
      show outLettersC X ws (recipeC NT ws ra cutsAt f) = inLettersC X ws (recipeC NT ws ra cutsAt g)
      rw [fo, gi, segDecoWord_congr_key P hkey]
  | .tensor f g, hW => by
      obtain ⟨hWf, hWg⟩ := hW
      obtain ⟨fi, fo, ft⟩ := letters_recipeC_cuts hws hrl f hWf
      obtain ⟨gi, go, gt⟩ := letters_recipeC_cuts hws hrl g hWg
      refine ⟨?_, ?_, ft, gt⟩
      · show inLettersC X ws (recipeC NT ws ra cutsAt f) ++ inLettersC X ws (recipeC NT ws ra cutsAt g) = _
        rw [fi, gi, show (Expr.tensor f g).segSrc segs ra = f.segSrc segs ra ++ g.segSrc segs ra from rfl,
          segDecoWord_append, List.map_append]
      · show outLettersC X ws (recipeC NT ws ra cutsAt f) ++ outLettersC X ws (recipeC NT ws ra cutsAt g) = _
        rw [fo, go, show (Expr.tensor f g).segTgt segs ra = f.segTgt segs ra ++ g.segTgt segs ra from rfl,
          segDecoWord_append, List.map_append]

end Recipes

end SymPlGH.Record.Direct
