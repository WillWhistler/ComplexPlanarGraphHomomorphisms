module

public import SymPlGH.Even.Direct.Replay.ReplayTransportStart

/-!
# The word nodes of the readers of the read inputs of a table

Lemma 14.34 (a transport has a separate position at its current argument) and Lemma 14.34. Every piece
of the readers of the fresh or read pieces of a table is one word node: an identity, or an identity followed by a reader
(`wordCount_freshPiece`). So the readers of the read inputs of a table of list `1` have one word node per piece of the
spine of its source when they are present, and none otherwise (`inWords_eq_pieces`). Whether they are present is read
off the flags of the node tables at the numbers of the pieces of the spines of the source and the target
(`inReadsN`, `isSome_inReadOf`), so their word nodes are a number of these numbers (`inWordsN`, `inWords_eq_counts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **A piece of the readers of the pieces of a table is one word node.** -/
theorem wordCount_freshPiece (rl : Letter → Fin n) (ws : WordProgram) (b : Bool) (c : ℕ) :
    wordCount (freshPiece (S := S) rl ws b c) = 1 := by
  unfold freshPiece
  cases b <;> simp [wordCount]

/-- **The readers of the pieces of a word have one word node per piece.** -/
theorem wordCount_tensorList_freshPiece (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (fl : List Bool) (ps : List ℕ) (r : CExpr S), fl.length = ps.length →
      tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r → wordCount r = ps.length
  | [], [], _, _, h => by simp [tensorList] at h
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | [b], [c], r, _, h => by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, tensorList, Option.some.injEq] at h
      subst h
      simp [wordCount_freshPiece]
  | [_], _ :: _ :: _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], _, hl, _ => by simp at hl
  | b :: b' :: fl, c :: c' :: ps, r, hl, h => by
      simp only [List.zipWith_cons_cons] at h
      unfold tensorList at h
      cases hr' : tensorList (freshPiece rl ws b' c' :: List.zipWith (freshPiece rl ws) fl ps) with
      | none => rw [hr'] at h; simp at h
      | some r' =>
          rw [hr'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have ih := wordCount_tensorList_freshPiece rl ws (b' :: fl) (c' :: ps) r' (by simpa using hl)
            (by simp only [List.zipWith_cons_cons]; exact hr')
          simp only [wordCount, wordCount_freshPiece, ih, List.length_cons]
          omega

/-- **The readers of the read inputs of a table have one word node per piece of the spine of its source** when they
are present, and none otherwise. -/
theorem inWords_eq_pieces (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    inWords NT ws l s t = if (inReadOf NT ws l s t).isSome then (spinePieces ws s).length else 0 := by
  cases hi : inReadOf NT ws l s t with
  | none => simp [inWords, hi]
  | some ri =>
      obtain ⟨-, -, ht⟩ := inReadOf_some hi
      simp only [inWords, hi, Option.isSome_some, ↓reduceIte]
      exact wordCount_tensorList_freshPiece NT.readLetter ws _ _ ri (by simp [pieceInFlags]) ht

/-- A tensor list exists exactly when the list is nonempty. -/
theorem isSome_tensorList (cs : List (CExpr S)) : (tensorList cs).isSome = decide (cs ≠ []) := by
  by_cases h : cs = []
  · subst h
    rfl
  · simp only [ne_eq, h, not_false_eq_true, decide_true]
    exact Option.isSome_iff_ne_none.mpr (tensorList_ne_none cs h)

/-- A fresh read exists exactly when some piece flag is set and the spine is nonempty. -/
theorem isSome_freshReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    (freshReadOf NT ws l s t).isSome =
      ((pieceFlags NT ws l s t).any id && decide (0 < (spinePieces ws t).length)) := by
  unfold freshReadOf
  by_cases ha : (pieceFlags NT ws l s t).any id = true
  · have hne : pieceFlags NT ws l s t ≠ [] := fun h0 => by rw [h0] at ha; simp at ha
    simp only [ha, ↓reduceIte, Bool.true_and, isSome_tensorList, ne_eq, List.zipWith_eq_nil_iff, hne,
      false_or, List.length_pos_iff]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_and]

/-- **Whether a table of list `1` reads its inputs, from numbers**: at the numbers `ns` and `nt` of the pieces of the
spines of its source and its target, some piece of its target is fresh, its target has a piece, and some piece of its
source is read. -/
def inReadsN (NT : NodeTables S) (l ns nt : ℕ) : Bool :=
  (NT.freshFlags l ns nt).any id && decide (0 < nt) &&
    ((List.range ns).map fun j => (NT.inFlags l ns nt).getD j false).any id

/-- **The word nodes of the readers of the read inputs of a table of list `1`, from numbers**: one per piece of the
spine of its source when it reads its inputs. -/
def inWordsN (NT : NodeTables S) (l ns nt : ℕ) : ℕ := if inReadsN NT l ns nt then ns else 0

/-- **A table of list `1` reads its inputs as the numbers of the pieces of its spines say.** -/
theorem isSome_inReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    (inReadOf NT ws l s t).isSome = inReadsN NT l (spinePieces ws s).length (spinePieces ws t).length := by
  have hf := isSome_freshReadOf NT ws l s t
  have hr : inReadsN NT l (spinePieces ws s).length (spinePieces ws t).length =
      ((freshReadOf NT ws l s t).isSome && (pieceInFlags NT ws l s t).any id) := by
    rw [hf]
    rfl
  rw [hr]
  unfold inReadOf
  cases hfr : freshReadOf NT ws l s t with
  | none => rfl
  | some _ =>
      simp only [Option.isSome_some, Bool.true_and]
      by_cases ha : (pieceInFlags NT ws l s t).any id = true
      · have hne : pieceInFlags NT ws l s t ≠ [] := fun h0 => by rw [h0] at ha; simp at ha
        have hs : spinePieces ws s ≠ [] := fun h0 => hne (by simp [pieceInFlags, h0])
        simp only [ha, ↓reduceIte, isSome_tensorList, ne_eq, List.zipWith_eq_nil_iff, hne, hs, or_self,
          not_false_eq_true, decide_true]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]

/-- **The word nodes of the readers of the read inputs of a table of list `1` are a number of the numbers of the
pieces of its spines.** -/
theorem inWords_eq_counts (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    inWords NT ws l s t = inWordsN NT l (spinePieces ws s).length (spinePieces ws t).length := by
  rw [inWords_eq_pieces, isSome_inReadOf]
  rfl

end SymPlGH.Record.Direct
