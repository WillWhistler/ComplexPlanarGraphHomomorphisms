module

public import SymPlGH.Even.Direct.EndRoute
public import SymPlGH.Even.Direct.RailWordProgram
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# The pieces of the joins of a recipe by a fold over its tokens

See Lemma 14.34. Each list exposed by a subrecipe consists of intervals of leaf lists: a leaf supplies a
constant number, a tensor concatenates, and a composite keeps the outer lists and consumes the middle lists. The runs of
the source and target ends and the pieces of the joins of a recipe are computed by one fold over its postfix tokens with
a stack of the completed subrecipes (`jstep`, `foldl_jstep_serialize`, `joinPieces_eq_fold`). The leaf data read the
words only through the number of letters off the rails of a word and of a prefix of a word (`retBefore_eq_ctx`,
`length_retained_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-- The runs of the source ends, of the target ends, and the pieces of the joins of a subrecipe. -/
abbrev JTriple := List Run × List Run × List Piece

/-- The leaf recipe of a token. -/
def leafExpr (t : Token) : Expr :=
  match t.1 with
  | 0 => .coupon t.2.1 t.2.2.1 t.2.2.2
  | 1 => .identity t.2.1
  | 2 => .cup t.2.1
  | _ => .cap t.2.1

/-- **The combination of two subrecipes** at a composite (tag `4`) or a tensor. -/
def combineT (tag : ℕ) (f g : JTriple) : JTriple :=
  if tag = 4 then (f.1, g.2.1, f.2.2 ++ g.2.2 ++ pairRuns f.2.1 g.1 ++ pairRuns g.1 f.2.1)
  else (f.1 ++ g.1, f.2.1 ++ g.2.1, f.2.2 ++ g.2.2)

/-- **One token of the fold**: a leaf pushes its data, a composite or a tensor combines the two last subrecipes. -/
def jstep (leaf : Token → JTriple) (st : List JTriple) (t : Token) : List JTriple :=
  if t.1 ≤ 3 then leaf t :: st else
    match st with
    | g :: f :: rest => combineT t.1 f g :: rest
    | _ => st

section Fold

variable (ws : WordProgram) (rail : Letter → Bool) {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  (TP : TablePieces listOne tsrc) (r0 : Expr)

/-- The data of a subrecipe. -/
def jTriple (e : Expr) : JTriple :=
  (Expr.srcRuns ws rail r0 e, Expr.tgtRuns ws rail r0 e, Expr.joinPieces ws rail TP r0 e)

/-- The data of the leaf of a token. -/
def leafTriple (t : Token) : JTriple := jTriple ws rail TP r0 (leafExpr t)

/-- **The fold over the tokens of a subrecipe pushes its data.** -/
theorem foldl_jstep_serialize : ∀ (e : Expr) (rest : List Token) (st : List JTriple),
    (e.serialize ++ rest).foldl (jstep (leafTriple ws rail TP r0)) st =
      rest.foldl (jstep (leafTriple ws rail TP r0)) (jTriple ws rail TP r0 e :: st)
  | .coupon _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f g, rest, st => by
      rw [Expr.serialize, List.append_assoc, List.append_assoc, foldl_jstep_serialize f, foldl_jstep_serialize g,
        List.singleton_append, List.foldl_cons]
      rfl
  | .tensor f g, rest, st => by
      rw [Expr.serialize, List.append_assoc, List.append_assoc, foldl_jstep_serialize f, foldl_jstep_serialize g,
        List.singleton_append, List.foldl_cons]
      rfl

/-- **The pieces of the joins of a recipe from the fold over its tokens.** -/
theorem joinPieces_eq_fold :
    Expr.joinPieces ws rail TP r0 r0 =
      ((r0.serialize.foldl (jstep (leafTriple ws rail TP r0)) []).headD ([], [], [])).2.2 := by
  have h := foldl_jstep_serialize ws rail TP r0 r0 [] []
  rw [List.append_nil] at h
  rw [h]
  rfl

end Fold

/-! ## The leaf data from counts -/

section Ctx

variable {ws : WordProgram} {rail : Letter → Bool}

/-- The base of an address is the number of off-rail letters of the earlier addresses. -/
theorem baseOf_eq_sum (ws : WordProgram) (rail : Letter → Bool) : ∀ (as : List ℕ) (w : ℕ),
    Expr.baseOf ws rail as w = ((as.take (as.idxOf w)).map fun a => (ws.word a).countP fun c => !rail c).sum
  | [], _ => rfl
  | a :: as, w => by
      rw [Expr.baseOf, List.idxOf_cons]
      by_cases h : a = w
      · subst h
        simp
      · have hb : (a == w) = false := by simpa using h
        rw [ite_eq_right h, hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.take_succ_cons, List.map_cons, List.sum_cons, baseOf_eq_sum ws rail as w]

/-- **The number of letters off the rails before a place, from counts.** -/
theorem retBefore_eq_ctx (hrail : ∀ a, rail (dualLetter a) = rail a) (r0 : Expr) (w j : ℕ) :
    Expr.retBefore ws rail r0 w j =
      ((r0.addresses.take (r0.addresses.idxOf w)).map fun a => (countsOf (railDeco rail ws)).getD a 0).sum +
        prefOff (railDeco rail ws) w j := by
  unfold Expr.retBefore
  rw [baseOf_eq_sum, prefOff_eq hrail]
  congr 2
  refine List.map_congr_left fun a _ => ?_
  rw [countsOf_railDeco hrail]

/-- **The number of letters off the rails of a recipe, from counts.** -/
theorem length_retained_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (r0 : Expr) :
    (Expr.retained ws rail r0).length = (r0.addresses.map fun a => (countsOf (railDeco rail ws)).getD a 0).sum := by
  rw [Expr.retained_eq, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [Expr.length_offLetters, countsOf_railDeco hrail]

end Ctx

/-! ## The leaf data from a context -/

/-- **The context of the fold**: the program with the off-rail labels, the lengths of the words, the counts of the
letters off the rails, the addresses of the recipe, and the number of letters off the rails of the recipe. -/
abbrev JCtx := DecoProgram × List ℕ × List ℕ × List ℕ × ℕ

namespace JCtx

variable (c : JCtx)

/-- The number of letters off the rails in the words before the first occurrence of an address. -/
def base (w : ℕ) : ℕ := ((c.2.2.2.1.take (c.2.2.2.1.idxOf w)).map fun a => c.2.2.1.getD a 0).sum
/-- The number of letters off the rails before a place. -/
def rb (w j : ℕ) : ℕ := c.base w + prefOff c.1 w j
/-- The number of letters off the rails of a word. -/
def cnt (w : ℕ) : ℕ := c.2.2.1.getD w 0
/-- The length of a word. -/
def len (w : ℕ) : ℕ := c.2.1.getD w 0
/-- The number of letters off the rails of the recipe. -/
def nret : ℕ := c.2.2.2.2

end JCtx

/-- The piece of two corresponding intervals of words, from a context. -/
def corrC (c : JCtx) (X Y t s a b L : ℕ) (rv : Bool) : Piece :=
  (X + c.rb t a, Y + c.rb s b, c.rb t (a + L) - c.rb t a, rv)

/-- The pieces on the ends of a piece of a table between the words at `s` and `t`, from a context. -/
def tablePieceEndsC (c : JCtx) (s t : ℕ) (p : Piece) : List Piece :=
  [corrC c 0 c.nret t s (clipPiece (c.len t) 0 (c.len s) p).1 (clipPiece (c.len t) 0 (c.len s) p).2.1
      (clipPiece (c.len t) 0 (c.len s) p).2.2.1 (clipPiece (c.len t) 0 (c.len s) p).2.2.2,
    corrC c c.nret 0 s t (clipPiece (c.len t) 0 (c.len s) p).2.1 (clipPiece (c.len t) 0 (c.len s) p).1
      (clipPiece (c.len t) 0 (c.len s) p).2.2.1 (clipPiece (c.len t) 0 (c.len s) p).2.2.2,
    corrC c 0 0 t t (clipPiece (c.len t) (c.len s) (c.len s + c.len t) p).1
      ((clipPiece (c.len t) (c.len s) (c.len s + c.len t) p).2.1 - c.len s)
      (clipPiece (c.len t) (c.len s) (c.len s + c.len t) p).2.2.1
      (clipPiece (c.len t) (c.len s) (c.len s + c.len t) p).2.2.2]

/-- **The data of the leaf of a token, from a context.** -/
def leafC (pieces : ℕ → ℕ → ℕ → List Piece) (listOne : ℕ → Bool) (c : JCtx) (t : Token) : JTriple :=
  match t.1 with
  | 0 => ([(c.rb t.2.2.1 0, c.cnt t.2.2.1, false)], [(c.nret + c.rb t.2.2.2 0, c.cnt t.2.2.2, false)],
      if listOne t.2.1 then (pieces t.2.1 (c.len t.2.2.1) (c.len t.2.2.2)).flatMap (tablePieceEndsC c t.2.2.1 t.2.2.2)
      else [])
  | 1 => ([(c.rb t.2.1 0, c.cnt t.2.1, false)], [(c.nret + c.rb t.2.1 0, c.cnt t.2.1, false)], [])
  | 2 => ([], [(c.nret + c.rb t.2.1 0, c.cnt t.2.1, false), (c.rb t.2.1 0, c.cnt t.2.1, true)], [])
  | _ => ([(c.nret + c.rb t.2.1 0, c.cnt t.2.1, true), (c.rb t.2.1 0, c.cnt t.2.1, false)], [], [])

/-- **The context of a recipe.** -/
def ctxOf (rail : Letter → Bool) (ws : WordProgram) (r0 : Expr) : JCtx :=
  (railDeco rail ws, CoreProg.wordLens ws, countsOf (railDeco rail ws), r0.addresses,
    (r0.addresses.map fun a => (countsOf (railDeco rail ws)).getD a 0).sum)

section CtxLeaf

variable {ws : WordProgram} {rail : Letter → Bool} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  (TP : TablePieces listOne tsrc) (r0 : Expr)

/-- The retained count of the owner context is the retained count of the recipe. -/
theorem ctx_rb (hrail : ∀ a, rail (dualLetter a) = rail a) (w j : ℕ) :
    (ctxOf rail ws r0).rb w j = Expr.retBefore ws rail r0 w j := by
  rw [retBefore_eq_ctx hrail]
  rfl

/-- The count of the owner context is the off-rail count of the word. -/
theorem ctx_cnt (hrail : ∀ a, rail (dualLetter a) = rail a) (w : ℕ) :
    (ctxOf rail ws r0).cnt w = (ws.word w).countP fun c => !rail c := countsOf_railDeco hrail ws w

/-- The length of the owner context is the length of the word. -/
theorem ctx_len (w : ℕ) : (ctxOf rail ws r0).len w = (ws.word w).length := (CoreProg.word_length ws w).symm

/-- The retained total of the owner context is the retained count of the recipe. -/
theorem ctx_nret (hrail : ∀ a, rail (dualLetter a) = rail a) :
    (ctxOf rail ws r0).nret = (Expr.retained ws rail r0).length := (length_retained_eq hrail r0).symm

/-- **The leaf data from the context of the recipe are the leaf data.** -/
theorem leafC_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (t : Token) :
    leafC TP.pieces listOne (ctxOf rail ws r0) t = leafTriple ws rail TP r0 t := by
  obtain ⟨k, a, b, d⟩ := t
  have hrb := ctx_rb (ws := ws) r0 hrail
  have hc := ctx_cnt (ws := ws) r0 hrail
  have hl := ctx_len (ws := ws) (rail := rail) r0
  have hn := ctx_nret (ws := ws) r0 hrail
  unfold leafTriple jTriple leafExpr leafC
  rcases k with _ | _ | _ | k
  · simp only [Expr.srcRuns, Expr.tgtRuns, Expr.joinPieces, Expr.tableEndPieces, hrb, hc, hl, hn]
    congr 2
    split_ifs
    · congr 1
      funext p
      unfold tablePieceEndsC Expr.tablePieceEnds corrC Expr.corrPiece Expr.inClip Expr.outClip
      simp only [hrb, hl, hn]
    · rfl
  · simp only [Expr.srcRuns, Expr.tgtRuns, Expr.joinPieces, hrb, hc, hn]
  · simp only [Expr.srcRuns, Expr.tgtRuns, Expr.joinPieces, hrb, hc, hn]
  · simp only [Expr.srcRuns, Expr.tgtRuns, Expr.joinPieces, hrb, hc, hn]

/-- **The pieces of the joins of a recipe from the fold with the context.** -/
theorem joinPieces_eq_foldC (hrail : ∀ a, rail (dualLetter a) = rail a) :
    Expr.joinPieces ws rail TP r0 r0 =
      ((r0.serialize.foldl (jstep (leafC TP.pieces listOne (ctxOf rail ws r0))) []).headD ([], [], [])).2.2 := by
  have h : leafC TP.pieces listOne (ctxOf rail ws r0) = leafTriple ws rail TP r0 := funext (leafC_eq TP r0 hrail)
  rw [joinPieces_eq_fold, h]

end CtxLeaf

end SymPlGH.Record.Direct
