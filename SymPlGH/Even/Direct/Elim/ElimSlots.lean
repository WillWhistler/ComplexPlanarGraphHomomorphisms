module

public import SymPlGH.Even.Direct.Elim.ElimTyped
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
/-!
# The lifts of the turn coordinates along the elimination

Lemma 14.37, at the typed datum (Lemmas 13.25 and 14.37): every letter of an oracle
value is read at the lift of its own turn coordinate.

The lifts of the turn coordinates of an expression (`slotLiftsC`) are, word node by word node, those of the word node
read at its right lift (`slotLiftsC_eq_zipWith`, over the word nodes `wordNodesC`). So the moves of the elimination move
them as they move the right lifts of the word nodes (`slotLift_rotNodeW_cup`, `slotLift_rotNodeW_old`,
`slotLift_rotNodeW_cap`, `slotLift_capNodeW_old`, `slotLift_capNodeW_cap`, `slotLift_tensorW_left`,
`slotLift_tensorW_right`). The readers of a read cup or of a read cap read every letter of its word at the lift before
the letter (`posLifts`, `nodeSlotLifts_readCup`, `nodeSlotLifts_readCap`).

A selection with its members read as twists is typed at the lifts of its letters (`TypedSelLH`) by the clauses of
`TypedSelL` (`typedSelL_iff_map`). A selection typed at a lift is typed at the lifts before its letters from that lift
(`typedSelLH_of_typedSelH`), a reference of empty word typing its port at every lift (`typesPort_of_word_nil`). At a
word of permutation `1`, as the word of a read cup or of a read cap, these are the lifts before the letters of the word
read at the lift (`typedSelLH_posLifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The word nodes of an expression -/

section Nodes

variable {n : ℕ} {S : CouponSignature n}

/-- **The word nodes of an expression**, in the order of the word nodes. -/
def wordNodesC : CExpr S → List (CExpr S)
  | .comp f g => wordNodesC f ++ wordNodesC g
  | .tensor f g => wordNodesC f ++ wordNodesC g
  | .table l s t => [.table l s t]
  | .identity q => [.identity q]
  | .cup q => [.cup q]
  | .cap q => [.cap q]
  | .occ _ => []
  | .read _ => []
  | .select _ => []

/-- There is one word node per word of the expression. -/
theorem length_wordNodesC : ∀ c : CExpr S, (wordNodesC c).length = nWord c
  | .comp f g => by simp only [wordNodesC, nWord, List.length_append, length_wordNodesC f, length_wordNodesC g]
  | .tensor f g => by simp only [wordNodesC, nWord, List.length_append, length_wordNodesC f, length_wordNodesC g]
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl

variable (e0 : ℕ) (addr : ℕ → ℕ)

/-- The word nodes of a rotation: its cup, the identity of the dual port, those of the inner state, the identity of the
port, its cap, the identities of the remaining row and the identity of the port. -/
theorem wordNodesC_rotNode (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr S) :
    wordNodesC (rotNode e0 addr p row c) = .cup ((portAt addr p).1, !(portAt addr p).2) ::
      .identity ((portAt addr p).1, !(portAt addr p).2) :: (wordNodesC c ++ (.identity (portAt addr p) ::
        .cap (portAt addr p) :: (wordNodesC (idRow e0 addr row) ++ [.identity (portAt addr p)]))) := by
  simp [rotNode, rotateExpr, wordNodesC]

/-- The word nodes of a rotated node at an inner index are those of the node, shifted by two. -/
theorem wordNodesC_rotNode_inner (p : ℕ × Bool) (row : List (ℕ × Bool)) (c d : CExpr S) {k : ℕ}
    (hk : k < nWord c) : (wordNodesC (rotNode e0 addr p row c)).getD (k + 2) d = (wordNodesC c).getD k d := by
  rw [wordNodesC_rotNode, List.getD_cons_succ, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by rw [length_wordNodesC]; exact hk)]

/-- The word node of a rotated node after the inner words is the cap of the port. -/
theorem wordNodesC_rotNode_cap (p : ℕ × Bool) (row : List (ℕ × Bool)) (c d : CExpr S) :
    (wordNodesC (rotNode e0 addr p row c)).getD (nWord c + 3) d = .cap (portAt addr p) := by
  rw [wordNodesC_rotNode, show nWord c + 3 = nWord c + 1 + 1 + 1 by omega, List.getD_cons_succ,
    List.getD_cons_succ, ← length_wordNodesC c, getD_append_length_add]
  rfl

/-- The word nodes of a cap: those of the inner state, the cap, and the identities of the remaining row. -/
theorem wordNodesC_capNode (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr S) :
    wordNodesC (capNode e0 addr p' row c) =
      wordNodesC c ++ (.cap (portAt addr p') :: wordNodesC (idRow e0 addr row)) := by
  simp [capNode, wordNodesC]

end Nodes

/-! ## The lifts of the turn coordinates along the moves -/

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)

/-- **The lifts of the turn coordinates of an expression are those of its word nodes read at their right lifts.** -/
theorem slotLiftsC_eq_zipWith (outP : CExpr R₀.signature → H) : ∀ (ρ : H) (c : CExpr R₀.signature),
    slotLiftsC T X ws wp outP ρ c =
      List.zipWith (fun J l => nodeSlotLifts T X ws wp l J) (wordNodesC c) (wordLiftsC outP ρ c)
  | ρ, .comp f g => by
      rw [slotLiftsC, wordNodesC, wordLiftsC,
        List.zipWith_append (by rw [length_wordNodesC, length_wordLiftsC]),
        slotLiftsC_eq_zipWith outP ρ f, slotLiftsC_eq_zipWith outP ρ g]
  | ρ, .tensor f g => by
      rw [slotLiftsC, wordNodesC, wordLiftsC,
        List.zipWith_append (by rw [length_wordNodesC, length_wordLiftsC]),
        slotLiftsC_eq_zipWith outP _ f, slotLiftsC_eq_zipWith outP ρ g]
  | _, .table _ _ _ => rfl
  | _, .identity _ => rfl
  | _, .cup _ => rfl
  | _, .cap _ => rfl
  | _, .occ _ => rfl
  | _, .read _ => rfl
  | _, .select _ => rfl

/-- **The lifts of the turn coordinates at a word node of an expression** are those of the word node read at its right
lift. -/
theorem getD_slotLiftsC (outP : CExpr R₀.signature → H) (ρ : H) (c : CExpr R₀.signature) {k : ℕ}
    (hk : k < wordCount c) :
    (slotLiftsC T X ws wp outP ρ c).getD k [] =
      nodeSlotLifts T X ws wp ((wordLiftsC outP ρ c).getD k 1) ((wordNodesC c).getD k (.identity (0, false))) := by
  have h1 : k < (wordNodesC c).length := by rw [length_wordNodesC, nWord_eq_wordCount]; exact hk
  have h2 : k < (wordLiftsC outP ρ c).length := by rw [length_wordLiftsC_wordCount]; exact hk
  simp only [slotLiftsC_eq_zipWith, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some]

/-- **The lifts of the turn coordinates of the word node of a turn** of an instrumented node state read at the right
lift `ρ`. -/
def slotLift (x : NodeW R₀) (ρ : H) (k : ℕ) : List H := (slotLiftsC T X ws wp (outPC T X ws) ρ x.1).getD k []

/-- **A turn is read at the lifts of the turn coordinates of its word node at the right lift of the word node.** -/
theorem slotLift_eq (x : NodeW R₀) (ρ : H) {k : ℕ} (hk : k < wordCount x.1) :
    slotLift T X ws wp x ρ k =
      nodeSlotLifts T X ws wp (turnLift T X ws x ρ k) ((wordNodesC x.1).getD k (.identity (0, false))) :=
  getD_slotLiftsC T X ws wp (outPC T X ws) ρ x.1 hk

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- **The cup turn of a rotation** (its key `0`) is read at the turn coordinates of the cup at the right lift. -/
theorem slotLift_rotNodeW_cup (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀)
    (ρ : H) :
    slotLift T X ws wp (rotNodeW segs e0 addr p row x) ρ 0 =
      nodeSlotLifts T X ws wp ρ (.cup ((portAt addr p).1, !(portAt addr p).2)) := by
  rw [slotLift_eq T X ws wp (rotNodeW segs e0 addr p row x) ρ
      (by simp only [rotNodeW_fst, rotNode, rotateExpr, wordCount]; omega),
    turnLift_rotNodeW_cup T X ws segs e0 addr empty p row x ρ, rotNodeW_fst, wordNodesC_rotNode]
  rfl

/-- **The old turns of a rotation** (their keys moved by two) are read at the turn coordinates of the inner state at
the left lift of the word of the rotated port. -/
theorem slotLift_rotNodeW_old (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀) (ρ : H)
    {k : ℕ} (hk : k < wordCount x.1) :
    slotLift T X ws wp (rotNodeW segs e0 addr p row x) ρ (k + 2) =
      slotLift T X ws wp x (leftLift T.σ (portWordLetters X ws addr p) ρ) k := by
  rw [slotLift_eq T X ws wp (rotNodeW segs e0 addr p row x) ρ
      (by simp only [rotNodeW_fst, rotNode, rotateExpr, wordCount]; omega),
    turnLift_rotNodeW_old T X ws segs e0 addr empty p row x ρ hk, slotLift_eq T X ws wp x _ hk, rotNodeW_fst,
    wordNodesC_rotNode_inner e0 addr p row x.1 _ (by rwa [nWord_eq_wordCount])]

/-- **The cap turn of a rotation** is read at the turn coordinates of the cap at the left lift of the whole new row. -/
theorem slotLift_rotNodeW_cap (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀)
    (ρ : H) :
    slotLift T X ws wp (rotNodeW segs e0 addr p row x) ρ
        (wordCount (CExpr.comp (.cup ((portAt addr p).1, !(portAt addr p).2))
          (.tensor (.tensor (.identity ((portAt addr p).1, !(portAt addr p).2)) x.1) (.identity (portAt addr p))))) =
      nodeSlotLifts T X ws wp (leftLift T.σ (rowWordLetters X ws addr (row ++ [p])) ρ) (.cap (portAt addr p)) := by
  have h : wordCount (CExpr.comp (.cup ((portAt addr p).1, !(portAt addr p).2))
      (.tensor (.tensor (.identity ((portAt addr p).1, !(portAt addr p).2)) x.1) (.identity (portAt addr p)))) =
      nWord x.1 + 3 := by
    simp only [wordCount, ← nWord_eq_wordCount]
    omega
  rw [slotLift_eq T X ws wp (rotNodeW segs e0 addr p row x) ρ
      (by rw [h, rotNodeW_fst, ← nWord_eq_wordCount]; simp only [rotNode, rotateExpr, nWord]; omega),
    turnLift_rotNodeW_cap T X ws segs e0 addr empty p row x ρ, h, rotNodeW_fst, wordNodesC_rotNode_cap]

/-- **The old turns of a cap** keep their keys and the lifts of their turn coordinates. -/
theorem slotLift_capNodeW_old (empty : ws.word e0 = []) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀)
    (ρ : H) {k : ℕ} (hk : k < wordCount x.1) :
    slotLift T X ws wp (capNodeW segs e0 addr ent p' row x) ρ k = slotLift T X ws wp x ρ k := by
  have e : (capNodeW segs e0 addr ent p' row x).1 = capNode e0 addr p' row x.1 := rfl
  rw [slotLift_eq T X ws wp (capNodeW segs e0 addr ent p' row x) ρ
      (by rw [e]; simp only [capNode, wordCount]; omega),
    turnLift_capNodeW_old T X ws segs e0 addr ent empty p' row x ρ hk, slotLift_eq T X ws wp x ρ hk, e,
    wordNodesC_capNode, List.getD_append _ _ _ _ (by rw [length_wordNodesC, nWord_eq_wordCount]; exact hk)]

/-- **The cap turn of a cap** (its key the word count of the inner state) is read at the turn coordinates of the cap
at the left lift of the remaining row. -/
theorem slotLift_capNodeW_cap (empty : ws.word e0 = []) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀)
    (ρ : H) :
    slotLift T X ws wp (capNodeW segs e0 addr ent p' row x) ρ (wordCount x.1) =
      nodeSlotLifts T X ws wp (leftLift T.σ (rowWordLetters X ws addr row) ρ) (.cap (portAt addr p')) := by
  have e : (capNodeW segs e0 addr ent p' row x).1 = capNode e0 addr p' row x.1 := rfl
  rw [slotLift_eq T X ws wp (capNodeW segs e0 addr ent p' row x) ρ
      (by rw [e]; simp only [capNode, wordCount]; omega),
    turnLift_capNodeW_cap T X ws segs e0 addr ent empty p' row x ρ, e, wordNodesC_capNode,
    List.getD_append_right _ _ _ _ (by rw [length_wordNodesC, ← nWord_eq_wordCount]),
    length_wordNodesC, ← nWord_eq_wordCount, Nat.sub_self]
  rfl

/-- **The turns of the first factor of a tensor product** are read at the turn coordinates of the first factor at the
left lift of the output of the second. -/
theorem slotLift_tensorW_left (x y : NodeW R₀) (ρ : H) {k : ℕ} (hk : k < wordCount x.1) :
    slotLift T X ws wp (tensorW x y) ρ k = slotLift T X ws wp x (leftLift T.σ (outLettersC X ws y.1) ρ) k := by
  simp only [slotLift, tensorW, slotLiftsC]
  rw [List.getD_append _ _ _ _ (by rw [length_slotLiftsC, nWord_eq_wordCount]; exact hk)]
  rfl

/-- **The turns of the second factor of a tensor product** (their keys moved past the word nodes of the first) are read
at the turn coordinates of the second factor at the right lift. -/
theorem slotLift_tensorW_right (x y : NodeW R₀) (ρ : H) (k : ℕ) :
    slotLift T X ws wp (tensorW x y) ρ (wordCount x.1 + k) = slotLift T X ws wp y ρ k := by
  simp only [slotLift, tensorW, slotLiftsC]
  rw [← nWord_eq_wordCount, ← length_slotLiftsC T X ws wp (outPC T X ws) ((outPC T X ws y.1)⁻¹ * ρ) x.1,
    getD_append_length_add]

end Slots

/-! ## The readers of read cups and read caps -/

section Reads

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)

/-- **The lifts before the letters of a word** ending at the right lift `ρ`: before every letter, the left lift of the
letters from it on Lemma 13.25. -/
def posLifts (w : List (Fin R₀.letters)) (ρ : H) : List H :=
  (List.range w.length).map fun k => leftLift T.σ (w.drop k) ρ

/-- The position lifts of a word headed by `a` start with the left lift of the word. -/
theorem posLifts_cons (a : Fin R₀.letters) (w : List (Fin R₀.letters)) (ρ : H) :
    posLifts T (a :: w) ρ = leftLift T.σ (a :: w) ρ :: posLifts T w ρ := by
  simp [posLifts, List.range_succ_eq_map, List.map_map, Function.comp_def]

/-- The position lift at `k` is the left lift of the suffix from `k`. -/
theorem getD_posLifts (w : List (Fin R₀.letters)) (ρ : H) {k : ℕ} (hk : k < w.length) :
    (posLifts T w ρ).getD k 1 = leftLift T.σ (w.drop k) ρ := by
  simp [posLifts, List.getD_eq_getElem?_getD, hk]

/-- Casting the source does not change the lifts. -/
theorem liftLifts_castSource {u u' v : List (Fin R₀.letters)} (h : u = u') (e : OExpr R₀.signature u v) (ρ : H) :
    T.liftLifts ρ (castSource h e) = T.liftLifts ρ e := by
  subst h
  rfl

/-- **A layer of readers reads every letter of its word at the lift before the letter.** -/
theorem readsSlots_liftLifts : ∀ (w : List (Fin R₀.letters)) (ρ : H),
    (readsSlots w).map (fun s => (T.liftLifts ρ (readsOn (S := R₀.signature) w)).getD s 1) = posLifts T w ρ
  | [], _ => rfl
  | a :: w, ρ => by
      rw [readsOn, liftLifts_castSource, posLifts_cons, ← readsSlots_liftLifts w ρ]
      simp only [readsSlots, List.map_cons, List.map_map, Function.comp_def, LiftedLetters.liftLifts,
        List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [← leftLift_append, List.singleton_append]

/-- The lift of a composite at an index of its right factor is the lift of that factor. -/
theorem getD_liftLifts_comp {u v w : List (Fin R₀.letters)} (f : OExpr R₀.signature u v)
    (g : OExpr R₀.signature v w) (ρ : H) (s : ℕ) :
    (T.liftLifts ρ (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)).getD
        (s + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity f)) 1 = (T.liftLifts ρ g).getD s 1 := by
  rw [show s + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity f) =
    SymPlGH.Evaluation.Odd.Record.Expr.arity f + s + 1 by omega]
  simp only [LiftedLetters.liftLifts, List.getD_cons_succ]
  rw [← T.length_liftLifts ρ f, getD_append_length_add]

variable (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The readers of a read cup read every letter of its word at the lift before the letter.** -/
theorem nodeSlotLifts_readCup (q : ℕ × Bool)
    (hcup : X.cup (portWordAt ws q) = some (readCup X.letterOf letterCup (portWordAt ws q))) (ρ : H) :
    nodeSlotLifts T X ws (turnCoords X letterCup ws) ρ (.cup q) =
      posLifts T ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) ρ := by
  simp only [nodeSlotLifts, CExpr.expandVars, hcup, Option.map_some, turnCoords, List.map_map, Function.comp_def]
  rw [← readsSlots_liftLifts]
  refine List.map_congr_left fun s _ => ?_
  exact getD_liftLifts_comp T _ _ ρ s

/-- **The readers of a read cap read every letter of its word at the lift before the letter**, its genuine cap reading
no slot. -/
theorem nodeSlotLifts_readCap
    (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (q : ℕ × Bool)
    (hcap : X.cap (portWordAt ws q) = some (readCap X.letterOf letterCap (portWordAt ws q)))
    (hwc : readSlots (wordCap X.letterOf letterCap (portWordAt ws q)) = []) (ρ : H) :
    nodeSlotLifts T X ws (turnCoords X letterCup ws) ρ (.cap q) =
      posLifts T ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) ρ := by
  simp only [nodeSlotLifts, CExpr.expandVars, hcap, Option.map_some, turnCoords, readCap, readSlots, hwc,
    List.map_nil, List.append_nil, List.map_map, Function.comp_def, readSlots_readsOn]
  rw [← readsSlots_liftLifts]
  refine List.map_congr_left fun s hs => ?_
  simp only [LiftedLetters.liftLifts, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by rw [T.length_liftLifts]; exact (readsSlots_spec _).2 s hs)]

end Reads

/-! ## Typed at the lifts of the letters -/

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

/-- **A selection with its members read as twists is typed at the lifts of its letters** (Lemma 14.37, the
clauses of `TypedSelL`): every reference typing its port at the lift of its first letter times its member, the second
part of a concatenation read at the lifts after the letters of the first. -/
def TypedSelLH : DecoSel R₀ H → List H → Prop
  | .lit _, _ => True
  | .ref j m b, ls => TypesPort T lo st tw P (j, b) (ls.headD 1 * m)
  | .cat x y, ls => TypedSelLH x ls ∧ TypedSelLH y (ls.drop (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => True

/-- **A node of empty word is typed at every lift.** -/
theorem typesNode_of_word_nil : ∀ (i : ℕ), P.word i = [] → ∀ u : H, TypesNode T lo st tw P i u := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hw u
    rw [DecoProgram.word_eq_node] at hw
    rw [TypesNode]
    cases hn : P.node i with
    | empty => trivial
    | letter p =>
        rw [hn] at hw
        simp [DecoNode.read] at hw
    | cat j k =>
        rw [hn] at hw
        simp only [DecoNode.read, List.append_eq_nil_iff] at hw
        refine ⟨?_, ?_⟩
        · split_ifs with hj
          exact ih j hj (by simpa [hj] using hw.1) _
        · split_ifs with hk
          exact ih k hk (by simpa [hk] using hw.2) _
    | dual j =>
        rw [hn] at hw
        simp only [DecoNode.read, List.map_eq_nil_iff, List.reverse_eq_nil_iff] at hw
        dsimp only
        split_ifs with hj
        exact ih j hj (by simpa [hj] using hw) _
    | deco h j =>
        rw [hn] at hw
        simp only [DecoNode.read, List.map_eq_nil_iff] at hw
        dsimp only
        split_ifs with hj
        exact ih j hj (by simpa [hj] using hw) _

/-- **A port of empty word is typed at every lift.** -/
theorem typesPort_of_word_nil {j : ℕ} (hw : P.word j = []) (b : Bool) (u : H) : TypesPort T lo st tw P (j, b) u := by
  unfold TypesPort
  split_ifs <;> exact typesNode_of_word_nil T lo st tw P j hw _

/-- **A selection typed at a lift is typed at the lifts before its letters read from that lift.** -/
theorem typedSelLH_of_typedSelH : ∀ (σ : DecoSel R₀ H) (l : H) (ls : List H),
    (∀ k < (decoSelLetters lo P σ).length, ls.getD k 1 = wordPerm T.σ ((decoSelLetters lo P σ).take k) * l) →
    TypedSelH T lo st tw P σ l → TypedSelLH T lo st tw P σ ls
  | .lit _, _, _, _, _ => trivial
  | .ref j m b, l, ls, hls, h => by
      show TypesPort T lo st tw P (j, b) (ls.headD 1 * m)
      by_cases hw : P.word j = []
      · exact typesPort_of_word_nil T lo st tw P hw b _
      · have h0 : 0 < (decoSelLetters lo P (DecoSel.ref (R := R₀) j m b)).length := by
          simp only [decoSelLetters, List.length_map, length_decoWordAt, DecoProgram.len]
          exact List.length_pos_iff.mpr hw
        have e := hls 0 h0
        rw [List.take_zero, wordPerm_nil, one_mul] at e
        rw [List.headD_eq_getD, e]
        exact h
  | .cat x y, l, ls, hls, h => by
      obtain ⟨hx, hy⟩ := h
      refine ⟨typedSelLH_of_typedSelH x l ls (fun k hk => ?_) hx,
        typedSelLH_of_typedSelH y _ _ (fun k hk => ?_) hy⟩
      · have e := hls k (by simp only [decoSelLetters, List.length_append]; omega)
        rw [e]
        simp only [decoSelLetters, List.take_append_of_le_length hk.le]
      · have e := hls ((decoSelLetters lo P x).length + k) (by simp only [decoSelLetters, List.length_append]; omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, e]
        simp only [decoSelLetters, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, wordPerm_append, mul_assoc]
  | .dupRef _ _ _ _, _, _, _, _ => trivial

/-- **A selection typed at a lift with the letters of a word of permutation `1` is typed at the lifts before the
letters of the word**, as at a read cup or a read cap. -/
theorem typedSelLH_posLifts (σ : DecoSel R₀ H) (w : List (Fin R₀.letters)) (l : H) (hw : wordPerm T.σ w = 1)
    (hlet : decoSelLetters lo P σ = w) (h : TypedSelH T lo st tw P σ l) :
    TypedSelLH T lo st tw P σ (posLifts T w l) := by
  refine typedSelLH_of_typedSelH T lo st tw P σ l _ (fun k hk => ?_) h
  rw [hlet] at hk ⊢
  rw [getD_posLifts T w l hk, leftLift]
  have e : wordPerm T.σ (w.drop k) * wordPerm T.σ (w.take k) = 1 := by
    rw [← wordPerm_append, List.take_append_drop, hw]
  rw [inv_eq_of_mul_eq_one_right e]

end Typed

/-! ## The read cups and read caps of the elimination -/

section Turns

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)

/-- **The letters of the read cup at the dual of a port and of the read cap at the port**: the word of the dual port,
then the word of the port. -/
abbrev turnLetters (q : ℕ × Bool) : List (Fin R₀.letters) :=
  (portWordAt ws (q.1, !q.2)).map X.letterOf ++ (portWordAt ws q).map X.letterOf

omit [Group H] in
/-- The word of a port is the genuine dual of the word of its dual port. -/
theorem portWordAt_not (q : ℕ × Bool) : portWordAt ws q = WordNode.dualWord (portWordAt ws (q.1, !q.2)) := by
  obtain ⟨a, b⟩ := q
  cases b <;> simp [portWordAt, dualWord_dualWord]

/-- **The letters of a read cup or read cap have permutation `1`**, when the permutation of a dual letter is the
inverse. -/
theorem wordPerm_turnLetters (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (q : ℕ × Bool) : wordPerm T.σ (turnLetters X ws q) = 1 := by
  rw [turnLetters, wordPerm_append, portWordAt_not ws q, wordPerm_dualWord hmate, inv_mul_cancel]

/-- **The read cup at the dual of a port and the read cap at the port read the letters of their words at the lifts
before the letters** (Lemma 13.25 at the readers of Lemma 14.23). -/
def SlotsAt (q : ℕ × Bool) : Prop :=
  ∀ ρ : H, nodeSlotLifts T X ws wp ρ (.cup (q.1, !q.2)) = posLifts T (turnLetters X ws q) ρ ∧
    nodeSlotLifts T X ws wp ρ (.cap q) = posLifts T (turnLetters X ws q) ρ

/-- **A port read by a read cup at its dual and a read cap is in order for its slots** Lemma 13.25: both read the
letters of the dual port and the port at the lifts before the letters. -/
theorem slotsAt_of_reads (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (q : ℕ × Bool)
    (hcup : X.cup (portWordAt ws (q.1, !q.2)) =
      some (readCup X.letterOf letterCup (portWordAt ws (q.1, !q.2))))
    (hcap : X.cap (portWordAt ws q) = some (readCap X.letterOf letterCap (portWordAt ws q)))
    (hwc : readSlots (wordCap X.letterOf letterCap (portWordAt ws q)) = []) :
    SlotsAt T X ws (turnCoords X letterCup ws) q := by
  intro ρ
  refine ⟨?_, ?_⟩
  · rw [nodeSlotLifts_readCup T X ws letterCup _ hcup ρ, turnLetters, List.map_append]
    congr 2
    rw [portWordAt_not ws q]
  · rw [nodeSlotLifts_readCap T X ws letterCup letterCap q hcap hwc ρ, turnLetters, List.map_append]
    congr 2
    have := portWordAt_not ws (q.1, !q.2)
    simp only [Bool.not_not] at this
    rw [this]

end Turns

end SymPlGH.Record.Direct
