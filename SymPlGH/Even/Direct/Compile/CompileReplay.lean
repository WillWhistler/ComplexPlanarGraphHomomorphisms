module

public import SymPlGH.Even.Direct.Compile.CompileReads
public import SymPlGH.Even.Direct.LabelStarts

/-!
# The compressed expression over the labelled word program of the replay

Lemmas 14.23 and 14.34. The labelled word program of a state
(the forward replay of its wiring record and the labelled recipe words, `progOf p`, with the ribbons at
`addrOf p` and the recipe words at `raOf p`) is extended by an empty word and cut at the representative starts of
the state (`labelStarts`, one letter position of the drawing for every label carried by it; `compressDeco`); its
erasure is the word program of the compiled expression (`compressWords`). Every node is read through `nodeExpr`
followed by the readers of the starts on its stored ports (`nodeExprReads`), and the drawing is eliminated
(`compressReplay`). At a terminal state the expansion is closed and its value is the product of the node scales
times `Z_prog` (`expand_compressReplay`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K]

/-- The letter positions of the drawing are the positions inside the words of its ribbons. -/
theorem mem_drawingStarts {p : MacroState} {s : StrandStart} :
    s ∈ drawingStarts p ↔ s.1 ∈ p.1.ribbonNames ∧ s.2 < (macroWord p.1 s.1).length := by
  unfold drawingStarts drawingPositions
  constructor
  · intro h
    obtain ⟨e,he,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hj
    exact ⟨he,List.mem_range.mp hj'⟩
  · rintro ⟨he,hj⟩
    exact mem_drawingPositions he hj

/-- The labelled word program of the compilation: the program of the state, an empty word, and the
cuts at the representative starts. -/
def compressDeco (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) (p : MacroState) :
    DecoProgram :=
  (cutStarts (progOf p).length (addrOf p) (progOf p ++ [DecoNode.empty]) (labelStarts p)).1

/-- **The word program of the compiled expression**: the erasure of the labelled one. -/
def compressWords (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) (p : MacroState) :
    WordProgram :=
  eraseDecorated (compressDeco progOf addrOf p)

/-- The representative starts with the addresses of their pieces. -/
def startPieces (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) (p : MacroState) :
    List (StrandStart × (ℕ × ℕ × ℕ)) :=
  (labelStarts p).zip (cutStarts (progOf p).length (addrOf p) (progOf p ++ [DecoNode.empty]) (labelStarts p)).2

/-- **The expression of a node with the readers of its strand starts.** -/
def nodeExprReads (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (p : MacroState) (v : MacroVertex) :
    CExpr S :=
  withReads (fun q => X.letterOf ((portWordAt (compressWords progOf addrOf p) q).headD (0,false)))
    (readEnd (compressDeco progOf addrOf p)) (progOf p).length (addrOf p) v.2 (startPieces progOf addrOf p)
    (nodeExpr NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) v)

/-- **The compressed expression of a state** (Section 12). -/
def compressReplay (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (p : MacroState) : CExpr S :=
  closeNodes (progOf p).length (eliminate (progOf p).length (addrOf p) p.1.ribbonNames.length
    (drawingNodes p.1 (nodeExprReads X NT T progOf addrOf raOf p)))

section Proofs

variable (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)

/-- The appended empty node of the decorated program spells the empty word. -/
theorem decoEmpty_word (p : MacroState) :
    DecoProgram.word (progOf p ++ [DecoNode.empty]) (progOf p).length = [] := by
  rw [DecoProgram.word_push]; rfl

/-- The cuts extend the program of the state followed by the empty word. -/
theorem compressDeco_spec (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length) :
    (∃ extra, compressDeco progOf addrOf p = (progOf p ++ [DecoNode.empty]) ++ extra) ∧
      List.Forall₂ (CutPieces (progOf p ++ [DecoNode.empty]) (compressDeco progOf addrOf p) (addrOf p)) (labelStarts p)
        (cutStarts (progOf p).length (addrOf p) (progOf p ++ [DecoNode.empty]) (labelStarts p)).2 :=
  cutStarts_spec (progOf p).length (addrOf p) (labelStarts p) _ (by simp) (decoEmpty_word progOf p)
    fun s hs => by have := starts s hs; simp; omega

/-- **Earlier addresses keep their words** in the word program of the compilation. -/
theorem compressWords_word (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length)
    {i : ℕ} (hi : i < (progOf p).length) :
    (compressWords progOf addrOf p).word i = (eraseDecorated (progOf p)).word i := by
  unfold compressWords
  rw [← word_eraseDecorated, ← word_eraseDecorated, word_extends (compressDeco_spec progOf addrOf p starts).1
    (by simp; omega), DecoProgram.word_append _ _ hi]

/-- The appended empty address of the compressed words spells the empty word. -/
theorem compressWords_empty (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length) :
    (compressWords progOf addrOf p).word (progOf p).length = [] := by
  unfold compressWords
  rw [← word_eraseDecorated, word_extends (compressDeco_spec progOf addrOf p starts).1 (by simp),
    decoEmpty_word]
  rfl

/-- A pointwise relation holds on the pairs of the zip. -/
theorem forall₂_zip_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ q ∈ l₁.zip l₂, R q.1 q.2
  | _, _, List.Forall₂.nil, _, hq => by simp at hq
  | _, _, List.Forall₂.cons h t, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h
    · exact forall₂_zip_mem t q hq

/-- The slice from `k` to `k + 1` is the entry at `k`. -/
theorem drop_take_succ {α : Type} (l : List α) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).drop k = [l[k]] := by
  rw [List.drop_take, show k + 1 - k = 1 by omega, List.drop_eq_getElem_cons hk]
  rfl

/-- **The pieces of every strand start**: the prefix, the letter and the suffix of the word of its
ribbon. -/
theorem startPieces_words (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length)
    (inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (progOf p)).word (addrOf p s.1)).length) :
    ∀ st ∈ startPieces progOf addrOf p, ∃ x, (compressWords progOf addrOf p).word st.2.2.1 = [x] ∧
      (compressWords progOf addrOf p).word st.2.1 ++ ([x] ++ (compressWords progOf addrOf p).word st.2.2.2) =
        (compressWords progOf addrOf p).word (addrOf p st.1.1) := by
  intro st hst
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  obtain ⟨l1,l2,l3,w1,w2,w3⟩ := forall₂_zip_mem (compressDeco_spec progOf addrOf p starts).2 st hst
  have hA := starts st.1 hs
  have base : DecoProgram.word (progOf p ++ [DecoNode.empty]) (addrOf p st.1.1) =
      DecoProgram.word (progOf p) (addrOf p st.1.1) := DecoProgram.word_append _ _ hA
  set W := (eraseDecorated (progOf p)).word (addrOf p st.1.1) with hW
  have hWd : (DecoProgram.word (progOf p) (addrOf p st.1.1)).map Prod.fst = W := word_eraseDecorated _ _
  have hk : st.1.2 < W.length := inWord st.1 hs
  have e : ∀ i,
      (compressWords progOf addrOf p).word i = (DecoProgram.word (compressDeco progOf addrOf p) i).map Prod.fst :=
    fun i => (word_eraseDecorated _ _).symm
  refine ⟨W[st.1.2],?_,?_⟩
  · rw [e, w2, base, List.map_drop, List.map_take, hWd, drop_take_succ W hk]
  · rw [compressWords_word progOf addrOf p starts hA, e, e, w1, w3, base, List.map_take, List.map_drop, hWd]
    show W.take st.1.2 ++ (W[st.1.2] :: W.drop (st.1.2 + 1)) = W
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

end Proofs

variable {dim : Fin n → ℕ} {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S}

end SymPlGH.Record.Direct
