module

public import SymPlGH.Even.Direct.ReadEndCuts
public import SymPlGH.Even.Direct.ReadEnd
public import SymPlGH.Even.Direct.Replay.ReplayDecoRibbons

/-!
# The recipe words copied from the drawing

Lemma 14.34 (every stored word has an immutable
address; an owner recipe reads the words at its addresses). The decorated replay writes the word of every recipe
address after its program as a copy of the node tree of the drawing's word program at that address, node by node,
every letter carrying a label (`copyTree`): the children before their node, a dual reading its child with the labels
reversed, the empty word its own empty node, and a child not before its node the copy itself, which reads the empty
word there. So the root of the copy has the shape of the node it copies (`CopyRel`).

* `copyTree_ext`, `copyTree_lt`, `copyTree_ge`, `plain_copyTree`: the copy extends the program, lies after it, and keeps
  the program plain.
* `copyTree_word`: the copy reads the word of the drawing with the labels in order.
* `occs_copyTree`: the leaf occurrences of the copy are those of the drawing's word, in order and orientation, each a
  letter node carrying the drawing's letter and its label.
* `copyTree_mapLetter`: a map of the labels commutes with the copy.
* `CopyRel`: a node of a word program and a node of the same shape in another: the same kind of node and the same
  letter, the children read below their nodes together and of the same shape. Such nodes read one word
  (`CopyRel.word`), their spines of concatenations are of one shape piece by piece (`catSpine_copyRel`,
  `spinePieces_copyRel`), and so are the legs of their decoders (`decoderLeg_copyRel`). The root of a copy has the shape
  of the node it copies in the word program of every extension of the copy (`copyTree_copyRel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- The letter of a letter node of a word program. -/
def leafLetter (ws : WordProgram) (j : ℕ) : Letter :=
  match ws.getD j .empty with
  | .letter x d => (x, d)
  | _ => (0, false)

/-- **The copy of the node `a` of a word program** after a decorated program, with the labels `labs` in reading order:
its tree written node by node, the children before their node, a letter with its label; a dual reads its child with the
labels reversed; the empty word is its own empty node, and a child not before its node is the copy itself, which reads
the empty word there. -/
def copyTree (ws : WordProgram) (ps : DecoProgram) (a : ℕ) (labs : List StrandStart) : DecoProgram × ℕ :=
  match ws.getD a .empty with
  | .empty => DecoProgram.push ps .empty
  | .letter x d => DecoProgram.push ps (.letter ((x, d), labs.headD (0, 0)))
  | .cat l r =>
      let n := if l < a then (ws.word l).length else 0
      let c := if _hl : l < a then copyTree ws ps l (labs.take n) else (ps, 0)
      let c' := if _hr : r < a then copyTree ws c.1 r (labs.drop n) else (c.1, 0)
      DecoProgram.push c'.1 (.cat (if l < a then c.2 else c'.1.length) (if r < a then c'.2 else c'.1.length))
  | .dual x =>
      let c := if _hx : x < a then copyTree ws ps x labs.reverse else (ps, 0)
      DecoProgram.push c.1 (.dual (if x < a then c.2 else c.1.length))
termination_by a

section Copy

variable (ws : WordProgram)

/-- The word at an address is its node read on the words before it, off the program too. -/
theorem word_eq_read_getD (a : ℕ) :
    ws.word a = (ws.getD a .empty).read (fun j => if j < a then ws.word j else []) := by
  by_cases ha : a < ws.length
  · exact WordProgram.word_node ws ha
  · rw [WordProgram.word_of_le ws (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

/-- **The copy extends the program.** -/
theorem copyTree_ext (a : ℕ) : ∀ (ps : DecoProgram) (labs : List StrandStart), Ext ps (copyTree ws ps a labs).1 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps labs
  rw [copyTree]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · rename_i l r _
    by_cases hl : l < a <;> by_cases hr : r < a <;>
      simp only [hl, hr, dite_true, dite_false, ite_true, ite_false, List.take_zero, List.drop_zero]
    · exact ((ih l hl ps _).trans (ih r hr _ _)).trans ⟨_, rfl⟩
    · exact (ih l hl ps _).trans ⟨_, rfl⟩
    · exact (ih r hr ps _).trans ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · rename_i x _
    by_cases hx : x < a <;> simp only [hx, dite_true, dite_false, ite_true, ite_false]
    · exact (ih x hx ps _).trans ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- **The copy lies in its program.** -/
theorem copyTree_lt (a : ℕ) (ps : DecoProgram) (labs : List StrandStart) :
    (copyTree ws ps a labs).2 < (copyTree ws ps a labs).1.length := by
  rw [copyTree]
  split <;> simp [DecoProgram.push]

/-- **The copy lies after the program.** -/
theorem copyTree_ge (a : ℕ) (ps : DecoProgram) (labs : List StrandStart) : ps.length ≤ (copyTree ws ps a labs).2 := by
  rw [copyTree]
  split
  · exact le_rfl
  · exact le_rfl
  · rename_i l r _
    have h1 := copyTree_ext ws
    by_cases hl : l < a <;> by_cases hr : r < a <;>
      simp only [hl, hr, dite_true, dite_false, ite_true, ite_false, List.take_zero, List.drop_zero, DecoProgram.push]
    · exact ((h1 l ps _).trans (h1 r _ _)).length
    · exact (h1 l ps _).length
    · exact (h1 r ps _).length
    · exact le_rfl
  · rename_i x _
    by_cases hx : x < a <;> simp only [hx, dite_true, dite_false, ite_true, ite_false, DecoProgram.push]
    · exact (copyTree_ext ws x ps _).length
    · exact le_rfl

/-- **The copy keeps a program plain.** -/
theorem plain_copyTree (a : ℕ) : ∀ (ps : DecoProgram), ps.Plain → ∀ (labs : List StrandStart),
    (copyTree ws ps a labs).1.Plain := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps hp labs
  have nd : ∀ n : DecoNode, (∀ g j, n ≠ .deco g j) → ∀ q : DecoProgram, q.Plain → (q.push n).1.Plain :=
    fun n hn q hq => plain_push hq hn
  rw [copyTree]
  split
  · exact nd _ (fun _ _ e => DecoNode.noConfusion e) ps hp
  · exact nd _ (fun _ _ e => DecoNode.noConfusion e) ps hp
  · rename_i l r _
    by_cases hl : l < a <;> by_cases hr : r < a <;>
      simp only [hl, hr, dite_true, dite_false, ite_true, ite_false, List.take_zero, List.drop_zero] <;>
      refine nd _ (fun _ _ e => DecoNode.noConfusion e) _ ?_
    · exact ih r hr _ (ih l hl ps hp _) _
    · exact ih l hl ps hp _
    · exact ih r hr ps hp _
    · exact hp
  · rename_i x _
    by_cases hx : x < a <;> simp only [hx, dite_true, dite_false, ite_true, ite_false] <;>
      refine nd _ (fun _ _ e => DecoNode.noConfusion e) _ ?_
    · exact ih x hx ps hp _
    · exact hp

/-- **The copy reads the word of the drawing with the labels in order.** -/
theorem copyTree_word (a : ℕ) : ∀ (ps : DecoProgram) (labs : List StrandStart), labs.length = (ws.word a).length →
    ((copyTree ws ps a labs).1.word (copyTree ws ps a labs).2).map DecoLetter.erase = (ws.word a).zip labs := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps labs hlen
  have hwa := word_eq_read_getD ws a
  rw [copyTree]
  split
  · rename_i hn
    rw [hwa, hn]
    simp [DecoProgram.word_push_last, DecoNode.read, WordNode.read]
  · rename_i x d hn
    rw [hwa, hn] at hlen ⊢
    simp only [WordNode.read, List.length_singleton] at hlen
    obtain ⟨lab, rfl⟩ : ∃ lab, labs = [lab] := List.length_eq_one_iff.mp hlen
    simp [DecoProgram.word_push_last, DecoNode.read, DecoLetter.erase, WordNode.read]
  · rename_i l r hn
    rw [hwa, hn] at hlen ⊢
    simp only [WordNode.read, List.length_append] at hlen ⊢
    rw [DecoProgram.word_push_last]
    simp only [DecoNode.read, List.map_append]
    by_cases hl : l < a <;> by_cases hr : r < a <;>
      simp only [hl, hr, dite_true, dite_false, ite_true, ite_false, List.nil_append, List.append_nil,
        List.length_nil, Nat.zero_add, List.take_zero, List.drop_zero] at hlen ⊢
    · set c := copyTree ws ps l (labs.take (ws.word l).length) with hc
      have e1 := copyTree_ext ws r c.1 (labs.drop (ws.word l).length)
      have lt1 := copyTree_lt ws l ps (labs.take (ws.word l).length)
      rw [e1.word lt1, ih l hl ps _ (by simp; omega), ih r hr _ _ (by simp; omega),
        ← List.zip_append (by simp; omega), List.take_append_drop]
    · set c := copyTree ws ps l (labs.take (ws.word l).length) with hc
      rw [DecoProgram.word_of_length_le c.1 le_rfl, List.map_nil, List.append_nil, ih l hl ps _ (by simp; omega),
        List.take_of_length_le (by omega)]
    · set c' := copyTree ws ps r labs with hc'
      rw [DecoProgram.word_of_length_le c'.1 le_rfl, List.map_nil, List.nil_append, ih r hr ps _ hlen]
    · rw [DecoProgram.word_of_length_le ps le_rfl]
      simp
  · rename_i x hn
    rw [hwa, hn] at hlen ⊢
    simp only [WordNode.read, WordNode.dualWord, List.length_map, List.length_reverse] at hlen ⊢
    rw [DecoProgram.word_push_last]
    simp only [DecoNode.read]
    by_cases hx : x < a <;> simp only [hx, dite_true, dite_false, ite_true, ite_false] at hlen ⊢
    · have hw := ih x hx ps labs.reverse (by simp; omega)
      have key : (((copyTree ws ps x labs.reverse).1.word (copyTree ws ps x labs.reverse).2).reverse.map
          DecoLetter.dual).map DecoLetter.erase = ((((copyTree ws ps x labs.reverse).1.word
            (copyTree ws ps x labs.reverse).2).map DecoLetter.erase).reverse.map
              (Prod.map (fun y : Letter => (y.1, !y.2)) id)) := by
        simp [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.erase, DecoLetter.dual]
      have hrev : ((ws.word x).zip labs.reverse).reverse = (ws.word x).reverse.zip labs.reverse.reverse :=
        List.reverse_zipWith (by simp; omega)
      rw [key, hw, hrev, List.reverse_reverse, ← List.zip_map_left]
    · rw [DecoProgram.word_of_length_le ps le_rfl]
      simp [List.eq_nil_of_length_eq_zero hlen]

/-- The node of the word program lifted to a decorated program. -/
theorem node_liftWords (a : ℕ) : (liftWords ws).node a = liftWordNode (ws.getD a .empty) := by
  unfold DecoProgram.node liftWords
  rw [show (DecoNode.empty : DecoNode) = liftWordNode .empty from rfl, List.getD_map]

/-- The leaf occurrences of a node of the lifted program are as many as the letters of its word. -/
theorem length_occs_liftWords (a : ℕ) : ((liftWords ws).occs a).length = (ws.word a).length := by
  have h := congrArg List.length (word_eraseDecorated (liftWords ws) a)
  rw [List.length_map, eraseDecorated_liftWords] at h
  rw [DecoProgram.length_occs, h]

/-- An extension keeps the leaf occurrences. -/
theorem Ext.occs {P Q : DecoProgram} (h : Ext P Q) {i : ℕ} (hi : i < P.length) : Q.occs i = P.occs i := by
  obtain ⟨extra, rfl⟩ := h
  exact DecoProgram.occs_append P extra i hi

/-- **The leaf occurrences of the copy are those of the drawing's word**, in order and orientation: each is its own
letter node, carrying the drawing's letter and the label of its place, in every extension of the copy. -/
theorem occs_copyTree (a : ℕ) : ∀ (ps : DecoProgram) (labs : List StrandStart), labs.length = (ws.word a).length →
    ∀ P : DecoProgram, Ext (copyTree ws ps a labs).1 P →
      List.Forall₂ (fun y z => y.2 = z.1.2 ∧ P.node y.1 = .letter (leafLetter ws z.1.1, z.2))
        ((copyTree ws ps a labs).1.occs (copyTree ws ps a labs).2) (((liftWords ws).occs a).zip labs) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps labs hlen P hP
  have hwa := word_eq_read_getD ws a
  revert hP
  rw [copyTree]
  split
  · rename_i hn
    intro _
    have hla : (liftWords ws).occs a = [] := by rw [DecoProgram.occs, node_liftWords, hn]; rfl
    rw [hla, DecoProgram.push, DecoProgram.occs_push_empty]
    exact List.Forall₂.nil
  · rename_i x d hn
    intro hP
    have hla : (liftWords ws).occs a = [(a, true)] := by rw [DecoProgram.occs, node_liftWords, hn]; rfl
    rw [hla]
    rw [hwa, hn] at hlen
    simp only [WordNode.read, List.length_singleton] at hlen
    obtain ⟨lab, rfl⟩ : ∃ lab, labs = [lab] := List.length_eq_one_iff.mp hlen
    show List.Forall₂ _ ((ps ++ [DecoNode.letter ((x, d), [lab].headD (0, 0))]).occs ps.length) [((a, true), lab)]
    have hocc : (ps ++ [DecoNode.letter ((x, d), [lab].headD (0, 0))]).occs ps.length = [(ps.length, true)] := by
      rw [DecoProgram.occs, DecoProgram.node_push]
    rw [hocc]
    refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
    obtain ⟨extra, rfl⟩ := hP
    rw [DecoProgram.node_append _ _ (by simp [DecoProgram.push]), DecoProgram.push, DecoProgram.node_push]
    have hnl : leafLetter ws a = (x, d) := by unfold leafLetter; rw [hn]
    simp [hnl]
  · rename_i l r hn
    intro hP
    have hla : (liftWords ws).occs a = (if _hl : l < a then (liftWords ws).occs l else []) ++
        (if _hr : r < a then (liftWords ws).occs r else []) := by rw [DecoProgram.occs, node_liftWords, hn]; rfl
    rw [hla]
    have hOL := length_occs_liftWords ws l
    rw [hwa, hn] at hlen
    simp only [WordNode.read, List.length_append] at hlen
    by_cases hl : l < a <;> by_cases hr : r < a <;>
      simp only [hl, hr, dite_true, dite_false, ite_true, ite_false, List.take_zero, List.drop_zero,
        List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hP hlen ⊢
    · set c := copyTree ws ps l (labs.take (ws.word l).length) with hc
      set c' := copyTree ws c.1 r (labs.drop (ws.word l).length) with hc'
      have e2 : Ext c.1 c'.1 := copyTree_ext ws r c.1 _
      have lt1 : c.2 < c.1.length := copyTree_lt ws l ps _
      have eP : Ext c'.1 P := (show Ext c'.1 (c'.1 ++ [DecoNode.cat c.2 c'.2]) from ⟨_, rfl⟩).trans hP
      rw [DecoProgram.push, DecoProgram.occs_push_cat, e2.occs lt1, ← List.take_append_drop (ws.word l).length labs,
        List.zip_append (by rw [hOL, List.length_take]; omega)]
      exact List.rel_append (ih l hl ps _ (by simp; omega) P (e2.trans eP)) (ih r hr c.1 _ (by simp; omega) P eP)
    · have htake : labs.take (ws.word l).length = labs := List.take_of_length_le (by omega)
      rw [htake] at hP ⊢
      set c := copyTree ws ps l labs with hc
      have eP : Ext c.1 P := (show Ext c.1 (c.1 ++ [DecoNode.cat c.2 c.1.length]) from ⟨_, rfl⟩).trans hP
      rw [DecoProgram.push, DecoProgram.occs_push_cat, DecoProgram.occs_of_length_le c.1 le_rfl, List.append_nil]
      exact ih l hl ps labs hlen P eP
    · set c' := copyTree ws ps r labs with hc'
      have eP : Ext c'.1 P := (show Ext c'.1 (c'.1 ++ [DecoNode.cat c'.1.length c'.2]) from ⟨_, rfl⟩).trans hP
      rw [DecoProgram.push, DecoProgram.occs_push_cat, DecoProgram.occs_of_length_le c'.1 le_rfl, List.nil_append]
      exact ih r hr ps labs hlen P eP
    · rw [DecoProgram.push, DecoProgram.occs_push_cat, DecoProgram.occs_of_length_le ps le_rfl]
      exact List.Forall₂.nil
  · rename_i x hn
    intro hP
    have hla : (liftWords ws).occs a = if _hx : x < a then ((liftWords ws).occs x).reverse.map
        (fun y => (y.1, !y.2)) else [] := by rw [DecoProgram.occs, node_liftWords, hn]; rfl
    rw [hla]
    rw [hwa, hn] at hlen
    simp only [WordNode.read, WordNode.dualWord, List.length_map, List.length_reverse] at hlen
    by_cases hx : x < a <;> simp only [hx, dite_true, dite_false, ite_true, ite_false] at hP hlen ⊢
    · set c := copyTree ws ps x labs.reverse with hc
      have eP : Ext c.1 P := (show Ext c.1 (c.1 ++ [DecoNode.dual c.2]) from ⟨_, rfl⟩).trans hP
      have hO := length_occs_liftWords ws x
      have ih' := ih x hx ps labs.reverse (by simp; omega) P eP
      rw [DecoProgram.push, DecoProgram.occs_push_dual]
      rw [show ((((liftWords ws).occs x).reverse.map fun y => (y.1, !y.2)).zip labs) =
          ((((liftWords ws).occs x).zip labs.reverse).reverse.map (Prod.map (fun y => (y.1, !y.2)) id)) by
        rw [show (((liftWords ws).occs x).zip labs.reverse).reverse =
            ((liftWords ws).occs x).reverse.zip labs.reverse.reverse from List.reverse_zipWith (by simp; omega),
          List.reverse_reverse, List.zip_map_left]]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_reverse_iff]
      exact ih'.imp fun y z hyz => ⟨by simp [hyz.1], hyz.2⟩
    · rw [DecoProgram.push, DecoProgram.occs_push_dual, DecoProgram.occs_of_length_le ps le_rfl]
      exact List.Forall₂.nil

/-- **A map of the labels commutes with the copy**, when it keeps the default label. -/
theorem copyTree_mapLetter (g : StrandStart → StrandStart) (hg : g (0, 0) = (0, 0)) (a : ℕ) :
    ∀ (ps : DecoProgram) (labs : List StrandStart),
      copyTree ws (ps.map (DecoNode.mapLetter fun t => (t.1, g t.2))) a (labs.map g) =
        ((copyTree ws ps a labs).1.map (DecoNode.mapLetter fun t => (t.1, g t.2)), (copyTree ws ps a labs).2) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps labs
  rw [copyTree, copyTree]
  split
  · simp [DecoProgram.push, DecoNode.mapLetter]
  · have hh : (labs.map g).headD (0, 0) = g (labs.headD (0, 0)) := by
      cases labs with
      | nil => exact hg.symm
      | cons h t => rfl
    simp only [DecoProgram.push, List.map_append, List.map_cons, List.map_nil, List.length_map, DecoNode.mapLetter, hh]
  · rename_i l r _
    by_cases hl : l < a <;> by_cases hr : r < a <;>
      simp only [hl, hr, dite_true, dite_false, ite_true, ite_false, List.take_zero, List.drop_zero]
    · rw [← List.map_take, ih l hl, ← List.map_drop, ih r hr]
      simp [DecoProgram.push, DecoNode.mapLetter]
    · rw [← List.map_take, ih l hl]
      simp [DecoProgram.push, DecoNode.mapLetter]
    · rw [ih r hr]
      simp [DecoProgram.push, DecoNode.mapLetter]
    · simp [DecoProgram.push, DecoNode.mapLetter]
  · rename_i x _
    by_cases hx : x < a <;> simp only [hx, dite_true, dite_false, ite_true, ite_false]
    · rw [← List.map_reverse, ih x hx]
      simp [DecoProgram.push, DecoNode.mapLetter]
    · simp [DecoProgram.push, DecoNode.mapLetter]

end Copy

/-! ## Nodes of one shape -/

/-- **A node of a word program and a node of the same shape in another** (`a` in `ws`, `b` in `ws'`): the same kind of
node and the same letter, the children read below their nodes together, and the children read so of the same shape. -/
inductive CopyRel (ws ws' : WordProgram) : ℕ → ℕ → Prop
  | empty {a b : ℕ} : ws.getD a .empty = .empty → ws'.getD b .empty = .empty → CopyRel ws ws' a b
  | letter {a b x : ℕ} {d : Bool} : ws.getD a .empty = .letter x d → ws'.getD b .empty = .letter x d →
      CopyRel ws ws' a b
  | cat {a b l r l' r' : ℕ} : ws.getD a .empty = .cat l r → ws'.getD b .empty = .cat l' r' → (l < a ↔ l' < b) →
      (r < a ↔ r' < b) → (l < a → CopyRel ws ws' l l') → (r < a → CopyRel ws ws' r r') → CopyRel ws ws' a b
  | dual {a b x x' : ℕ} : ws.getD a .empty = .dual x → ws'.getD b .empty = .dual x' → (x < a ↔ x' < b) →
      (x < a → CopyRel ws ws' x x') → CopyRel ws ws' a b

/-- **Nodes of one shape read one word.** -/
theorem CopyRel.word {ws ws' : WordProgram} {a b : ℕ} (h : CopyRel ws ws' a b) : ws'.word b = ws.word a := by
  induction h with
  | empty ha hb => rw [word_eq_read_getD ws', hb, word_eq_read_getD ws, ha]; rfl
  | letter ha hb => rw [word_eq_read_getD ws', hb, word_eq_read_getD ws, ha]; rfl
  | @cat a b l r l' r' ha hb hl hr _ _ ihl ihr =>
      rw [word_eq_read_getD ws', hb, word_eq_read_getD ws, ha]
      simp only [WordNode.read]
      congr 1
      · by_cases h : l < a
        · rw [ite_eq_left (hl.mp h), ite_eq_left h, ihl h]
        · rw [ite_eq_right (fun h' => h (hl.mpr h')), ite_eq_right h]
      · by_cases h : r < a
        · rw [ite_eq_left (hr.mp h), ite_eq_left h, ihr h]
        · rw [ite_eq_right (fun h' => h (hr.mpr h')), ite_eq_right h]
  | @dual a b x x' ha hb hx _ ihx =>
      rw [word_eq_read_getD ws', hb, word_eq_read_getD ws, ha]
      simp only [WordNode.read]
      congr 1
      by_cases h : x < a
      · rw [ite_eq_left (hx.mp h), ite_eq_left h, ihx h]
      · rw [ite_eq_right (fun h' => h (hx.mpr h')), ite_eq_right h]

/-- Copy relation is symmetric. -/
theorem CopyRel.symm {ws ws' : WordProgram} {a b : ℕ} (h : CopyRel ws ws' a b) : CopyRel ws' ws b a := by
  induction h with
  | empty ha hb => exact .empty hb ha
  | letter ha hb => exact .letter hb ha
  | cat ha hb hl hr _ _ ihl ihr => exact .cat hb ha hl.symm hr.symm (fun h => ihl (hl.mpr h)) (fun h => ihr (hr.mpr h))
  | dual ha hb hx _ ihx => exact .dual hb ha hx.symm (fun h => ihx (hx.mpr h))

/-- Copy relation is transitive. -/
theorem CopyRel.trans {ws₁ ws₂ ws₃ : WordProgram} {a b c : ℕ} (h₁ : CopyRel ws₁ ws₂ a b) (h₂ : CopyRel ws₂ ws₃ b c) :
    CopyRel ws₁ ws₃ a c := by
  induction h₁ generalizing c with
  | empty ha hb =>
      cases h₂ with
      | empty _ hc => exact .empty ha hc
      | _ => simp_all
  | letter ha hb =>
      cases h₂ with
      | letter hb' hc =>
          rw [hb] at hb'
          cases hb'
          exact .letter ha hc
      | _ => simp_all
  | cat ha hb hl hr _ _ ihl ihr =>
      cases h₂ with
      | cat hb' hc hl' hr' hcl' hcr' =>
          rw [hb] at hb'
          cases hb'
          exact .cat ha hc (hl.trans hl') (hr.trans hr') (fun h => ihl h (hcl' (hl.mp h)))
            (fun h => ihr h (hcr' (hr.mp h)))
      | _ => simp_all
  | dual ha hb hx _ ihx =>
      cases h₂ with
      | dual hb' hc hx' hcx' =>
          rw [hb] at hb'
          cases hb'
          exact .dual ha hc (hx.trans hx') (fun h => ihx h (hcx' (hx.mp h)))
      | _ => simp_all

/-- **The spines of nodes of one shape are of one shape**, piece by piece, for one fuel. -/
theorem catSpine_copyRel {ws ws' : WordProgram} : ∀ (f : ℕ) {a b : ℕ}, CopyRel ws ws' a b →
    List.Forall₂ (CopyRel ws ws') (catSpine ws f a) (catSpine ws' f b)
  | 0, _, _, h => by
      simp only [catSpine]
      exact List.Forall₂.cons h List.Forall₂.nil
  | f + 1, a, b, h => by
      have h0 := h
      cases h with
      | empty ha hb =>
          simp only [catSpine, ha, hb]
          exact List.Forall₂.nil
      | letter ha hb =>
          simp only [catSpine, ha, hb]
          exact List.Forall₂.cons h0 List.Forall₂.nil
      | @cat _ _ l r l' r' ha hb hl hr hcl hcr =>
          simp only [catSpine, ha, hb]
          by_cases hlr : l < a ∧ r < a
          · rw [ite_eq_left hlr, ite_eq_left ⟨hl.mp hlr.1, hr.mp hlr.2⟩]
            exact List.Forall₂.cons (hcl hlr.1) (catSpine_copyRel f (hcr hlr.2))
          · rw [ite_eq_right hlr, ite_eq_right fun h' => hlr ⟨hl.mpr h'.1, hr.mpr h'.2⟩]
            exact List.Forall₂.cons h0 List.Forall₂.nil
      | dual ha hb _ _ =>
          simp only [catSpine, ha, hb]
          exact List.Forall₂.cons h0 List.Forall₂.nil

/-- The spine of a node within the fuel does not depend on the fuel. -/
theorem catSpine_fuel (ws : WordProgram) (a : ℕ) :
    ∀ (f f' : ℕ), a < f → a < f' → catSpine ws f a = catSpine ws f' a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro f f' hf hf'
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
  simp only [catSpine]
  cases hn : ws.getD a .empty with
  | cat c r =>
      simp only
      by_cases hcr : c < a ∧ r < a
      · rw [ite_eq_left hcr, ite_eq_left hcr, ih r hcr.2 g g' (by omega) (by omega)]
      · rw [ite_eq_right hcr, ite_eq_right hcr]
  | _ => rfl

/-- **The pieces of nodes of one shape are of one shape.** -/
theorem spinePieces_copyRel {ws ws' : WordProgram} {a b : ℕ} (h : CopyRel ws ws' a b) (ha : a < ws.length)
    (hb : b < ws'.length) : List.Forall₂ (CopyRel ws ws') (spinePieces ws a) (spinePieces ws' b) := by
  unfold spinePieces
  rw [catSpine_fuel ws a ws.length (ws.length + ws'.length) ha (by omega),
    catSpine_fuel ws' b ws'.length (ws.length + ws'.length) hb (by omega)]
  exact catSpine_copyRel _ h

/-- **The legs of the decoders of nodes of one shape are of one shape.** -/
theorem decoderLeg_copyRel {n : ℕ} {S : CouponSignature n} (NT : NodeTables S) {ws ws' : WordProgram} {a b : ℕ}
    (h : CopyRel ws ws' a b) (l : ℕ) (k : Fin S.coupons) :
    Option.Rel (CopyRel ws ws') (decoderLeg NT ws l a k) (decoderLeg NT ws' l b k) := by
  unfold decoderLeg
  cases hd : NT.decoder l
  · exact Option.Rel.none
  · simp only [↓reduceIte]
    cases h with
    | empty ha hb =>
        rw [ha, hb]
        exact Option.Rel.none
    | letter ha hb =>
        rw [ha, hb]
        exact Option.Rel.none
    | @cat _ _ c r c' r' ha hb hc hr _ hcr =>
        rw [ha, hb]
        cases (S.output k).getLast? with
        | none => exact Option.Rel.none
        | some x =>
            simp only
            by_cases hr0 : r < a
            · rw [(hcr hr0).word]
              by_cases hcond : c < a ∧ r < a ∧ (ws.word r).map NT.readLetter = [x]
              · rw [ite_eq_left hcond, ite_eq_left ⟨hc.mp hcond.1, hr.mp hcond.2.1, hcond.2.2⟩]
                exact Option.Rel.some (hcr hr0)
              · rw [ite_eq_right hcond, ite_eq_right fun h' => hcond ⟨hc.mpr h'.1, hr.mpr h'.2.1, h'.2.2⟩]
                exact Option.Rel.none
            · rw [ite_eq_right fun h' => hr0 h'.2.1, ite_eq_right fun h' => hr0 (hr.mpr h'.2.1)]
              exact Option.Rel.none
    | dual ha hb _ _ =>
        rw [ha, hb]
        exact Option.Rel.none

/-! ## The shape of a copy -/

/-- The node of the word program of a decorated program is its node without its decoration. -/
theorem getD_eraseDecorated (P : DecoProgram) (b : ℕ) : (eraseDecorated P).getD b .empty = (P.node b).eraseAt b := by
  unfold eraseDecorated DecoProgram.node
  by_cases hb : b < P.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hb), List.getD_eq_getElem _ _ hb, List.getElem_mapIdx]
  · rw [List.getD_eq_default _ _ (by simpa using hb), List.getD_eq_default _ _ (by omega)]
    rfl

/-- **The root of a copy has the shape of the node it copies**, in the word program of every extension of the copy. -/
theorem copyTree_copyRel (ws : WordProgram) (a : ℕ) : ∀ (ps : DecoProgram) (labs : List StrandStart)
    (P : DecoProgram), Ext (copyTree ws ps a labs).1 P → CopyRel ws (eraseDecorated P) a (copyTree ws ps a labs).2 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ps labs P hP
  have hroot : ∀ (Q : DecoProgram) (m : DecoNode), Ext (Q ++ [m]) P →
      (eraseDecorated P).getD Q.length .empty = m.eraseAt Q.length := by
    intro Q m hQ
    obtain ⟨extra, rfl⟩ := hQ
    rw [getD_eraseDecorated, DecoProgram.node_append _ _ (by simp), DecoProgram.node_push]
  revert hP
  rw [copyTree]
  split
  · rename_i hn
    intro hP
    exact CopyRel.empty hn (hroot ps _ hP)
  · rename_i x d hn
    intro hP
    exact CopyRel.letter hn (hroot ps _ hP)
  · rename_i l r hn
    by_cases hl : l < a <;> by_cases hr : r < a <;>
      simp only [hl, hr, dite_true, dite_false, ite_true, ite_false, List.take_zero, List.drop_zero,
        DecoProgram.push] <;> intro hP
    · set c := copyTree ws ps l (labs.take (ws.word l).length) with hc
      set c' := copyTree ws c.1 r (labs.drop (ws.word l).length) with hc'
      have e2 : Ext c.1 c'.1 := copyTree_ext ws r c.1 _
      have lt1 : c.2 < c.1.length := copyTree_lt ws l ps _
      have lt2 : c'.2 < c'.1.length := copyTree_lt ws r c.1 _
      have eP : Ext c'.1 P := (show Ext c'.1 (c'.1 ++ [DecoNode.cat c.2 c'.2]) from ⟨_, rfl⟩).trans hP
      exact CopyRel.cat hn (hroot c'.1 _ hP) (iff_of_true hl (lt_of_lt_of_le lt1 e2.length)) (iff_of_true hr lt2)
        (fun _ => ih l hl ps _ P (e2.trans eP)) (fun _ => ih r hr c.1 _ P eP)
    · set c := copyTree ws ps l (labs.take (ws.word l).length) with hc
      have lt1 : c.2 < c.1.length := copyTree_lt ws l ps _
      have eP : Ext c.1 P := (show Ext c.1 (c.1 ++ [DecoNode.cat c.2 c.1.length]) from ⟨_, rfl⟩).trans hP
      exact CopyRel.cat hn (hroot c.1 _ hP) (iff_of_true hl lt1) (iff_of_false hr (lt_irrefl _))
        (fun _ => ih l hl ps _ P eP) (fun h => absurd h hr)
    · set c' := copyTree ws ps r labs with hc'
      have lt2 : c'.2 < c'.1.length := copyTree_lt ws r ps _
      have eP : Ext c'.1 P := (show Ext c'.1 (c'.1 ++ [DecoNode.cat c'.1.length c'.2]) from ⟨_, rfl⟩).trans hP
      exact CopyRel.cat hn (hroot c'.1 _ hP) (iff_of_false hl (lt_irrefl _)) (iff_of_true hr lt2)
        (fun h => absurd h hl) (fun _ => ih r hr ps _ P eP)
    · exact CopyRel.cat hn (hroot ps _ hP) (iff_of_false hl (lt_irrefl _)) (iff_of_false hr (lt_irrefl _))
        (fun h => absurd h hl) (fun h => absurd h hr)
  · rename_i x hn
    by_cases hx : x < a <;> simp only [hx, dite_true, dite_false, ite_true, ite_false, DecoProgram.push] <;>
      intro hP
    · set c := copyTree ws ps x labs.reverse with hc
      have lt1 : c.2 < c.1.length := copyTree_lt ws x ps _
      have eP : Ext c.1 P := (show Ext c.1 (c.1 ++ [DecoNode.dual c.2]) from ⟨_, rfl⟩).trans hP
      exact CopyRel.dual hn (hroot c.1 _ hP) (iff_of_true hx lt1) (fun _ => ih x hx ps _ P eP)
    · exact CopyRel.dual hn (hroot ps _ hP) (iff_of_false hx (lt_irrefl _)) (fun h => absurd h hx)

end SymPlGH.Record.Direct
