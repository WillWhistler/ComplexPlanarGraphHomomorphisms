module

public import SymPlGH.Even.Direct.RecordDecorated

/-!
# Cuts of the word program through the decorated word program

The proof of Lemma 14.34 (a cut descends one path of the
current program and writes the two pieces at each node of it) and Lemma 14.23 (the word program).
The word program of a drawing is a decorated word program without decorations (`liftWords`), and a
decorated word program without decorations is a word program (`eraseDecorated`), the expansions
agreeing letter by letter (`word_eraseDecorated`). The cut of a decorated program therefore cuts the
word program: `WordProgram.cut` appends to the word program the nodes of one path and returns the
address of the prefix or the suffix of the expansion of a node (`WordProgram.cut_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A node of the word program as a node of a decorated program (labels unused). -/
def liftWordNode : WordNode ℕ ℕ → DecoNode
  | .empty => .empty
  | .letter a o => .letter ((a,o),(0,0))
  | .cat x y => .cat x y
  | .dual x => .dual x

/-- The word program as a decorated program. -/
def liftWords (ws : WordProgram) : DecoProgram := ws.map liftWordNode

/-- A decorated node at the address `k` without its decoration: a decoration node becomes the
concatenation of its child with the address `k` itself, which reads the empty word there. -/
def DecoNode.eraseAt (k : ℕ) : DecoNode → WordNode ℕ ℕ
  | .empty => .empty
  | .letter p => .letter p.1.1 p.1.2
  | .cat x y => .cat x y
  | .dual x => .dual x
  | .deco _ i => .cat i k

/-- The word program of a decorated program. -/
def eraseDecorated (ps : DecoProgram) : WordProgram := ps.mapIdx fun k n => n.eraseAt k

/-- The erasure of an appended program: the appended nodes are erased at their addresses. -/
theorem eraseDecorated_append (ps qs : DecoProgram) :
    eraseDecorated (ps ++ qs) = eraseDecorated ps ++ qs.mapIdx fun k n => n.eraseAt (k + ps.length) := by
  unfold eraseDecorated
  rw [List.mapIdx_append]

/-- A decorated program without decoration nodes. -/
def DecoProgram.Plain (ps : DecoProgram) : Prop := ∀ n ∈ ps, ∀ h i, n ≠ .deco h i

/-- Erasing the lifted words gives the word program back. -/
theorem eraseDecorated_liftWords (ws : WordProgram) : eraseDecorated (liftWords ws) = ws := by
  unfold eraseDecorated liftWords
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_mapIdx, List.getElem_map]
    cases ws[i] <;> rfl

/-- The lifted words are plain. -/
theorem plain_liftWords (ws : WordProgram) : (liftWords ws).Plain := by
  intro n hn h i e
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hn
  cases m <;> simp [liftWordNode] at e

/-- Reading a node and erasing is reading the erased node on erased words. -/
theorem read_eraseAt (acc : List DecoWord) (n : DecoNode) :
    (n.read fun i => acc.getD i []).map Prod.fst =
      WordNode.read (fun i => (acc.map fun w => w.map Prod.fst).getD i []) (n.eraseAt acc.length) := by
  have getD_map : ∀ i, (acc.map fun w => w.map Prod.fst).getD i [] = (acc.getD i []).map Prod.fst := by
    intro i
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases acc[i]? <;> rfl
  cases n with
  | empty => rfl
  | letter p => rfl
  | cat x y =>
      simp only [DecoNode.read, DecoNode.eraseAt, WordNode.read, List.map_append]
      rw [getD_map, getD_map]
  | dual x =>
      simp only [DecoNode.read, DecoNode.eraseAt, WordNode.read, getD_map, WordNode.dualWord, List.map_map,
        List.map_reverse]
      rfl
  | deco h x =>
      simp only [DecoNode.read, DecoNode.eraseAt, WordNode.read, getD_map, List.map_map]
      have off : (acc.getD acc.length []) = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_refl _)]
        rfl
      rw [off, List.map_nil, List.append_nil]
      rfl

/-- The erased words read from a decorated program are the words of the erased program. -/
theorem wordsFrom_erase (acc : List DecoWord) (ps : DecoProgram) :
    (DecoProgram.wordsFrom acc ps).map (fun w => w.map Prod.fst) =
      WordProgram.readsFrom (acc.map fun w => w.map Prod.fst) (ps.mapIdx fun k n => n.eraseAt (acc.length + k)) := by
  induction ps generalizing acc with
  | nil => rfl
  | cons n rest ih =>
      rw [List.mapIdx_cons]
      simp only [DecoProgram.wordsFrom, WordProgram.readsFrom, Nat.add_zero]
      rw [ih, List.map_append, List.map_singleton, read_eraseAt acc n]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp only [List.getElem_mapIdx, List.length_append, List.length_singleton]
        congr 1
        omega

/-- **Erasing the decorations keeps the expansions** of every node. -/
theorem word_eraseDecorated (ps : DecoProgram) (i : ℕ) :
    (ps.word i).map Prod.fst = (eraseDecorated ps).word i := by
  unfold DecoProgram.word WordProgram.word WordProgram.reads
  have := wordsFrom_erase [] ps
  simp only [List.map_nil, List.length_nil, Nat.zero_add] at this
  rw [eraseDecorated, ← this, List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (DecoProgram.wordsFrom [] ps)[i]? <;> rfl

/-- Pushing a node that is not a decoration keeps a program plain. -/
theorem plain_push {ps : DecoProgram} (plain : ps.Plain) {n : DecoNode} (hn : ∀ h i, n ≠ .deco h i) :
    (ps.push n).1.Plain := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact plain m h
  · rw [List.mem_singleton.mp h]; exact hn

/-- **A cut of a plain program is plain.** -/
theorem plain_piece (ps : DecoProgram) (plain : ps.Plain) : ∀ (i k : ℕ) (front : Bool),
    (ps.piece i k front).1.Plain := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  have noDeco : ∀ h j, ps.node i ≠ .deco h j := by
    intro h j e
    unfold DecoProgram.node at e
    rw [List.getD_eq_getElem?_getD] at e
    cases hi : ps[i]? with
    | none => rw [hi] at e; exact DecoNode.noConfusion e
    | some m => rw [hi] at e; exact plain m (List.mem_of_getElem? hi) h j e
  rw [DecoProgram.piece]
  have pushEmpty : (ps.push .empty).1.Plain := plain_push plain (fun _ _ e => DecoNode.noConfusion e)
  generalize hn : ps.node i = n
  split_ifs
  · exact plain
  · exact plain
  · exact pushEmpty
  all_goals
    cases n <;> (try dsimp only) <;> (try split_ifs) <;> first
      | exact plain
      | exact pushEmpty
      | exact ih _ (by assumption) _ _
      | exact plain_push (ih _ (by assumption) _ _) (fun _ _ e => DecoNode.noConfusion e)
      | exact absurd hn (noDeco _ _)

/-- **The cut of the word program** at a node: the program with the nodes of one path appended,
and the address of the first `k` letters (`front`) or of all but the first `k`. -/
def WordProgram.cut (ws : WordProgram) (i k : ℕ) (front : Bool) : WordProgram × ℕ :=
  let q := (liftWords ws).piece i k front
  (eraseDecorated q.1,q.2)

/-- A cut extends the word program and its address spells the prefix or the suffix of the word. -/
theorem WordProgram.cut_spec (ws : WordProgram) (i k : ℕ) (front : Bool) :
    (∃ extra, (ws.cut i k front).1 = ws ++ extra) ∧
      (ws.cut i k front).1.word (ws.cut i k front).2 =
        if front then (ws.word i).take k else (ws.word i).drop k := by
  obtain ⟨⟨extra,he⟩,val⟩ := DecoProgram.piece_spec (liftWords ws) i k front
  refine ⟨⟨extra.mapIdx fun k n => n.eraseAt (k + (liftWords ws).length),?_⟩,?_⟩
  · simp only [WordProgram.cut, he, eraseDecorated_append, eraseDecorated_liftWords]
  · simp only [WordProgram.cut]
    rw [← word_eraseDecorated, val,
      ← eraseDecorated_liftWords ws, ← word_eraseDecorated, eraseDecorated_liftWords]
    split_ifs <;> simp [List.map_take, List.map_drop]

end SymPlGH.Record.Direct
