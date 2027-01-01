module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoCost

/-!
# The data of the nodes of the decorated program, node by node

Lemma 14.37 (the positions are never expanded).

The memo step reads, at every node of the decorated program, its last selected letter in both orientations, the
current after a transport through its port word, through all but the last letter of it, and the last current of the
port word. These are summaries of the expanded word of the node with a rule at each kind of node (`sumRead`), so they
come from one pass over the program (`sumOf_getD`), without expanding a word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH.Record.Direct (DecoProgram DecoNode DecoWord DecoLetter Letter Word eraseDecorated trW)

/-! ## Summaries of the expanded words by one pass -/

section Summary

variable {α : Type}

/-- One step of a pass of summaries: the summary of the next node from the summaries before it. -/
def sumStep (sRead : (ℕ → α) → DecoNode → α) (d : α) (acc : List α) (n : DecoNode) : List α :=
  acc ++ [sRead (fun j => acc.getD j d) n]

/-- **The summaries of all nodes**, by one pass. -/
def sumOf (sRead : (ℕ → α) → DecoNode → α) (d : α) (P : DecoProgram) : List α :=
  P.foldl (sumStep sRead d) []

/-- Reading the summaries of the nodes at `i` is the summary of the node word at `i`. -/
theorem getD_map_summary (s : DecoWord → α) (l : List DecoWord) (i : ℕ) :
    (l.map s).getD i (s []) = s (l.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- The summaries of a fold of node words. -/
theorem sum_foldl (s : DecoWord → α) (sRead : (ℕ → α) → DecoNode → α)
    (hread : ∀ (w : ℕ → DecoWord) (n : DecoNode), sRead (fun j => s (w j)) n = s (n.read w)) :
    ∀ (ps : DecoProgram) (acc : List DecoWord),
      ps.foldl (sumStep sRead (s [])) (acc.map s) = (DecoProgram.wordsFrom acc ps).map s
  | [], _ => rfl
  | n :: ps, acc => by
      rw [List.foldl_cons, DecoProgram.wordsFrom, ← sum_foldl s sRead hread ps]
      congr 1
      simp only [sumStep, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [← hread]
      congr 1
      funext j
      exact getD_map_summary s acc j

/-- **The pass of summaries gives the summary of the expanded word of every node.** -/
theorem sumOf_getD (s : DecoWord → α) (sRead : (ℕ → α) → DecoNode → α)
    (hread : ∀ (w : ℕ → DecoWord) (n : DecoNode), sRead (fun j => s (w j)) n = s (n.read w)) (P : DecoProgram)
    (i : ℕ) : (sumOf sRead (s []) P).getD i (s []) = s (P.word i) := by
  have h := sum_foldl s sRead hread P []
  simp only [List.map_nil] at h
  unfold sumOf DecoProgram.word
  rw [h, getD_map_summary]

end Summary

/-! ## The summary of a node -/

section Node

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- **The data of a node**: the last letter of its decorated word (its letter, its start and the product of its
decorations), forward and dual, and the current after a transport through the letters, through all but the last
letter, forward and dual. -/
structure NodeSum (R : RecordDatum L) where
  lastF : Option (Letter × (ℕ × ℕ) × R.Perms)
  lastD : Option (Letter × (ℕ × ℕ) × R.Perms)
  trF : ℕ → ℕ
  trD : ℕ → ℕ
  trInitF : ℕ → ℕ
  trInitD : ℕ → ℕ

variable (tr : Letter → ℕ → ℕ) (D : DecoReading R)

/-- The letter, the start and the product of the decorations of a decorated letter. -/
def letterInfo (t : DecoLetter) : Letter × (ℕ × ℕ) × R.Perms := (t.1, t.2.1, (t.2.2.map D.decoVal).prod)

/-- **The data of a decorated word.** -/
def wordSum (w : DecoWord) : NodeSum R where
  lastF := w.getLast?.map (letterInfo D)
  lastD := w.head?.map fun t => letterInfo D (DecoLetter.dual t)
  trF := fun N => trW tr (w.map Prod.fst) N
  trD := fun N => trW tr ((w.reverse.map DecoLetter.dual).map Prod.fst) N
  trInitF := fun N => trW tr (w.map Prod.fst).dropLast N
  trInitD := fun N => trW tr ((w.reverse.map DecoLetter.dual).map Prod.fst).dropLast N

/-- **The data of a node from the data of the nodes it refers to.** -/
def sumRead (g : ℕ → NodeSum R) : DecoNode → NodeSum R
  | .empty => ⟨none, none, id, id, id, id⟩
  | .letter p => ⟨some (p.1, p.2, 1), some ((p.1.1, !p.1.2), p.2, 1), tr p.1, tr (p.1.1, !p.1.2), id, id⟩
  | .cat l r =>
      ⟨(g r).lastF.or (g l).lastF, (g l).lastD.or (g r).lastD, (g l).trF ∘ (g r).trF, (g r).trD ∘ (g l).trD,
        if (g r).lastF = none then (g l).trInitF else (g l).trF ∘ (g r).trInitF,
        if (g l).lastD = none then (g r).trInitD else (g r).trD ∘ (g l).trInitD⟩
  | .dual j => ⟨(g j).lastD, (g j).lastF, (g j).trD, (g j).trF, (g j).trInitD, (g j).trInitF⟩
  | .deco h j =>
      ⟨(g j).lastF.map fun x => (x.1, x.2.1, D.decoVal h * x.2.2),
        (g j).lastD.map fun x => (x.1, x.2.1, D.decoVal h * x.2.2), (g j).trF, (g j).trD, (g j).trInitF,
        (g j).trInitD⟩

/-- The transport along a concatenation is the composite of the transports. -/
alias trW_append' := SymPlGH.Record.Direct.trW_append

/-- The data of a node read from the data of its references is the data of its expanded word. -/
theorem sumRead_read (w : ℕ → DecoWord) (n : DecoNode) :
    sumRead tr D (fun j => wordSum tr D (w j)) n = wordSum tr D (n.read w) := by
  have hdd : ∀ t : DecoLetter, DecoLetter.dual (DecoLetter.dual t) = t := decoLetter_dual_dual
  cases n with
  | empty => rfl
  | letter p =>
      simp only [sumRead, wordSum, DecoNode.read]
      congr 1
  | cat l r =>
      simp only [sumRead, wordSum, DecoNode.read]
      congr 1
      · rw [List.getLast?_append]; cases (w r).getLast? <;> simp
      · rw [List.head?_append]; cases (w l).head? <;> simp
      · funext N; simp [List.map_append, trW_append']
      · funext N; simp [List.reverse_append, List.map_append, trW_append']
      · by_cases hr : w r = []
        · funext N; simp [hr]
        · have hne : (w r).map Prod.fst ≠ [] := by simpa using hr
          have h1 : Option.map (letterInfo D) (w r).getLast? ≠ none := by simpa using hr
          funext N
          simp only [h1, ↓reduceIte]
          simp only [Function.comp, List.map_append]
          rw [List.dropLast_append_of_ne_nil hne, trW_append']
      · by_cases hl : w l = []
        · funext N; simp [hl]
        · have hne : ((w l).reverse.map DecoLetter.dual).map Prod.fst ≠ [] := by simpa using hl
          have h1 : Option.map (fun t => letterInfo D (DecoLetter.dual t)) (w l).head? ≠ none := by simpa using hl
          funext N
          simp only [h1, ↓reduceIte]
          simp only [Function.comp, List.reverse_append, List.map_append]
          rw [List.dropLast_append_of_ne_nil hne, trW_append']
  | dual j =>
      simp only [sumRead, wordSum, DecoNode.read]
      congr 1
      · rw [List.getLast?_map, List.getLast?_reverse]
        cases (w j).head? <;> simp
      · rw [List.head?_map, List.head?_reverse]
        cases (w j).getLast? <;> simp [hdd]
      all_goals (funext N; simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, hdd])
  | deco h j =>
      simp only [sumRead, wordSum, DecoNode.read]
      congr 1
      · rw [List.getLast?_map]
        cases (w j).getLast? <;> simp [letterInfo, DecoLetter.decorate]
      · rw [List.head?_map]
        cases (w j).head? <;> simp [letterInfo, DecoLetter.decorate, DecoLetter.dual]
      all_goals (funext N; simp [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.decorate,
        DecoLetter.dual])

/-! ## The quantities read by the memo step -/

variable (P : DecoProgram)

/-- The forward decorated word of a node is its word. -/
theorem decoWordAt_true (i : ℕ) : decoWordAt P i true = P.word i := rfl

/-- The backward decorated word of a node is the reversed dual word. -/
theorem decoWordAt_false (i : ℕ) : decoWordAt P i false = (P.word i).reverse.map DecoLetter.dual := rfl

/-- **The current after a transport through a port word**, from the data of the node. -/
theorem trW_pw (i : ℕ) (b : Bool) (N : ℕ) :
    trW tr (pw (eraseDecorated P) i b) N =
      if b then (wordSum tr D (P.word i)).trD N else (wordSum tr D (P.word i)).trF N := by
  rw [pw_erase]
  cases b <;> rfl

/-- **The current after a transport through all but the last letter of a port word.** -/
theorem trW_pw_dropLast (i : ℕ) (b : Bool) (N : ℕ) :
    trW tr (pw (eraseDecorated P) i b).dropLast N =
      if b then (wordSum tr D (P.word i)).trInitD N else (wordSum tr D (P.word i)).trInitF N := by
  rw [pw_erase]
  cases b <;> rfl

/-- **The last current of a port word.** -/
theorem lastCur_pw (i : ℕ) (b : Bool) :
    lastCur (pw (eraseDecorated P) i b) =
      ((if b then (wordSum tr D (P.word i)).lastD else (wordSum tr D (P.word i)).lastF).map
        (fun x => x.1.1)).getD 0 := by
  rw [pw_erase]
  unfold lastCur
  cases b
  · simp [wordSum, decoWordAt_true, List.getLast?_map, Option.map_map, letterInfo, Function.comp_def]
  · simp [wordSum, decoWordAt_false, List.getLast?_reverse, Option.map_map, letterInfo, Function.comp_def,
      DecoLetter.dual]

end Node

/-! ## The data of the nodes as finite tables -/

section Tables

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  (tr : Letter → ℕ → ℕ) (D : DecoReading R) (Gl : List ℕ)

/-- **A map of currents as a table**: at every position of the listed currents, the position of its image. -/
def tabOf (f : ℕ → ℕ) : List ℕ := Gl.map fun N => Gl.idxOf (f N)

/-- The composite of two tables. -/
def tabComp (tf tg : List ℕ) : List ℕ := tg.map fun q => tf.getD q 0

/-- The value of a table at a listed current. -/
def tabApply (t : List ℕ) (N : ℕ) : ℕ := Gl.getD (t.getD (Gl.idxOf N) 0) 0

/-- Applying the table of `f` at a current of the list gives `f` of it. -/
theorem tabApply_tabOf {f : ℕ → ℕ} (hf : ∀ N ∈ Gl, f N ∈ Gl) {N : ℕ} (hN : N ∈ Gl) :
    tabApply Gl (tabOf Gl f) N = f N := by
  unfold tabApply tabOf
  have hi : Gl.idxOf N < Gl.length := List.idxOf_lt_length_of_mem hN
  have hj : Gl.idxOf (f N) < Gl.length := List.idxOf_lt_length_of_mem (hf N hN)
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_idxOf hi,
    List.getElem?_eq_getElem hj, List.getElem_idxOf hj]

/-- Composing the tables of `f` and `g` gives the table of `f ∘ g`. -/
theorem tabComp_tabOf {f g : ℕ → ℕ} (hg : ∀ N ∈ Gl, g N ∈ Gl) :
    tabComp (tabOf Gl f) (tabOf Gl g) = tabOf Gl (f ∘ g) := by
  unfold tabComp tabOf
  rw [List.map_map]
  refine List.map_congr_left fun N hN => ?_
  have hj : Gl.idxOf (g N) < Gl.length := List.idxOf_lt_length_of_mem (hg N hN)
  simp only [Function.comp]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some, List.getElem_idxOf hj]

/-- The data of a node as finite tables. -/
abbrev NodeTab (R : RecordDatum L) :=
  Option (Letter × (ℕ × ℕ) × R.Perms) × Option (Letter × (ℕ × ℕ) × R.Perms) × List ℕ × List ℕ × List ℕ × List ℕ

/-- The tables of the data of a node. -/
def sumTab (s : NodeSum R) : NodeTab R :=
  (s.lastF, s.lastD, tabOf Gl s.trF, tabOf Gl s.trD, tabOf Gl s.trInitF, tabOf Gl s.trInitD)

/-- **The tables of a node from the tables of the nodes it refers to.** -/
def readTab (g : ℕ → NodeTab R) : DecoNode → NodeTab R
  | .empty => (none, none, tabOf Gl id, tabOf Gl id, tabOf Gl id, tabOf Gl id)
  | .letter p => (some (p.1, p.2, 1), some ((p.1.1, !p.1.2), p.2, 1), tabOf Gl (tr p.1),
      tabOf Gl (tr (p.1.1, !p.1.2)), tabOf Gl id, tabOf Gl id)
  | .cat l r =>
      ((g r).1.or (g l).1, (g l).2.1.or (g r).2.1, tabComp (g l).2.2.1 (g r).2.2.1,
        tabComp (g r).2.2.2.1 (g l).2.2.2.1,
        if (g r).1 = none then (g l).2.2.2.2.1 else tabComp (g l).2.2.1 (g r).2.2.2.2.1,
        if (g l).2.1 = none then (g r).2.2.2.2.2 else tabComp (g r).2.2.2.1 (g l).2.2.2.2.2)
  | .dual j => ((g j).2.1, (g j).1, (g j).2.2.2.1, (g j).2.2.1, (g j).2.2.2.2.2, (g j).2.2.2.2.1)
  | .deco h j =>
      ((g j).1.map fun x => (x.1, x.2.1, D.decoVal h * x.2.2),
        (g j).2.1.map fun x => (x.1, x.2.1, D.decoVal h * x.2.2), (g j).2.2.1, (g j).2.2.2.1, (g j).2.2.2.2.1,
        (g j).2.2.2.2.2)

variable {Gl}

/-- The transport along a word keeps currents in the list. -/
theorem trW_mem_list (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) : ∀ (w : Word) (N : ℕ), N ∈ Gl → trW tr w N ∈ Gl
  | [], _, hN => hN
  | x :: w, N, hN => hG x _ (trW_mem_list hG w N hN)

/-- The tables read from the tables of the references are the tables of the data of the node. -/
theorem readTab_read (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (w : ℕ → DecoWord) (n : DecoNode) :
    readTab tr D Gl (fun j => sumTab Gl (wordSum tr D (w j))) n = sumTab Gl (wordSum tr D (n.read w)) := by
  have hT : ∀ (v : List Letter), ∀ N ∈ Gl, trW tr v N ∈ Gl := fun v N hN => trW_mem_list tr hG v N hN
  rw [← sumRead_read tr D w n]
  cases n with
  | empty => rfl
  | letter p => rfl
  | cat l r =>
      simp only [readTab, sumTab, sumRead]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
      · exact tabComp_tabOf Gl (hT _)
      · exact tabComp_tabOf Gl (hT _)
      · by_cases h : (wordSum tr D (w r)).lastF = none
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]
          exact tabComp_tabOf Gl (hT _)
      · by_cases h : (wordSum tr D (w l)).lastD = none
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]
          exact tabComp_tabOf Gl (hT _)
  | dual j => rfl
  | deco h j => rfl

variable (Gl) in
/-- **The tables of all nodes**, by one pass. -/
def nodeTabs (P : DecoProgram) : List (NodeTab R) :=
  sumOf (readTab tr D Gl) (sumTab Gl (wordSum tr D [])) P

variable (Gl) in
/-- **The pass gives the tables of the data of every node.** -/
theorem nodeTabs_getD (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (P : DecoProgram) (i : ℕ) :
    (nodeTabs tr D Gl P).getD i (sumTab Gl (wordSum tr D [])) = sumTab Gl (wordSum tr D (P.word i)) :=
  sumOf_getD (fun w => sumTab Gl (wordSum tr D w)) (readTab tr D Gl) (readTab_read tr D hG) P i

end Tables

end SymPlGH.Evaluation.Odd.Record.EvenProg
