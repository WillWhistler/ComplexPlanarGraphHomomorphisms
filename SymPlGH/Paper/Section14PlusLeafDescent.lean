module

public import SymPlGH.Paper.Section14PlusWrapAddress
public import SymPlGH.Paper.Section14DecorationsRecordStarts
public import SymPlGH.Paper.Section14PlusDiscNamesCorr
public import SymPlGH.Even.Direct.OwnerCopies
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# The leaf of a letter of a flattened node (Lemma 14.47)

From a flattened node `w`, an occurrence `x₀` on its path and a position `p` in its word, the descent along the child
slots (`Record.slotOf`: a concatenation to its first or second part by the position, a dual to its node read
reversed) reaches the node of a letter of the program of `D⁺`. Each step prepends the slot to the occurrence
(`partOcc`), so the occurrence reached is on the path of the leaf and its letter is the letter of `x₀` at `p`
(`leafDesc_spec`). The descent is a fold over the nodes of the program from the last one down (`leafDescOf`), one step
at each node (`descStep`), which is the form of its program.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CoreProg (wordLens wordLens_eq)

/-! ## The words of the nodes -/

/-- The word of a node of a program is its instruction read on the words of the earlier nodes. -/
theorem leafDesc_word_read (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    ws.word i = (ws.getD i .empty).read (fun j => if j < i then ws.word j else []) := by
  have hn : ws[i]? = some (ws.getD i .empty) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  rw [WordProgram.word_of_getElem? ws hn]
  congr 1
  funext j
  split_ifs with h
  · exact WordProgram.word_take ws h hi.le
  · exact WordProgram.word_of_le _ (by rw [List.length_take]; omega)

/-- The lengths of the words of a program. -/
theorem wordLens_getD_len (ws : WordProgram) (a : ℕ) : (wordLens ws).getD a 0 = (ws.word a).length := by
  rw [wordLens_eq]
  unfold WordProgram.word
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws.reads[a]? <;> rfl

/-- **The letter of a block of a child**: the letter `p'` of the block of the child at the offset `d` of `m` letters
inside the block `B` of its parent is the letter of `B` at `d + p'`, or at `d + m - 1 - p'` when it is read reversed. -/
theorem blockLetter_subBlockAt (ws : WordProgram) {Q X d : ℕ} {b : Bool} (B : OccBlock)
    (hdm : d + (ws.word X).length ≤ (ws.word Q).length) {p' : ℕ} (hp' : p' < (ws.word X).length) :
    blockLetter ws X (subBlock (ws.word Q).length d (ws.word X).length b B) p' =
      blockLetter ws Q B (d + if b then (ws.word X).length - 1 - p' else p') := by
  unfold blockLetter subBlock
  cases hB : B.rev <;> cases b <;> simp <;> omega

/-! ## One step of the descent -/

/-- An entry of the descent: a node, the code of its instruction (`wordNodeCode`) and the length of the word of its
first child. -/
abbrev DescEntry := ℕ × (ℕ × ℕ × ℕ) × ℕ

/-- A state of the descent: the node, the position in its word and the slots prepended so far, the last first. -/
abbrev DescState := ℕ × ℕ × List (ℕ × ℕ)

/-- The entry of the descent at the node `k` of a program with the lengths `lens` of its words. -/
def descEntry (ws : WordProgram) (lens : List ℕ) (k : ℕ) : DescEntry :=
  (k, SymPlGH.Record.Direct.wordNodeCode (ws.getD k .empty),
    lens.getD (SymPlGH.Record.Direct.wordNodeCode (ws.getD k .empty)).2.1 0)

/-- **One step of the descent** at an entry: at its node, a concatenation passes to its first part when the position
is inside it and to its second part otherwise, a dual to its node at the reversed position; other nodes and states
are kept. -/
def descStep (s : DescState) (e : DescEntry) : DescState :=
  if s.1 = e.1 then
    if e.2.1.1 = 3 then
      if e.2.1.2.1 < e.1 then
        if s.2.1 < e.2.2 then (e.2.1.2.1, s.2.1, (e.1, 0) :: s.2.2)
        else (e.2.1.2.2, s.2.1 - e.2.2, (e.1, 1) :: s.2.2)
      else (e.2.1.2.2, s.2.1, (e.1, 1) :: s.2.2)
    else if e.2.1.1 = 4 then (e.2.1.2.1, e.2.2 - 1 - s.2.1, (e.1, 0) :: s.2.2)
    else s
  else s

/-- **The descent from the node `w` at the position `p`**: the steps at all nodes of the program, the last first. -/
def leafDescOf (ws : WordProgram) (lens : List ℕ) (w p : ℕ) : DescState :=
  ((List.range ws.length).reverse.map (descEntry ws lens)).foldl descStep (w, p, [])

/-! ## The descent in the flattened program of a record -/

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The invariant of the descent** before the nodes below `k`: the node is flattened, later than `k` only when it
is a letter, the position is inside its word, the occurrence with the slots is on its path, and its letter there is
the letter of `x₀` at `p₀`. -/
def DescInv (x₀ : Occ) (w p₀ k : ℕ) (s : DescState) : Prop :=
  s.1 < Cat.n0 r.program ∧ (s.1 < k ∨ ∃ c o, (Record.tws Cat K r).getD s.1 .empty = .letter c o) ∧
    s.2.1 < Record.flen Cat K r s.1 ∧
    ((s.2.2 ++ x₀.1, x₀.2) : Occ) ∈ (Record.ribbonDiagram Cat K r).path s.1 ∧
    blockLetter (Record.tws Cat K r) s.1 (Record.occOf Cat K r (s.2.2 ++ x₀.1, x₀.2)) s.2.1 =
      blockLetter (Record.tws Cat K r) w (Record.occOf Cat K r x₀) p₀ ∧
    ((Record.tws Cat K r).word s.1)[s.2.1]?.map Prod.fst = ((Record.tws Cat K r).word w)[p₀]?.map Prod.fst

variable {Cat K r}

/-- A step of the descent through a child slot keeps the invariant. -/
theorem descInv_slot (hw : (Record.ribbonDiagram Cat K r).PathsWF) {x₀ : Occ} {w p₀ k i p c X d p' : ℕ}
    {rb : Bool} {acc : List (ℕ × ℕ)} (hin : i < Cat.n0 r.program) (hX : X < i) (hXk : X < k)
    (hs : Record.slotOf Cat K r i c = some (X, d, rb)) (hp' : p' < Record.flen Cat K r X)
    (hdm : d + Record.flen Cat K r X ≤ Record.flen Cat K r i)
    (hpos : p = d + if rb then Record.flen Cat K r X - 1 - p' else p')
    (h : DescInv Cat K r x₀ w p₀ (k + 1) (i, p, acc))
    (hlet : ((Record.tws Cat K r).word X)[p']?.map Prod.fst = ((Record.tws Cat K r).word i)[p]?.map Prod.fst) :
    DescInv Cat K r x₀ w p₀ k (X, p', (i, c) :: acc) := by
  obtain ⟨-, -, -, hx, hbl, hl⟩ := h
  have hm := subBlock_mem_path hw hin hX hs (by omega) hx
  refine ⟨hX.trans hin, Or.inl hXk, hp', hm.1, ?_, hlet.trans hl⟩
  refine Eq.trans ?_ hbl
  change blockLetter (Record.tws Cat K r) X (Record.occOf Cat K r (partOcc i c (acc ++ x₀.1, x₀.2))) p' = _
  rw [hm.2]
  unfold Record.flen at hdm hp' hpos
  rw [blockLetter_subBlockAt _ _ hdm hp', ← hpos]

set_option maxHeartbeats 1000000 in
/-- **One step of the descent keeps the invariant.** -/
theorem descInv_step (hw : (Record.ribbonDiagram Cat K r).PathsWF) {x₀ : Occ} {w p₀ k : ℕ} {s : DescState}
    (h : DescInv Cat K r x₀ w p₀ (k + 1) s) :
    DescInv Cat K r x₀ w p₀ k (descStep s (descEntry (Record.tws Cat K r) (wordLens (Record.tws Cat K r)) k)) := by
  obtain ⟨i, p, acc⟩ := s
  have h' := h
  obtain ⟨hin, hk, hp, hx, hbl, hl⟩ := h
  dsimp only at hin hk hp hx hbl hl
  by_cases hik : i = k
  swap
  · have e : descStep (i, p, acc) (descEntry (Record.tws Cat K r) (wordLens (Record.tws Cat K r)) k) =
        (i, p, acc) := by simp [descStep, descEntry, hik]
    rw [e]
    refine ⟨hin, ?_, hp, hx, hbl, hl⟩
    rcases hk with hk | hk
    · exact Or.inl (by simp only at hk ⊢; omega)
    · exact Or.inr hk
  subst hik
  have hlen : i < (Record.tws Cat K r).length := by
    by_contra hc
    simp only [Record.flen] at hp
    rw [WordProgram.word_of_le _ (by omega)] at hp
    simp at hp
  have hread := leafDesc_word_read (Record.tws Cat K r) hlen
  have hfl : ∀ a, (wordLens (Record.tws Cat K r)).getD a 0 = Record.flen Cat K r a := fun a =>
    wordLens_getD_len _ a
  have hfl' : ∀ a, ((wordLens (Record.tws Cat K r))[a]?).getD 0 = Record.flen Cat K r a := fun a => by
    rw [← List.getD_eq_getElem?_getD]; exact hfl a
  cases hn : (Record.tws Cat K r).getD i .empty with
  | empty =>
    rw [hn] at hread
    simp only [Record.flen, hread, WordNode.read] at hp
    simp at hp
  | letter c o =>
    have hn' := hn
    rw [List.getD_eq_getElem?_getD] at hn'
    have e : descStep (i, p, acc) (descEntry (Record.tws Cat K r) (wordLens (Record.tws Cat K r)) i) =
        (i, p, acc) := by
      cases o <;> simp [descStep, descEntry, hn', SymPlGH.Record.Direct.wordNodeCode, hfl']
    rw [e]
    exact ⟨hin, Or.inr ⟨c, o, hn⟩, hp, hx, hbl, hl⟩
  | cat a b =>
    have hn' := hn
    rw [List.getD_eq_getElem?_getD] at hn'
    rw [hn] at hread
    simp only [WordNode.read] at hread
    have hlenI : Record.flen Cat K r i = (if a < i then Record.flen Cat K r a else 0) +
        (if b < i then Record.flen Cat K r b else 0) := by
      simp only [Record.flen, hread, List.length_append]
      split_ifs <;> simp
    by_cases hai : a < i
    · by_cases hpa : p < Record.flen Cat K r a
      · have e : descStep (i, p, acc) (descEntry (Record.tws Cat K r) (wordLens (Record.tws Cat K r)) i) =
            (a, p, (i, 0) :: acc) := by
          simp [descStep, descEntry, hn', SymPlGH.Record.Direct.wordNodeCode, hfl', hai, hpa]
        rw [e]
        have hs : Record.slotOf Cat K r i 0 = some (a, 0, false) := by simp [Record.slotOf, hn']
        refine descInv_slot hw hin hai hai hs hpa (by rw [hlenI, ite_eq_left hai]; omega) (by simp) h' ?_
        rw [hread, ite_eq_left hai, List.getElem?_append_left (by simpa [Record.flen] using hpa)]
      · have hbi : b < i := by
          by_contra hc
          rw [hlenI, ite_eq_left hai, ite_eq_right hc] at hp
          omega
        have e : descStep (i, p, acc) (descEntry (Record.tws Cat K r) (wordLens (Record.tws Cat K r)) i) =
            (b, p - Record.flen Cat K r a, (i, 1) :: acc) := by
          simp [descStep, descEntry, hn', SymPlGH.Record.Direct.wordNodeCode, hfl', hai, hpa]
        rw [e]
        have hs : Record.slotOf Cat K r i 1 = some (b, Record.flen Cat K r a, false) := by
          simp [Record.slotOf, hn', hai]
        rw [hlenI, ite_eq_left hai, ite_eq_left hbi] at hp
        refine descInv_slot hw hin hbi hbi hs (by omega) (by rw [hlenI, ite_eq_left hai, ite_eq_left hbi]) (by simp; omega)
          h' ?_
        rw [hread, ite_eq_left hai, ite_eq_left hbi, List.getElem?_append_right (by simp only [Record.flen] at hpa; omega)]
    · have hbi : b < i := by
        by_contra hc
        rw [hlenI, ite_eq_right hai, ite_eq_right hc] at hp
        omega
      have e : descStep (i, p, acc) (descEntry (Record.tws Cat K r) (wordLens (Record.tws Cat K r)) i) =
          (b, p, (i, 1) :: acc) := by
        simp [descStep, descEntry, hn', SymPlGH.Record.Direct.wordNodeCode, hfl', hai]
      rw [e]
      have hs : Record.slotOf Cat K r i 1 = some (b, 0, false) := by simp [Record.slotOf, hn', hai]
      rw [hlenI, ite_eq_right hai, ite_eq_left hbi] at hp
      refine descInv_slot hw hin hbi hbi hs (by omega) (by rw [hlenI, ite_eq_right hai, ite_eq_left hbi]) (by simp)
        h' ?_
      rw [hread, ite_eq_right hai, ite_eq_left hbi]
      simp
  | dual a =>
    have hn' := hn
    rw [List.getD_eq_getElem?_getD] at hn'
    rw [hn] at hread
    simp only [WordNode.read] at hread
    have hai : a < i := by
      by_contra hc
      simp only [Record.flen, hread, ite_eq_right hc, WordNode.dualWord] at hp
      simp at hp
    have hlenI : Record.flen Cat K r i = Record.flen Cat K r a := by
      simp only [Record.flen, hread, ite_eq_left hai, WordNode.dualWord, List.length_map, List.length_reverse]
    have e : descStep (i, p, acc) (descEntry (Record.tws Cat K r) (wordLens (Record.tws Cat K r)) i) =
        (a, Record.flen Cat K r a - 1 - p, (i, 0) :: acc) := by
      simp [descStep, descEntry, hn', SymPlGH.Record.Direct.wordNodeCode, hfl']
    rw [e]
    have hs : Record.slotOf Cat K r i 0 = some (a, 0, true) := by simp [Record.slotOf, hn']
    rw [hlenI] at hp
    refine descInv_slot hw hin hai hai hs (by omega) (by rw [hlenI]; omega) (by simp; omega) h' ?_
    rw [hread, ite_eq_left hai]
    simp only [WordNode.dualWord, List.getElem?_map, Option.map_map]
    rw [List.getElem?_reverse (by simp only [Record.flen] at hp; omega)]
    simp only [Record.flen] at hp ⊢
    rcases hq : ((Record.tws Cat K r).word a)[((Record.tws Cat K r).word a).length - 1 - p]? with _ | q <;> rfl

/-- **The descent over the nodes below `k` keeps the invariant.** -/
theorem descInv_fold (hw : (Record.ribbonDiagram Cat K r).PathsWF) {x₀ : Occ} {w p₀ : ℕ} :
    ∀ (k : ℕ) (s : DescState), DescInv Cat K r x₀ w p₀ k s →
      DescInv Cat K r x₀ w p₀ 0 (((List.range k).reverse.map
        (descEntry (Record.tws Cat K r) (wordLens (Record.tws Cat K r)))).foldl descStep s)
  | 0, s, h => by simpa using h
  | k + 1, s, h => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.foldl_cons]
    exact descInv_fold hw k _ (descInv_step hw h)

/-- **The leaf of a letter of a flattened node** (Lemma 14.47): from a flattened node `w`, an occurrence `x₀` on its
path and a position `p` in its word whose letter is no colour letter, the descent reaches a labelled leaf `Y` of the
diagram; the occurrence `x₀` with the slots of the descent is on the path of `Y`, and its letter is the letter of
`x₀` at `p`. -/
theorem leafDesc_spec (hw : (Record.ribbonDiagram Cat K r).PathsWF) {w p : ℕ} (hwn : w < Cat.n0 r.program)
    (hp : p < Record.flen Cat K r w) {x₀ : Occ} (hx : x₀ ∈ (Record.ribbonDiagram Cat K r).path w)
    (hcol : ∀ a, ((Record.tws Cat K r).word w)[p]? = some a → Cat.isColour a = false) :
    let e := leafDescOf (Record.tws Cat K r) (wordLens (Record.tws Cat K r)) w p
    let x : Occ := (e.2.2 ++ x₀.1, x₀.2)
    let D := Record.ribbonDiagram Cat K r
    e.1 < D.nNodes ∧ D.progNode e.1 = .leaf ∧ Record.LabelLeaf (Cat := Cat) (K := K) (r := r) e.1 ∧
      x ∈ D.path e.1 ∧ Record.labD Cat K r e.1 0 ∧
      blockLetter (Record.tws Cat K r) e.1 (Record.occOf Cat K r x) 0 =
        blockLetter (Record.tws Cat K r) w (Record.occOf Cat K r x₀) p := by
  intro e x D
  have hwl : w < (Record.tws Cat K r).length := by
    by_contra hc
    simp only [Record.flen] at hp
    rw [WordProgram.word_of_le _ (by omega)] at hp
    simp at hp
  have h0 : DescInv Cat K r x₀ w p (Record.tws Cat K r).length (w, p, []) :=
    ⟨hwn, Or.inl hwl, hp, hx, rfl, rfl⟩
  have hf : DescInv Cat K r x₀ w p 0 e := descInv_fold hw _ _ h0
  obtain ⟨hin, hk, hpe, hxe, hbl, hl⟩ := hf
  obtain ⟨c, o, hn⟩ : ∃ c o, (Record.tws Cat K r).getD e.1 .empty = .letter c o := by
    rcases hk with hk | hk
    · exact absurd hk (Nat.not_lt_zero _)
    · exact hk
  have hel : e.1 < (Record.tws Cat K r).length := by
    by_contra hc
    simp only [Record.flen] at hpe
    rw [WordProgram.word_of_le _ (by omega)] at hpe
    simp at hpe
  have hwY : (Record.tws Cat K r).word e.1 = [(c, o)] := by
    rw [leafDesc_word_read _ hel, hn]
    rfl
  have hp0 : e.2.1 = 0 := by
    simp only [Record.flen, hwY, List.length_singleton] at hpe
    omega
  obtain ⟨a, ha⟩ : ∃ a, ((Record.tws Cat K r).word w)[p]? = some a :=
    ⟨_, List.getElem?_eq_getElem (by simpa [Record.flen] using hp)⟩
  have hca : Cat.isColour (c, o) = false := by
    rw [hwY, hp0, ha] at hl
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hl
    rw [isColour_fst (Cat := Cat) hl]
    exact hcol a ha
  refine ⟨by rw [nNodes_rd]; exact hin, by rw [progNode_rd hin, hn]; rfl, ⟨c, o, hn, hca⟩, hxe, ?_, ?_⟩
  · intro a' ha'
    rw [hwY] at ha'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha'
    rw [← ha']
    exact hca
  · rw [← hp0]
    exact hbl

end SymPlGH.Paper.Decorations
