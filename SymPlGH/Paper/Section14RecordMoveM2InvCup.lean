module

public import SymPlGH.Paper.Section14RecordMoveM2InvExprs

/-!
# The placed cup of the contraction: its items, its type, and the contents (Lemma 14.8 on records)

The contraction appends the node `placeCup Y c i` to the expressions: the cup of the string `Y` of the moved interval
placed in the content `c` of the face of `ra`, at the letter `i` where the moved interval starts; that face takes
the new node as its content.

* `wellTyped_placeCup_at`: when the output items of the node it is placed in are cut after `i` letters at an item
  boundary, the new node has the items of the content with the node of `Y` and its dual inserted at the cut, and their
  words are the source and the target of its value.
* `src_eq_nil_of_legs`: a node of a well-typed record whose items have no input is a vector.
* `contentsFree_replace`: replacing the content of the one face that contains a dart by a new node that refers to the
  old content keeps the contents free.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record}

/-- **The items of a placed cup**, from the items of the node it is placed in. -/
theorem exprLegs_placeCup_at {r : Record} {i p a n : ℕ} (hi : i < r.exprs.length)
    (he : r.exprs[i] = .placeCup p a n) (ha : a < i) :
    r.exprLegs K i = (r.exprLegs K a).bind fun x =>
      (splitItems r.program n x.2).map fun s => (x.1, s.1 ++ [Item.node p false, Item.node p true] ++ s.2) := by
  rw [exprLegs_eq K r i hi, he]
  simp only [ENode.legs, if_pos ha]

/-- **The value of a placed cup**, from the value of the node it is placed in. -/
theorem nodeValue_placeCup_at {r : Record} {i p a n : ℕ} (hi : i < r.exprs.length)
    (he : r.exprs[i] = .placeCup p a n) (ha : a < i) :
    nodeValue K r i = NVal.insertOut n (NVal.cupOf (r.program.word p)) (nodeValue K r a) := by
  rw [nodeValue_eq K r i hi, he]
  simp only [ENode.value, if_pos ha]

/-- **A placed cup is well typed**: the node `a` it is placed in has the items `(src, tgt)` with the words of its
source and target, its output items are cut after `n` letters at an item boundary, and the node of the cup lies on
the program. -/
theorem wellTyped_placeCup_at {r : Record} {i p a n : ℕ} (hi : i < r.exprs.length)
    (he : r.exprs[i] = .placeCup p a n) (ha : a < i) (hp : p < r.program.length) {src tgt : List Item}
    (hl : r.exprLegs K a = some (src, tgt)) (hsrc : itemsWord r.program src = (nodeValue K r a).src)
    (htgt : itemsWord r.program tgt = (nodeValue K r a).tgt) (hon : ∀ it ∈ src ++ tgt, it.InProgram r.program)
    {s : List Item × List Item} (hs : splitItems r.program n tgt = some s) :
    ∃ src' tgt', r.exprLegs K i = some (src', tgt') ∧
      itemsWord r.program src' = (nodeValue K r i).src ∧
      itemsWord r.program tgt' = (nodeValue K r i).tgt ∧
        ∀ it ∈ src' ++ tgt', it.InProgram r.program := by
  obtain ⟨hcut, hlen⟩ := splitItems_spec' r.program n tgt s hs
  refine ⟨src, s.1 ++ [Item.node p false, Item.node p true] ++ s.2, ?_, ?_, ?_, ?_⟩
  · rw [exprLegs_placeCup_at hi he ha, hl]; simp [hs]
  · rw [nodeValue_placeCup_at hi he ha]; exact hsrc
  · rw [nodeValue_placeCup_at hi he ha]
    show _ = (nodeValue K r a).tgt.take n ++ (r.program.word p ++ WordNode.dualWord (r.program.word p)) ++
      (nodeValue K r a).tgt.drop n
    rw [← htgt, hcut]
    simp only [itemsWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
    have hlen' : (s.1.flatMap (Item.word r.program)).length = n := hlen
    rw [List.take_left' hlen', List.drop_left' hlen']
  · intro it hit
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hit
    rcases hit with hit | ((hit | hit | hit) | hit)
    · exact hon it (List.mem_append_left _ hit)
    · exact hon it (List.mem_append_right _ (by rw [hcut]; simp [hit]))
    · subst hit; exact hp
    · subst hit; exact hp
    · exact hon it (List.mem_append_right _ (by rw [hcut]; simp [hit]))

/-- **A content whose items have no input is a vector.** -/
theorem src_eq_nil_of_legs (hT : r.WellTyped K) {c : ℕ} (hc : c < r.exprs.length) {tgt : List Item}
    (hl : r.exprLegs K c = some ([], tgt)) : (nodeValue K r c).src = [] := by
  obtain ⟨src, tgt', he, hs, -, -⟩ := hT c hc
  rw [hl] at he
  cases he
  rw [← hs]; rfl

/-! ## The contents of the faces -/

theorem nodup_map_ite {α : Type} (l : List α) (P : α → Bool) (g : α → ℕ) (N : ℕ) (hnd : (l.map g).Nodup)
    (hone : (l.filter P).length ≤ 1) (hN : ∀ f ∈ l, g f ≠ N) :
    (l.map fun f => if P f then N else g f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
    have ih' := ih hnd.2 (by
      simp only [List.filter_cons] at hone
      split at hone
      · simp only [List.length_cons] at hone; omega
      · exact hone) fun f hf => hN f (List.mem_cons_of_mem _ hf)
    refine ⟨?_, ih'⟩
    rintro ⟨b, hb, hab⟩
    by_cases hPa : P a = true
    · by_cases hPb : P b = true
      · have : 2 ≤ (List.filter P (a :: l)).length := by
          simp only [List.filter_cons, hPa, ↓reduceIte, List.length_cons]
          have : 0 < (l.filter P).length := List.length_pos_iff_exists_mem.mpr ⟨b, List.mem_filter.mpr ⟨hb, hPb⟩⟩
          omega
        omega
      · simp only [hPa, hPb, ↓reduceIte, Bool.false_eq_true] at hab
        exact hN b (List.mem_cons_of_mem _ hb) hab
    · by_cases hPb : P b = true
      · simp only [hPa, hPb, ↓reduceIte, Bool.false_eq_true] at hab
        exact hN a List.mem_cons_self hab.symm
      · simp only [hPa, hPb, ↓reduceIte, Bool.false_eq_true] at hab
        exact hnd.1 ⟨b, hb, hab⟩

/-- **The contents stay free** when the content of the one face `f₀` with the property `P` is replaced by a new node
`N` above all old nodes, the other faces keep their contents, and the new nodes refer to the old content `c` of `f₀`
or to nodes that are neither `N` nor a content of a face. -/
theorem contentsFree_replace {F : Type} (faces : List F) (g : F → ℕ) (P : F → Bool) (N c : ℕ)
    (oldRefs newRefs : List ℕ) (hnd : (faces.map g).Nodup) (hfree : ∀ f ∈ faces, g f ∉ oldRefs)
    (hone : (faces.filter P).length ≤ 1) (f₀ : F) (hf₀ : f₀ ∈ faces) (hP₀ : P f₀ = true) (hc : g f₀ = c)
    (hlt : ∀ f ∈ faces, g f < N) (hrefs : ∀ j ∈ oldRefs, j < N)
    (hnew : ∀ j ∈ newRefs, j = c ∨ (j ≠ N ∧ ∀ f ∈ faces, g f ≠ j)) :
    (faces.map fun f => if P f then N else g f).Nodup ∧
      ∀ f ∈ faces, (if P f then N else g f) ∉ oldRefs ++ newRefs := by
  refine ⟨nodup_map_ite faces P g N hnd hone fun f hf => Nat.ne_of_lt (hlt f hf), fun f hf => ?_⟩
  simp only [List.mem_append, not_or]
  by_cases hPf : P f = true
  · simp only [hPf, ↓reduceIte]
    refine ⟨fun hm => Nat.lt_irrefl N (hrefs N hm), fun hm => ?_⟩
    rcases hnew N hm with h | h
    · have := hlt f₀ hf₀; omega
    · exact h.1 rfl
  · simp only [hPf, ↓reduceIte, Bool.false_eq_true]
    refine ⟨hfree f hf, fun hm => ?_⟩
    rcases hnew (g f) hm with h | h
    · apply hPf
      have := List.inj_on_of_nodup_map hnd hf hf₀ (h.trans hc.symm)
      rw [this]; exact hP₀
    · exact h.2 f hf rfl

end SymPlGH.Paper.Section14Record
