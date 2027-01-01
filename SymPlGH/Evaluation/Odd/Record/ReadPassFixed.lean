module

public import SymPlGH.Evaluation.Odd.Record.ReadPass
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeReadFixed

/-!
# Every position of a tree state read on every letter is fixed

Lemma 15.23 (every perimeter letter a selected piece), Lemma 15.24 (`P_U u = u`). After the readers
on every letter (`Bend.readAll`), every position of the
word of a tree state without grows carries a recorded reader slot (`readSlot_readAll`), so the
selecting reader at every position fixes the tree state (`readFixed_readAll`, by `treeReadFixed_flat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Bend

section Generic

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The external outputs of a list of vertices, with their positions and recorded slots. -/
def vertexOutputs (vs : List (TreeVertex S G)) : List (ℕ × List ℕ) := vs.flatMap fun x => x.outputs.filterMap id

/-- The change of an external output by a reader with slot `i` at the position `p`. -/
def readOutput (p i : ℕ) (y : ℕ × List ℕ) : ℕ × List ℕ := if y.1 = p then (y.1, y.2 ++ [i]) else y

/-- Reading an output keeps its position. -/
theorem readOutput_fst (p i : ℕ) (y : ℕ × List ℕ) : (readOutput p i y).1 = y.1 := by
  unfold readOutput; split_ifs <;> rfl

/-- Filtering after reading at `p` is reading the filtered outputs. -/
theorem filterMap_readAt (p i : ℕ) (os : List (Option (ℕ × List ℕ))) :
    (os.map fun o => o.map fun x => if x.1 = p then (x.1, x.2 ++ [i]) else x).filterMap id =
      (os.filterMap id).map (readOutput p i) := by
  rw [List.filterMap_map, List.map_filterMap]
  rfl

/-- The outputs of vertices read at `p` are the outputs read at `p`. -/
theorem vertexOutputs_readAt (p i : ℕ) : ∀ vs : List (TreeVertex S G),
    vertexOutputs (vs.map (TreeVertex.readAt p i)) = (vertexOutputs vs).map (readOutput p i)
  | [] => rfl
  | x :: vs => by
      have ih := vertexOutputs_readAt p i vs
      simp only [vertexOutputs] at ih ⊢
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
      congr 1
      exact filterMap_readAt p i x.outputs

/-- The tree reader at `q` is the reader list of the output at position `q`, or empty. -/
theorem treeReaderAt_eq (vs : List (TreeVertex S G)) (q : ℕ) :
    treeReaderAt vs q = (((vertexOutputs vs).find? fun y => y.1 = q).map Prod.snd).getD [] := rfl

/-- Finding the output at `q` after reading is reading the found output. -/
theorem find_readOutput (p i q : ℕ) (l : List (ℕ × List ℕ)) :
    (l.map (readOutput p i)).find? (fun y => y.1 = q) = (l.find? fun y => y.1 = q).map (readOutput p i) := by
  rw [List.find?_map]
  have : ((fun y : ℕ × List ℕ => decide (y.1 = q)) ∘ readOutput p i) = fun y => decide (y.1 = q) :=
    funext fun y => by simp [readOutput_fst]
  rw [this]

/-- **A reader at `p` appends its slot at `p` and changes no other position.** -/
theorem treeReaderAt_readAt (vs : List (TreeVertex S G)) (p i q : ℕ) :
    treeReaderAt (vs.map (TreeVertex.readAt p i)) q =
      match (vertexOutputs vs).find? (fun y => y.1 = q) with
      | some y => (readOutput p i y).2
      | none => [] := by
  rw [treeReaderAt_eq, vertexOutputs_readAt, find_readOutput]
  cases (vertexOutputs vs).find? (fun y => y.1 = q) <;> rfl

/-- When the output at `q` is `y`, the tree reader at `q` is its reader list. -/
theorem treeReaderAt_found (vs : List (TreeVertex S G)) (q : ℕ) (y : ℕ × List ℕ)
    (hy : (vertexOutputs vs).find? (fun y => y.1 = q) = some y) : treeReaderAt vs q = y.2 := by
  rw [treeReaderAt_eq, hy]; rfl

/-- A found output at `q` has position `q`. -/
theorem find_found_fst {l : List (ℕ × List ℕ)} {q : ℕ} {y : ℕ × List ℕ}
    (hy : l.find? (fun y => y.1 = q) = some y) : y.1 = q := by
  have := List.find?_some hy
  simpa using this

/-- All positions of the vertices are the positions of their outputs. -/
theorem allPositions_eq_vertexOutputs (vs : List (TreeVertex S G)) : allPositions vs = (vertexOutputs vs).map Prod.fst := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
      simp only [allPositions, vertexOutputs, List.flatMap_cons, List.map_append] at *
      rw [ih]
      congr 1
      simp only [TreeVertex.positions]
      induction x.outputs with
      | nil => rfl
      | cons o os ih' =>
          cases o <;> simp [ih']

/-- **Every position of a tree state without grows is an external output.** -/
theorem find_some_flat (act : G → Fin n → ℕ → ℕ) {w : List (Fin n)} {t : Expr S [] w}
    (ht : IsFlatTreeState t) (ℓ : Expr.Labels G readers t) (q : ℕ) (hq : q < w.length) :
    ∃ y, (vertexOutputs (treeVertices act t ℓ)).find? (fun y => y.1 = q) = some y := by
  have hp := (treeVertices_positions_flat act ht ℓ).mem_iff.mpr (List.mem_range.mpr hq)
  rw [allPositions_eq_vertexOutputs] at hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
  cases h : (vertexOutputs (treeVertices act t ℓ)).find? (fun z => z.1 = y.1) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp h y hy
      simp at this
  | some z => exact ⟨z, rfl⟩

/-- **The vertices after a reader step**: those before it with the reader recorded at its position. -/
theorem treeVertices_cast_read (act : G → Fin n → ℕ → ℕ) (l r : List (Fin n)) (a : Fin n) {w : List (Fin n)}
    (h : l ++ [a] ++ r = w) (t : Expr S [] w)
    (ℓ : Expr.Labels G readers (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))))) :
    ∃ (ℓ₀ : Expr.Labels G readers t) (i : Fin (readers a)),
      treeVertices act (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
        (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))) ℓ =
        (treeVertices act t ℓ₀).map (TreeVertex.readAt l.length i.val) := by
  subst h
  exact ⟨ℓ.2.1, ℓ.2.2.2.1.2.2.2, rfl⟩

/-- The tree vertices after a read step are the vertices read at the position. -/
theorem treeVertices_readStep (act : G → Fin n → ℕ → ℕ) {w : List (Fin n)} (q : ℕ) (t : Expr S [] w)
    (hq : q < w.length) :
    ∀ ℓ : Expr.Labels G readers (readStep q t), ∃ (ℓ₀ : Expr.Labels G readers t) (i : Fin (readers w[q])),
      treeVertices act (readStep q t) ℓ = (treeVertices act t ℓ₀).map (TreeVertex.readAt q i.val) := by
  rw [readStep_of_lt q t hq]
  intro ℓ
  obtain ⟨ℓ₀, i, he⟩ := treeVertices_cast_read act _ _ _ _ t ℓ
  refine ⟨ℓ₀, i, ?_⟩
  rw [he, List.length_take_of_le hq.le]

/-- Every position of a list carries a recorded reader slot. -/
def ReadDone (act : G → Fin n → ℕ → ℕ) {w : List (Fin n)} (t : Expr S [] w) (Q : List ℕ) : Prop :=
  ∀ (ℓ : Expr.Labels G readers t) (q : ℕ), q ∈ Q → (hq : q < w.length) →
    ∃ i, (treeReaderAt (treeVertices act t ℓ) q).getLast? = some i ∧ i < readers w[q]

/-- A read step at `p` records the read at `p`. -/
theorem readDone_readStep (act : G → Fin n → ℕ → ℕ) {w : List (Fin n)} (p : ℕ) {t : Expr S [] w}
    (ht : IsFlatTreeState t) (Q : List ℕ) (hd : ReadDone (readers := readers) act t Q) :
    ReadDone (readers := readers) act (readStep p t) (p :: Q) := by
  by_cases hp : p < w.length
  · intro ℓ q hq hql
    obtain ⟨ℓ₀, i, he⟩ := treeVertices_readStep act p t hp ℓ
    rw [he, treeReaderAt_readAt]
    obtain ⟨y, hy⟩ := find_some_flat act ht ℓ₀ q hql
    rw [hy]
    have hy1 := find_found_fst hy
    by_cases hqp : q = p
    · subst hqp
      exact ⟨i.val, by simp [readOutput, hy1], i.isLt⟩
    · have hq' : q ∈ Q := by
        rcases List.mem_cons.mp hq with h | h
        · exact absurd h hqp
        · exact h
      obtain ⟨j, hj, hjl⟩ := hd ℓ₀ q hq' hql
      rw [treeReaderAt_found _ q y hy] at hj
      exact ⟨j, by simpa [readOutput, hy1, hqp] using hj, hjl⟩
  · rw [readStep_of_not_lt p t hp]
    intro ℓ q hq hql
    have hq' : q ∈ Q := by
      rcases List.mem_cons.mp hq with h | h
      · exact absurd (h ▸ hql) hp
      · exact h
    exact hd ℓ q hq' hql

/-- Reading a list of positions records the reads at those positions. -/
theorem readDone_readList (act : G → Fin n → ℕ → ℕ) {w : List (Fin n)} :
    ∀ (qs : List ℕ) {t : Expr S [] w}, IsFlatTreeState t → ∀ Q, ReadDone (readers := readers) act t Q →
      ReadDone (readers := readers) act (readList qs t) (qs ++ Q)
  | [], _, _, _, hd => hd
  | p :: qs, t, ht, Q, hd => by
      have := readDone_readList act qs (readStep_flat p ht) (p :: Q) (readDone_readStep act p ht Q hd)
      intro ℓ q hq hql
      exact this ℓ q (by simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto) hql

/-- **After the readers on every letter, every position carries a recorded reader slot.** -/
theorem readDone_readAll (act : G → Fin n → ℕ → ℕ) {w : List (Fin n)} {t : Expr S [] w}
    (ht : IsFlatTreeState t) (ℓ : Expr.Labels G readers (readAll t)) (q : ℕ) (hq : q < w.length) :
    ∃ i, (treeReaderAt (treeVertices act (readAll t) ℓ) q).getLast? = some i ∧ i < readers w[q] := by
  have := readDone_readList (readers := readers) act (List.range w.length) ht []
    (by intro ℓ q h; simp at h)
  exact this ℓ q (by simpa using hq) hq

end Generic

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **Every position of the word is read** (Section 15). -/
theorem readSlot_readAll {w : List (Fin R.letters)} {t : Expr R.signature [] w} (ht : IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount (readAll t)) (q : ℕ) (hq : q < w.length) :
    ∃ i, R.readSlot (treeVertices R.slotAct (readAll t) ℓ) q = some i ∧ i < R.readerCount w[q] :=
  readDone_readAll R.slotAct ht ℓ q hq

/-- **The selecting slot at every position is the slot of the final reader**, a slot of the letter. -/
theorem selectingSlot_readAll {w : List (Fin R.letters)} {t : Expr R.signature [] w} (ht : IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount (readAll t)) (q : ℕ) (hq : q < w.length) :
    ∃ i : Fin (R.readerCount w[q]), R.readSlot (treeVertices R.slotAct (readAll t) ℓ) q = some i.val ∧
      R.selectingSlot w[q] (treeReaderAt (treeVertices R.slotAct (readAll t) ℓ) q) = some i := by
  obtain ⟨i, hi, hil⟩ := R.readSlot_readAll ht ℓ q hq
  refine ⟨⟨i, hil⟩, hi, ?_⟩
  unfold RecordDatum.selectingSlot
  change (R.readSlot (treeVertices R.slotAct (readAll t) ℓ) q).bind _ = _
  rw [hi]
  simp [hil]

/-- **The piece word of the tree state read on every letter** (`treeSel`, as in `pieceWord_sel`): at
every position the piece of its letter at the slot of the final reader. -/
theorem treeSel_readAll {p : ℕ} (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p)
    {w : List (Fin R.letters)} {t : Expr R.signature [] w} (ht : IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount (readAll t)) :
    ∃ sl : (q : Fin w.length) → Fin (R.readerCount w[q]),
      (∀ q : Fin w.length, R.readSlot (treeVertices R.slotAct (readAll t) ℓ) q = some (sl q).val) ∧
      treeSel R.slotAct (R.pieceOfTable pieceAt) (readAll t) ℓ = List.ofFn fun q => pieceAt w[q] (some (sl q)) := by
  choose sl hsl hsel using fun q : Fin w.length => R.selectingSlot_readAll ht ℓ q q.isLt
  refine ⟨sl, hsl, ?_⟩
  unfold treeSel
  congr 1
  funext q
  simp only [RecordDatum.pieceOfTable]
  exact congrArg (pieceAt w[q]) (hsel q)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
