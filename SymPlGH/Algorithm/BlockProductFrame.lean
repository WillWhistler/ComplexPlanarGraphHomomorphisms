module

public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# Frames of products over interleaved blocks

A relation on tuples `Fin n → Fin d` is a product over blocks of coordinates when the
coordinates are partitioned into blocks (in any interleaving) and each block's restriction must
lie in a given finite list (`BlockRel`). A Mal'tsev frame of such a relation is explicit: one base
tuple, whose block `b` is the first listed member of `b`, and for every block `b` and every member
`loc` of `b` the base with block `b` replaced by `loc` (`blockRows`, `blockRows_isFrame`). The
common-prefix property is checked blockwise in the given coordinate order, so the coordinates
need no reindexing.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algorithm.BlockFrame

variable {d : ℕ} [NeZero d]

/-- The entries of a row at the given positions. -/
def restrict (row : List (Fin d)) (pos : List ℕ) : List (Fin d) := pos.map fun p => row.getD p 0

/-- The row with the given positions replaced by the given values. -/
def setBlock (row : List (Fin d)) (pos : List ℕ) (vals : List (Fin d)) : List (Fin d) :=
  row.mapIdx fun k x => if pos.idxOf k < pos.length then vals.getD (pos.idxOf k) x else x

/-- Setting a block of positions keeps the row length. -/
theorem length_setBlock (row : List (Fin d)) (pos : List ℕ) (vals : List (Fin d)) :
    (setBlock row pos vals).length = row.length := by
  simp [setBlock]

/-- After writing the values of a block, the row entry at `k` is the block value for `k` when `k`
    is a written position in range, and the old entry otherwise. -/
theorem getD_setBlock (row : List (Fin d)) (pos : List ℕ) (vals : List (Fin d)) (k : ℕ) :
    (setBlock row pos vals).getD k 0 =
      if k < row.length ∧ k ∈ pos then vals.getD (pos.idxOf k) (row.getD k 0) else row.getD k 0 := by
  by_cases hk : k < row.length
  · have hlt : (pos.idxOf k < pos.length) ↔ k ∈ pos := List.idxOf_lt_length_iff
    simp only [setBlock, List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hk, true_and]
    by_cases hm : k ∈ pos
    · simp [hm, hlt.mpr hm]
    · simp [hm]
  · simp only [hk, false_and, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [length_setBlock]; omega), List.getElem?_eq_none (by omega)]

/-- Restricting a row to the positions of a block after writing the block recovers its values. -/
theorem restrict_setBlock_same (row : List (Fin d)) {pos : List ℕ} {vals : List (Fin d)}
    (hnd : pos.Nodup) (hlt : ∀ p ∈ pos, p < row.length) (hv : vals.length = pos.length) :
    restrict (setBlock row pos vals) pos = vals := by
  apply List.ext_getElem (by simp [restrict, hv])
  intro t h1 h2
  simp only [restrict, List.getElem_map]
  have hp : pos[t] ∈ pos := List.getElem_mem _
  have ht : t < pos.length := by simpa [restrict] using h1
  rw [getD_setBlock]
  simp only [hlt _ hp, hp, and_self, ↓reduceIte, hnd.idxOf_getElem t ht,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- Writing a block does not change the restriction to disjoint positions. -/
theorem restrict_setBlock_disjoint (row : List (Fin d)) {pos pos' : List ℕ} (vals : List (Fin d))
    (hdis : ∀ p ∈ pos', p ∉ pos) : restrict (setBlock row pos vals) pos' = restrict row pos' := by
  simp only [restrict]
  apply List.map_congr_left
  intro p hp
  rw [getD_setBlock]
  simp [hdis p hp]

/-- The product relation: each block's restriction is one of its listed members. -/
def BlockRel (blocks : List (List ℕ × List (List (Fin d)))) {n : ℕ} (z : Fin n → Fin d) : Prop :=
  ∀ b ∈ blocks, restrict (List.ofFn z) b.1 ∈ b.2

/-- The blocks partition the coordinates `0, …, n - 1`, and every member has the block's length. -/
structure Partition (blocks : List (List ℕ × List (List (Fin d)))) (n : ℕ) : Prop where
  nodup : (blocks.flatMap Prod.fst).Nodup
  lt : ∀ b ∈ blocks, ∀ p ∈ b.1, p < n
  cover : ∀ p < n, ∃ b ∈ blocks, p ∈ b.1
  length : ∀ b ∈ blocks, ∀ loc ∈ b.2, loc.length = b.1.length

/-- Two blocks of a partition are equal or have disjoint positions. -/
theorem Partition.eq_or_disjoint {blocks : List (List ℕ × List (List (Fin d)))} {n : ℕ}
    (h : Partition blocks n) {b c : List ℕ × List (List (Fin d))} (hb : b ∈ blocks) (hc : c ∈ blocks) :
    b = c ∨ ∀ p ∈ c.1, p ∉ b.1 := by
  have hp := (List.nodup_flatMap.mp h.nodup).2
  by_cases hbc : b = c
  · exact Or.inl hbc
  · right
    intro p hpc hpb
    have : Std.Symm (fun x y : List ℕ × List (List (Fin d)) => List.Disjoint x.1 y.1) :=
      ⟨fun _ _ h => h.symm⟩
    have := hp.forall hb hc hbc
    exact this hpb hpc

/-- The positions of a block of a partition have no duplicates. -/
theorem Partition.nodup_block {blocks : List (List ℕ × List (List (Fin d)))} {n : ℕ}
    (h : Partition blocks n) {b : List ℕ × List (List (Fin d))} (hb : b ∈ blocks) : b.1.Nodup :=
  (List.nodup_flatMap.mp h.nodup).1 b hb

/-- The base row: every block set to its first member. -/
def baseRow (blocks : List (List ℕ × List (List (Fin d)))) (n : ℕ) : List (Fin d) :=
  blocks.foldl (fun row b => setBlock row b.1 (b.2.headD [])) (List.replicate n 0)

/-- **The rows of the frame.** -/
def blockRows (blocks : List (List ℕ × List (List (Fin d)))) (n : ℕ) : List (List (Fin d)) :=
  if blocks.all (fun b => !b.2.isEmpty) then
    baseRow blocks n :: blocks.flatMap fun b => b.2.map fun loc => setBlock (baseRow blocks n) b.1 loc
  else []

/-- Writing blocks into a row keeps its length. -/
theorem length_foldl_setBlock (l : List (List ℕ × List (List (Fin d)))) (row : List (Fin d)) :
    (l.foldl (fun row b => setBlock row b.1 (b.2.headD [])) row).length = row.length := by
  induction l generalizing row with
  | nil => rfl
  | cons b l ih => simp only [List.foldl_cons]; rw [ih, length_setBlock]

/-- The base row of a block product has the given length. -/
theorem length_baseRow (blocks : List (List ℕ × List (List (Fin d)))) (n : ℕ) :
    (baseRow blocks n).length = n := by
  unfold baseRow; rw [length_foldl_setBlock, List.length_replicate]

/-- The head of a nonempty list is a member of the list. -/
theorem headD_mem {α : Type} {l : List α} (z : α) (h : l ≠ []) : l.headD z ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l => exact List.mem_cons_self

/-- Later blocks equal to `b` or disjoint from it keep the restriction to `b` at its first member. -/
theorem restrict_foldl {blocks : List (List ℕ × List (List (Fin d)))} {n : ℕ} (h : Partition blocks n)
    {b : List ℕ × List (List (Fin d))} (hb : b ∈ blocks) (hne : b.2 ≠ []) :
    ∀ (l : List (List ℕ × List (List (Fin d)))), (∀ c ∈ l, c ∈ blocks) → ∀ row : List (Fin d),
      row.length = n → restrict row b.1 = b.2.headD [] →
      restrict (l.foldl (fun row c => setBlock row c.1 (c.2.headD [])) row) b.1 = b.2.headD []
  | [], _, _, _, hr => hr
  | c :: l, hl, row, hlen, hr => by
    simp only [List.foldl_cons]
    refine restrict_foldl h hb hne l (fun c hc => hl c (List.mem_cons_of_mem _ hc)) _
      (by rw [length_setBlock, hlen]) ?_
    rcases h.eq_or_disjoint (hl c List.mem_cons_self) hb with hcb | hcb
    · subst hcb
      exact restrict_setBlock_same row (h.nodup_block hb) (fun p hp => hlen ▸ h.lt _ hb p hp)
        (h.length _ hb _ (headD_mem [] hne))
    · rw [restrict_setBlock_disjoint _ _ hcb]; exact hr

/-- Restricting the base row to the positions of a block of a partition with nonempty value list
    recovers its first value list. -/
theorem restrict_baseRow {blocks : List (List ℕ × List (List (Fin d)))} {n : ℕ} (h : Partition blocks n)
    {b : List ℕ × List (List (Fin d))} (hb : b ∈ blocks) (hne : b.2 ≠ []) :
    restrict (baseRow blocks n) b.1 = b.2.headD [] := by
  -- split the list at an occurrence of `b`
  obtain ⟨s, t, hst⟩ := List.append_of_mem hb
  unfold baseRow
  rw [hst, List.foldl_append, List.foldl_cons]
  refine restrict_foldl h hb hne t (fun c hc => by rw [hst]; simp [hc]) _
    (by rw [length_setBlock, length_foldl_setBlock, List.length_replicate]) ?_
  exact restrict_setBlock_same _ (h.nodup_block hb)
    (fun p hp => by rw [length_foldl_setBlock, List.length_replicate]; exact h.lt _ hb p hp)
    (h.length _ hb _ (headD_mem [] hne))

/-- The tuple of a row of length `n`. -/
def tupleOf {n : ℕ} (row : List (Fin d)) : Fin n → Fin d := fun j => row.getD j 0

/-- Listing the tuple of a row of length `n` recovers the row. -/
theorem ofFn_tupleOf {n : ℕ} {row : List (Fin d)} (h : row.length = n) :
    List.ofFn (tupleOf (n := n) row) = row := by
  apply List.ext_getElem (by simp [h])
  intro j h1 h2
  simp [tupleOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Reading the list of a tuple at a valid index gives the tuple's entry. -/
theorem getD_ofFn {n : ℕ} (z : Fin n → Fin d) (j : Fin n) : (List.ofFn z).getD j 0 = z j := by
  simp [List.getD_eq_getElem?_getD]

/-- **The rows form a Mal'tsev frame of the product relation.** -/
theorem blockRows_isFrame {blocks : List (List ℕ × List (List (Fin d)))} {n : ℕ} (h : Partition blocks n) :
    Core.MalTsevFrame (BlockRel blocks (n := n)) (fun z => List.ofFn z ∈ blockRows blocks n) := by
  classical
  have hrow_mem : ∀ row ∈ blockRows blocks n, (∀ b ∈ blocks, b.2 ≠ []) ∧ row.length = n ∧
      ∀ c ∈ blocks, restrict row c.1 ∈ c.2 := by
    intro row hrow
    unfold blockRows at hrow
    split_ifs at hrow with hall
    · have hne : ∀ b ∈ blocks, b.2 ≠ [] := fun b hb => by
        have := List.all_eq_true.mp hall b hb
        simpa [List.isEmpty_iff] using this
      refine ⟨hne, ?_, ?_⟩
      · rcases List.mem_cons.mp hrow with h1 | h1
        · rw [h1, length_baseRow]
        · obtain ⟨b, _, h2⟩ := List.mem_flatMap.mp h1
          obtain ⟨loc, _, rfl⟩ := List.mem_map.mp h2
          rw [length_setBlock, length_baseRow]
      · intro c hc
        rcases List.mem_cons.mp hrow with h1 | h1
        · rw [h1, restrict_baseRow h hc (hne c hc)]; exact headD_mem [] (hne c hc)
        · obtain ⟨b, hb, h2⟩ := List.mem_flatMap.mp h1
          obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp h2
          rcases h.eq_or_disjoint hb hc with hbc | hbc
          · subst hbc
            rw [restrict_setBlock_same _ (h.nodup_block hb)
              (fun p hp => by rw [length_baseRow]; exact h.lt _ hb p hp) (h.length _ hb _ hloc)]
            exact hloc
          · rw [restrict_setBlock_disjoint _ _ hbc, restrict_baseRow h hc (hne c hc)]
            exact headD_mem [] (hne c hc)
    · simp at hrow
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun i first second hf hs hpre => ?_⟩
  · obtain ⟨_, _, h3⟩ := hrow_mem _ hz
    exact h3
  · have hne : ∀ b ∈ blocks, b.2 ≠ [] := fun b hb h0 => by
      have := hz b hb; rw [h0] at this; simp at this
    refine ⟨tupleOf (baseRow blocks n), ?_⟩
    rw [ofFn_tupleOf (length_baseRow blocks n)]
    have hall : blocks.all (fun b => !b.2.isEmpty) = true :=
      List.all_eq_true.mpr fun b hb => by simpa [List.isEmpty_iff] using hne b hb
    unfold blockRows
    simp only [hall, ↓reduceIte]
    exact List.mem_cons_self
  · obtain ⟨b, hb, hib⟩ := h.cover i.val i.isLt
    have hne : ∀ b ∈ blocks, b.2 ≠ [] := fun b hb h0 => by
      have := hf b hb; rw [h0] at this; simp at this
    have hall : blocks.all (fun b => !b.2.isEmpty) = true :=
      List.all_eq_true.mpr fun b hb => by simpa [List.isEmpty_iff] using hne b hb
    have hlen := length_baseRow blocks n
    let w := fun (z : Fin n → Fin d) => setBlock (baseRow blocks n) b.1 (restrict (List.ofFn z) b.1)
    have hwlen : ∀ z, (w z).length = n := fun z => by simp [w, length_setBlock, hlen]
    have hwmem : ∀ z, BlockRel blocks z → List.ofFn (tupleOf (n := n) (w z)) ∈ blockRows blocks n := by
      intro z hz
      rw [ofFn_tupleOf (hwlen z)]
      unfold blockRows
      simp only [hall, ↓reduceIte]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨_, hz b hb, rfl⟩⟩)
    have hwval : ∀ (z : Fin n → Fin d) (j : Fin n),
        tupleOf (n := n) (w z) j = if j.val ∈ b.1 then z j else (baseRow blocks n).getD j 0 := by
      intro z j
      simp only [tupleOf, w, getD_setBlock, hlen, j.isLt, true_and]
      split_ifs with hj
      · simp only [restrict]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
          (List.idxOf_lt_length_iff.mpr hj), Option.map_some, Option.getD_some,
          List.getElem_idxOf, getD_ofFn]
      · rfl
    refine ⟨tupleOf (w first), tupleOf (w second), hwmem first hf, hwmem second hs, ?_, ?_, ?_⟩
    · rw [hwval]; simp only [hib, ↓reduceIte]
    · rw [hwval]; simp only [hib, ↓reduceIte]
    · intro j hj
      rw [hwval, hwval]
      split_ifs
      · exact hpre j hj
      · rfl

end SymPlGH.Algorithm.BlockFrame
