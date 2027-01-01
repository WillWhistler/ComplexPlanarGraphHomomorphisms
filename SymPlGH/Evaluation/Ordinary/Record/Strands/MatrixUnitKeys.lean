module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLetters

/-!
# Keyed blocks from moves of the matrix indices

The outside actions force ordinary matrix multiplication times the map on multiplicities, which allows
rectangular and zero multiplicity maps, and a multiplicity of $X$ follows its own path between consecutive carrier
ports (Lemma 17.27).

Let some letters of a block other than its carrier (the moved letters) have an index on the entries of the block, with a
move setting it at the nonzero entries, and let every other letter besides the carrier have one position at all nonzero
entries. When the moves keep an entry nonzero with its value and keep the positions of the other letters, the position
of a moved letter at a nonzero entry depends only on its index, and two nonzero entries at one position of the carrier
have one value, the nonzero entries are keyed at the carrier (`keyedBy_of_moves`): starting from an entry at a given
position of the carrier, moving the index of every moved letter to the index of an entry at its given position gives an
entry at all the given positions (`movesAlong`). Two nonzero entries at one position of the carrier have one value when
the positions of the letters determine the nonzero entries (`IndexMoves.hcar_of_inj`, `keyedBy_of_moves_inj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

section Moves

variable {S O I : Type} {n m B : ℕ} (c : Fin m) (mov : Fin m → Prop) (pos : Fin m → S → S → Fin n × Fin n)
  (Bk : O → I → ℂ) (sO : O → S) (sI : I → S) (ix : Fin m → O × I → Fin B) (mv : Fin m → O × I → Fin B → O × I)

/-- **The moves of the indices of a list of letters** to given targets, one after the other. -/
def movesAlong (tgt : Fin m → Fin B) : List (Fin m) → O × I → O × I
  | [], e => e
  | j :: js, e => movesAlong tgt js (mv j e (tgt j))

/-- **The moves of the indices of a block**: the carrier is not moved; a move of a moved letter keeps a nonzero entry
nonzero with its value, sets the index of its letter at a nonzero entry and keeps the positions of the other letters,
and the position of a moved letter at a nonzero entry depends only on its index; every other letter besides the
carrier has one position at all nonzero entries. -/
structure IndexMoves : Prop where
  carrier : ¬ mov c
  nz : ∀ j e r, mov j → Bk e.1 e.2 ≠ 0 → Bk (mv j e r).1 (mv j e r).2 ≠ 0
  val : ∀ j e r, mov j → Bk e.1 e.2 ≠ 0 → Bk (mv j e r).1 (mv j e r).2 = Bk e.1 e.2
  ix_mv : ∀ j e r, mov j → Bk e.1 e.2 ≠ 0 → ix j (mv j e r) = r
  pos_mv : ∀ j k e r, mov j → k ≠ j → pos k (sO (mv j e r).1) (sI (mv j e r).2) = pos k (sO e.1) (sI e.2)
  pos_ix : ∀ j e e', mov j → Bk e.1 e.2 ≠ 0 → Bk e'.1 e'.2 ≠ 0 → ix j e = ix j e' →
    pos j (sO e.1) (sI e.2) = pos j (sO e'.1) (sI e'.2)
  fixed : ∀ j (e e' : O × I), ¬ mov j → j ≠ c → Bk e.1 e.2 ≠ 0 → Bk e'.1 e'.2 ≠ 0 →
    pos j (sO e.1) (sI e.2) = pos j (sO e'.1) (sI e'.2)

variable {c mov pos Bk sO sI ix mv}

/-- Moves of moved letters keep an entry nonzero. -/
theorem IndexMoves.movesAlong_nz (h : IndexMoves c mov pos Bk sO sI ix mv) (tgt : Fin m → Fin B) :
    ∀ (js : List (Fin m)) (e : O × I), (∀ j ∈ js, mov j) → Bk e.1 e.2 ≠ 0 →
      Bk (movesAlong mv tgt js e).1 (movesAlong mv tgt js e).2 ≠ 0
  | [], _, _, he => he
  | j :: js, e, hjs, he =>
    h.movesAlong_nz tgt js _ (fun k hk => hjs k (List.mem_cons_of_mem j hk))
      (h.nz j e (tgt j) (hjs j List.mem_cons_self) he)

/-- Moves of moved letters keep the value of a nonzero entry. -/
theorem IndexMoves.movesAlong_val (h : IndexMoves c mov pos Bk sO sI ix mv) (tgt : Fin m → Fin B) :
    ∀ (js : List (Fin m)) (e : O × I), (∀ j ∈ js, mov j) → Bk e.1 e.2 ≠ 0 →
      Bk (movesAlong mv tgt js e).1 (movesAlong mv tgt js e).2 = Bk e.1 e.2
  | [], _, _, _ => rfl
  | j :: js, e, hjs, he => by
    have hj := hjs j List.mem_cons_self
    rw [movesAlong, h.movesAlong_val tgt js _ (fun k hk => hjs k (List.mem_cons_of_mem j hk)) (h.nz j e _ hj he),
      h.val j e _ hj he]

/-- Moves of other letters keep the position of a letter. -/
theorem IndexMoves.movesAlong_pos_not_mem (h : IndexMoves c mov pos Bk sO sI ix mv) (tgt : Fin m → Fin B)
    (k : Fin m) : ∀ (js : List (Fin m)) (e : O × I), (∀ j ∈ js, mov j) → k ∉ js →
      pos k (sO (movesAlong mv tgt js e).1) (sI (movesAlong mv tgt js e).2) = pos k (sO e.1) (sI e.2)
  | [], _, _, _ => rfl
  | j :: js, e, hjs, hk => by
    rw [movesAlong, h.movesAlong_pos_not_mem tgt k js _ (fun l hl => hjs l (List.mem_cons_of_mem j hl))
      (fun hm => hk (List.mem_cons_of_mem j hm))]
    exact h.pos_mv j k e (tgt j) (hjs j List.mem_cons_self) (fun e' => hk (e' ▸ List.mem_cons_self))

/-- **After the moves a moved letter sits at the position of any nonzero entry with its target index.** -/
theorem IndexMoves.movesAlong_pos_mem (h : IndexMoves c mov pos Bk sO sI ix mv) (tgt : Fin m → Fin B) (k : Fin m)
    (e' : O × I) (he' : Bk e'.1 e'.2 ≠ 0) (hk' : ix k e' = tgt k) :
    ∀ (js : List (Fin m)) (e : O × I), js.Nodup → (∀ j ∈ js, mov j) → k ∈ js → Bk e.1 e.2 ≠ 0 →
      pos k (sO (movesAlong mv tgt js e).1) (sI (movesAlong mv tgt js e).2) = pos k (sO e'.1) (sI e'.2)
  | [], _, _, _, hk, _ => absurd hk List.not_mem_nil
  | j :: js, e, hnd, hjs, hk, he => by
    have hj := hjs j List.mem_cons_self
    have hjs' : ∀ l ∈ js, mov l := fun l hl => hjs l (List.mem_cons_of_mem j hl)
    have hnd' := (List.nodup_cons.mp hnd)
    by_cases hkj : k = j
    · subst hkj
      rw [movesAlong, h.movesAlong_pos_not_mem tgt k js _ hjs' hnd'.1]
      exact h.pos_ix k _ e' hj (h.nz k e _ hj he) he' (by rw [h.ix_mv k e _ hj he, hk'])
    · have hkm : k ∈ js := (List.mem_cons.mp hk).resolve_left hkj
      exact h.movesAlong_pos_mem tgt k e' he' hk' js _ hnd'.2 hjs' hkm (h.nz j e _ hj he)

/-- **Moving every moved letter of a nonzero entry to the indices of another** gives a nonzero entry with the value of
the first and the positions of the second at every letter besides the carrier. -/
theorem IndexMoves.exists_moved (h : IndexMoves c mov pos Bk sO sI ix mv) (o : O) (i : I) (o' : O) (i' : I)
    (hne : Bk o i ≠ 0) (hne' : Bk o' i' ≠ 0) :
    ∃ o'' i'', Bk o'' i'' ≠ 0 ∧ Bk o'' i'' = Bk o i ∧ pos c (sO o'') (sI i'') = pos c (sO o) (sI i) ∧
      ∀ j, j ≠ c → pos j (sO o'') (sI i'') = pos j (sO o') (sI i') := by
  classical
  let tgt : Fin m → Fin B := fun j => ix j (o', i')
  let js := (List.finRange m).filter (fun j => decide (mov j))
  have hjs : ∀ j ∈ js, mov j := fun j hj => by simpa [js] using hj
  have hnd : js.Nodup := (List.nodup_finRange m).filter _
  have hnc : c ∉ js := fun hm => h.carrier (hjs c hm)
  refine ⟨(movesAlong mv tgt js (o, i)).1, (movesAlong mv tgt js (o, i)).2, h.movesAlong_nz tgt js _ hjs hne,
    h.movesAlong_val tgt js _ hjs hne, h.movesAlong_pos_not_mem tgt c js _ hjs hnc, fun j hj => ?_⟩
  by_cases hm : mov j
  · exact h.movesAlong_pos_mem tgt j (o', i') hne' rfl js _ hnd hjs (by simp [js, hm]) hne
  · rw [h.movesAlong_pos_not_mem tgt j js _ hjs (fun hm' => hm (hjs j hm'))]
    exact h.fixed j (o, i) (o', i') hm hj hne hne'

/-- **The nonzero entries of a block with index moves are keyed at the carrier** when two nonzero entries at one
position of the carrier have one value (`hcar`). -/
theorem keyedBy_of_moves (h : IndexMoves c mov pos Bk sO sI ix mv)
    (hcar : ∀ o i o' i', Bk o i ≠ 0 → Bk o' i' ≠ 0 → pos c (sO o) (sI i) = pos c (sO o') (sI i') →
      Bk o i = Bk o' i') :
    KeyedBy (· = c) pos Bk sO sI where
  supp P hP := by
    classical
    choose oP iP hne hpos using hP
    let tgt : Fin m → Fin B := fun j => ix j (oP j, iP j)
    let js := (List.finRange m).filter (fun j => decide (mov j))
    have hjs : ∀ j ∈ js, mov j := fun j hj => by simpa [js] using hj
    have hnd : js.Nodup := (List.nodup_finRange m).filter _
    refine ⟨(movesAlong mv tgt js (oP c, iP c)).1, (movesAlong mv tgt js (oP c, iP c)).2,
      h.movesAlong_nz tgt js _ hjs (hne c), fun j => ?_⟩
    by_cases hm : mov j
    · rw [h.movesAlong_pos_mem tgt j (oP j, iP j) (hne j) rfl js _ hnd hjs (by simp [js, hm]) (hne c)]
      exact hpos j
    · rw [h.movesAlong_pos_not_mem tgt j js _ hjs (fun hm' => hm (hjs j hm'))]
      by_cases hjc : j = c
      · subst hjc
        exact hpos j
      · rw [h.fixed j (oP c, iP c) (oP j, iP j) hm hjc (hne c) (hne j)]
        exact hpos j
  keep o i o' i' hne hne' hk := ⟨o', i', (hcar o i o' i' hne hne' (hk c rfl)).symm, fun _ => rfl⟩

/-- **Two nonzero entries at one position of the carrier have one value** when the positions of the letters determine
the nonzero entries (`hinj`): moving the first to the indices of the second gives the second. -/
theorem IndexMoves.hcar_of_inj (h : IndexMoves c mov pos Bk sO sI ix mv)
    (hinj : ∀ o i o' i', Bk o i ≠ 0 → Bk o' i' ≠ 0 → (∀ j, pos j (sO o) (sI i) = pos j (sO o') (sI i')) →
      o = o' ∧ i = i')
    (o : O) (i : I) (o' : O) (i' : I) (hne : Bk o i ≠ 0) (hne' : Bk o' i' ≠ 0)
    (hc : pos c (sO o) (sI i) = pos c (sO o') (sI i')) : Bk o i = Bk o' i' := by
  obtain ⟨o'', i'', hne'', hv, hc'', hj⟩ := h.exists_moved o i o' i' hne hne'
  obtain ⟨rfl, rfl⟩ := hinj o'' i'' o' i' hne'' hne' fun j => by
    by_cases hjc : j = c
    · subst hjc
      rw [hc'', hc]
    · exact hj j hjc
  exact hv.symm

/-- **The nonzero entries of a block with index moves are keyed at the carrier** when the positions of the letters
determine the nonzero entries (`hinj`). -/
theorem keyedBy_of_moves_inj (h : IndexMoves c mov pos Bk sO sI ix mv)
    (hinj : ∀ o i o' i', Bk o i ≠ 0 → Bk o' i' ≠ 0 → (∀ j, pos j (sO o) (sI i) = pos j (sO o') (sI i')) →
      o = o' ∧ i = i') :
    KeyedBy (· = c) pos Bk sO sI :=
  keyedBy_of_moves h fun o i o' i' hne hne' hc => h.hcar_of_inj hinj o i o' i' hne hne' hc

end Moves

end SymPlGH.Evaluation.Ordinary.TypedRecord
