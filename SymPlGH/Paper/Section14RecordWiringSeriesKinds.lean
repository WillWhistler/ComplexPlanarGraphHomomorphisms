module

public import SymPlGH.Paper.Section14RecordPlusRunsLinks
public import SymPlGH.Paper.Section14RecordWiringSeriesBelow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccHub
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs

/-!
# Operations of the moves acting on the runs in series (Lemma 14.39 (d))

The operations of the moves are given by the kinds of `Record.RunLink`. This file shows that the transfers of runs
(`Record.RunTransfer`, `Record.RunTransferN`), the renamings of letters (`Record.RunIso`) and the records with the
same diagram (`Record.SameDiagram`) act on the runs in series, with the nodes below a bound `N` taken as the old ones
(`Record.RunSeriesBelow`).

* `Record.SeriesPlaceBy N r r' place`: the clauses of `Record.SeriesPlace` for a given place relation, with an
  occurrence of a node below `N` lying on the run of a placed letter whose place is an occurrence of the same letter
  of the node;
* `Record.seriesChainsOld_of_chains`, `Record.progLeaf_of_prefix`: the chains of the old nodes, and their leaves,
  from the chains of the nodes after the operation and a program written after the one before;
* `Record.runSeriesBelow_of_place`: an operation in series with the runs below `N`, from a place relation and the
  runs of the diagram after it;
* `Record.RunTransfer.seriesPlace`, `Record.RunTransferN.seriesPlace`, `Record.RunIso.seriesPlace`,
  `Record.SameDiagram.seriesPlace`: the place relations of the four kinds, and `….runSeriesBelow` the operations
  in series below `N`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The occurrences of the nodes of the program are letters of the diagram.** -/
def Record.OccLetters (r : Record) : Prop :=
  ∀ q < r.program.length, ∀ p x, Record.WOcc Cat K r q p x → Record.WLetter Cat K r x

/-- **The placing of the letters of an operation by a given relation** (the clauses of `Record.SeriesPlace`, the
nodes below `N` taken as old). -/
def Record.SeriesPlaceBy (N : ℕ) (r r' : Record) (place : WPos → WPos → Prop) : Prop :=
  (∀ x y, place x y → Record.WLetter Cat K r y) ∧
  (∀ x x' y y', place x y → place x' y' →
    (Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r y y')) ∧
  (∀ x, Record.WLetter Cat K r' x → (∃ x' y, place x' y ∧ Record.WLinked Cat K r' x x') ∨
    (Record.TwoEnds Cat K r' x ∧ ∀ x', Record.WLinked Cat K r' x x' → ∀ y, ¬ place x' y)) ∧
  (∀ x y, place x y → Record.TwoEnds Cat K r y → Record.TwoEnds Cat K r' x) ∧
  (∀ q < N, ∀ p x, Record.WOcc Cat K r' q p x →
    ∃ x' y u, Record.WLinked Cat K r' x x' ∧ place x' y ∧ Record.WLinked Cat K r y u ∧ Record.WOcc Cat K r q p u)

variable {Cat K}

/-- **The occurrences are letters**, when the keys of the trees are distinct and the trees lie below the program. -/
theorem Record.occLetters_of {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup)
    (hB : ∀ t ∈ r.trees, t.NodesBelow r.program.length) : Record.OccLetters Cat K r := by
  intro q hq p x hx
  cases x with
  | content f y => exact ⟨hx.1, runLetter_of_occ _ _ _ _ _ hx.2⟩
  | side κ c k => exact (wLetter_of_wOcc_side Cat K hnd hB hq hx).1

/-- The leaves of the old nodes stay leaves when the program is written after the one before. -/
theorem Record.progLeaf_of_prefix {ws ws' : WordProgram} (hpre : ws <+: ws') {q : ℕ} (hq : q < ws.length) :
    IsProgLeaf ws' q ↔ IsProgLeaf ws q := by
  obtain ⟨t, rfl⟩ := hpre
  have hg : (ws ++ t).getD q .empty = ws.getD q .empty := List.getD_append _ _ _ _ hq
  have hl : q < (ws ++ t).length := by rw [List.length_append]; omega
  unfold IsProgLeaf
  rw [hg]
  exact ⟨fun ⟨_, h⟩ => ⟨hq, h⟩, fun ⟨_, h⟩ => ⟨hl, h⟩⟩

/-- The node of an old index stays when the program is written after the one before. -/
theorem Record.getD_of_prefix {ws ws' : WordProgram} (hpre : ws <+: ws') {q : ℕ} (hq : q < ws.length) :
    ws'.getD q .empty = ws.getD q .empty := by
  obtain ⟨t, rfl⟩ := hpre
  exact List.getD_append _ _ _ _ hq

/-- **An occurrence letter lies in an occurrence of the node.** -/
theorem Record.wBlockAt_of_wOcc {r : Record} {q p : ℕ} {x : WPos} (hx : Record.WOcc Cat K r q p x) :
    ∃ B, Record.WBlockAt Cat K r q B := by
  cases x with
  | content f y =>
    obtain ⟨hf, -, e, he, bp, hbp, kd, hkd, -⟩ := hx
    exact ⟨.content f ⟨e.1, bp.1, kd.1, kd.2⟩, hf, e, he, rfl, bp, hbp, rfl, hkd⟩
  | side κ c k =>
    obtain ⟨-, hit, p', hp', kd, hkd, -⟩ := hx
    exact ⟨.side κ c kd.1 kd.2, hit, p', hp', hkd⟩

/-- **The chains of the old nodes** (`Record.SeriesChainsOld`), from the chains of the nodes after the operation,
every occurrence of an old node after it having an occurrence before it. -/
theorem Record.seriesChainsOld_of_chains {N : ℕ} {r r' : Record} (hN : N ≤ r'.program.length)
    (hch : Record.WRibbonsChain Cat K r')
    (hocc : ∀ q < N, ∀ p x, Record.WOcc Cat K r' q p x → ∃ y, Record.WOcc Cat K r q p y) :
    Record.SeriesChainsOld Cat K N r r' := by
  intro q hq hs hex
  obtain ⟨p, x, hx⟩ := hex
  obtain ⟨y, hy⟩ := hocc q hq p x hx
  obtain ⟨B₁, hB₁⟩ := Record.wBlockAt_of_wOcc hy
  obtain ⟨B₀, hB₀⟩ := Record.wBlockAt_of_wOcc hx
  exact ⟨fun _ => B₁, fun _ => B₀, fun _ _ => hB₁, fun _ _ _ _ _ => Relation.EqvGen.refl _,
    fun B hB => hch q (by omega) hs ⟨p, x, hx⟩ B B₀ hB hB₀⟩

/-- **An operation in series with the runs below `N`, from its place relation**: the program of `r'` written after
that of `r`, `N` at most the length of the program of `r`, both records keeping the runs of the diagram, and a place
relation. -/
theorem Record.runSeriesBelow_of_place {N : ℕ} {r r' : Record} (hpre : r.program <+: r'.program)
    (hN : N ≤ r.program.length) (hr : PlusRunInvW Cat K r) (hW : PlusRunInvW Cat K r')
    {place : WPos → WPos → Prop} (hp : Record.SeriesPlaceBy Cat K N r r' place) :
    Record.RunSeriesBelow Cat K N r r' :=
  Record.RunSeriesBelow.of_plusRunInvW hW ⟨place, hp⟩
    (Record.seriesChainsOld_of_chains (le_trans hN hpre.length_le) hW.chains fun q hq p x hx => by
      obtain ⟨-, -, u, -, -, -, hu⟩ := hp.2.2.2.2 q hq p x hx
      exact ⟨u, hu⟩)
    (fun _ hq => Record.progLeaf_of_prefix hpre (by omega))
    fun q hq hs p x hx => by
      obtain ⟨-, -, u, -, -, -, hu⟩ := hp.2.2.2.2 q hq p x hx
      exact hr.sharedNoOcc q (by omega) hs p u hu

/-! ## Transfers of runs -/

section Transfer

variable {r r' : Record} {back fwd : WPos → WPos} {New : WPos → Prop} {Old : ℕ → Prop}

/-- **The place relation of a transfer of runs**: a letter of `r'` off the created runs is placed at its image. -/
theorem Record.RunTransfer.seriesPlace (h : Record.RunTransfer Cat K r r' back fwd New Old)
    (hW : PlusRunInvW Cat K r') {N : ℕ} (hOL : Record.OccLetters Cat K r') (hN : N ≤ r'.program.length)
    (hocc : ∀ q < N, ∀ p x, Record.WOcc Cat K r' q p x →
      ¬ New x ∧ ∃ u, Record.WLinked Cat K r (back x) u ∧ Record.WOcc Cat K r q p u) :
    Record.SeriesPlaceBy Cat K N r r' fun x y => (Record.WLetter Cat K r' x ∧ ¬ New x) ∧ y = back x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x _ ⟨⟨hx, hn⟩, rfl⟩
    exact h.letter x hx hn
  · rintro x x' _ _ ⟨⟨hx, hn⟩, rfl⟩ ⟨⟨hx', hn'⟩, rfl⟩
    refine ⟨h.linkBack x x', fun hl => ?_⟩
    obtain ⟨a, -, -, ha, -, hxa, -, -⟩ := hW.arcs x hx
    have hna : ¬ New a := h.notNew hn hxa
    have hba := h.linkBack x a hxa
    have hxa' : Record.WLinked Cat K r' x' a :=
      h.linkEnd x' a hx' hn' ha hna (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) hba)
    exact Relation.EqvGen.trans _ _ _ hxa (Relation.EqvGen.symm _ _ hxa')
  · intro x hx
    by_cases hn : New x
    · exact .inr ⟨h.newArcs x hx hn, fun x' hl _ hc => hc.1.2 (h.newClosed x x' hl hn)⟩
    · exact .inl ⟨x, back x, ⟨⟨hx, hn⟩, rfl⟩, Relation.EqvGen.refl _⟩
  · rintro x _ ⟨⟨hx, -⟩, rfl⟩ -
    exact hW.arcs x hx
  · intro q hq p x hx
    obtain ⟨hn, u, hu, ho⟩ := hocc q hq p x hx
    exact ⟨x, back x, u, Relation.EqvGen.refl _, ⟨⟨hOL q (by omega) p x hx, hn⟩, rfl⟩, hu, ho⟩

/-- **A transfer of runs acts on the runs in series**, the nodes below `N` taken as old. -/
theorem Record.RunTransfer.runSeriesBelow (h : Record.RunTransfer Cat K r r' back fwd New Old)
    (hr : PlusRunInvW Cat K r) (hpre : r.program <+: r'.program) {N : ℕ} (hN : N ≤ r.program.length)
    (hOL : Record.OccLetters Cat K r')
    (hocc : ∀ q < N, ∀ p x, Record.WOcc Cat K r' q p x →
      ¬ New x ∧ ∃ u, Record.WLinked Cat K r (back x) u ∧ Record.WOcc Cat K r q p u) :
    Record.RunSeriesBelow Cat K N r r' := by
  have hW := plusRunInvW_of_runTransfer h hr
  exact Record.runSeriesBelow_of_place hpre hN hr hW (h.seriesPlace hW hOL (le_trans hN hpre.length_le) hocc)

/-- **A transfer of runs whose old nodes include those below `N` acts on the runs in series** below `N`. -/
theorem Record.RunTransfer.runSeriesBelow_of_old (h : Record.RunTransfer Cat K r r' back fwd New Old)
    (hr : PlusRunInvW Cat K r) (hpre : r.program <+: r'.program) {N : ℕ} (hN : N ≤ r.program.length)
    (hOL : Record.OccLetters Cat K r') (hold : ∀ q < N, Old q) :
    Record.RunSeriesBelow Cat K N r r' :=
  h.runSeriesBelow hr hpre hN hOL fun q hq p x hx => by
    obtain ⟨y, hy, hl⟩ := h.leafOcc q (hold q hq) p x hx
    exact ⟨h.newOcc q (hold q hq) p x hx, y, Relation.EqvGen.symm _ _ hl, hy⟩

end Transfer

section TransferN

variable {r r' : Record} {back fwd : WPos → WPos} {New Gone : WPos → Prop} {Old NewLeaf : ℕ → Prop}

/-- **The place relation of a transfer of runs with removed runs and new leaves.** -/
theorem Record.RunTransferN.seriesPlace (h : Record.RunTransferN Cat K r r' back fwd New Gone Old NewLeaf)
    (hW : PlusRunInvW Cat K r') {N : ℕ} (hOL : Record.OccLetters Cat K r') (hN : N ≤ r'.program.length)
    (hocc : ∀ q < N, ∀ p x, Record.WOcc Cat K r' q p x →
      ¬ New x ∧ ∃ u, Record.WLinked Cat K r (back x) u ∧ Record.WOcc Cat K r q p u) :
    Record.SeriesPlaceBy Cat K N r r' fun x y => (Record.WLetter Cat K r' x ∧ ¬ New x) ∧ y = back x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x _ ⟨⟨hx, hn⟩, rfl⟩
    exact (h.letter x hx hn).1
  · rintro x x' _ _ ⟨⟨hx, hn⟩, rfl⟩ ⟨⟨hx', hn'⟩, rfl⟩
    refine ⟨h.linkBack x x', fun hl => ?_⟩
    obtain ⟨a, -, -, ha, -, hxa, -, -⟩ := hW.arcs x hx
    have hna : ¬ New a := h.notNewG hn hxa
    have hba := h.linkBack x a hxa
    have hxa' : Record.WLinked Cat K r' x' a :=
      h.linkEnd x' a hx' hn' ha hna (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl) hba)
    exact Relation.EqvGen.trans _ _ _ hxa (Relation.EqvGen.symm _ _ hxa')
  · intro x hx
    by_cases hn : New x
    · exact .inr ⟨h.newArcs x hx hn, fun x' hl _ hc => hc.1.2 (h.newClosed x x' hl hn)⟩
    · exact .inl ⟨x, back x, ⟨⟨hx, hn⟩, rfl⟩, Relation.EqvGen.refl _⟩
  · rintro x _ ⟨⟨hx, -⟩, rfl⟩ -
    exact hW.arcs x hx
  · intro q hq p x hx
    obtain ⟨hn, u, hu, ho⟩ := hocc q hq p x hx
    exact ⟨x, back x, u, Relation.EqvGen.refl _, ⟨⟨hOL q (by omega) p x hx, hn⟩, rfl⟩, hu, ho⟩

/-- **A transfer of runs with removed runs and new leaves acts on the runs in series**, the nodes below `N` taken
as old. -/
theorem Record.RunTransferN.runSeriesBelow (h : Record.RunTransferN Cat K r r' back fwd New Gone Old NewLeaf)
    (hr : PlusRunInvW Cat K r) (hpre : r.program <+: r'.program) {N : ℕ} (hN : N ≤ r.program.length)
    (hOL : Record.OccLetters Cat K r')
    (hocc : ∀ q < N, ∀ p x, Record.WOcc Cat K r' q p x →
      ¬ New x ∧ ∃ u, Record.WLinked Cat K r (back x) u ∧ Record.WOcc Cat K r q p u) :
    Record.RunSeriesBelow Cat K N r r' := by
  have hW := plusRunInvW_of_runTransferN h hr
  exact Record.runSeriesBelow_of_place hpre hN hr hW (h.seriesPlace hW hOL (le_trans hN hpre.length_le) hocc)

/-- **A transfer of runs with removed runs and new leaves, whose old nodes include those below `N`, acts on the
runs in series** below `N`. -/
theorem Record.RunTransferN.runSeriesBelow_of_old (h : Record.RunTransferN Cat K r r' back fwd New Gone Old NewLeaf)
    (hr : PlusRunInvW Cat K r) (hpre : r.program <+: r'.program) {N : ℕ} (hN : N ≤ r.program.length)
    (hOL : Record.OccLetters Cat K r') (hold : ∀ q < N, Old q) :
    Record.RunSeriesBelow Cat K N r r' :=
  h.runSeriesBelow hr hpre hN hOL (fun q hq p x hx => by
    obtain ⟨y, hy, hl⟩ := h.leafOcc q (hold q hq) p x hx
    exact ⟨h.newOcc q (hold q hq) p x hx, y, Relation.EqvGen.symm _ _ hl, hy⟩)

end TransferN

/-! ## Renamings of letters, records with the same diagram -/

section Iso

variable {r r' : Record} {Φ : WPos → WPos} {back fwd : ℕ → WBlock → WBlock} {Old : ℕ → Prop}

/-- **The place relation of a renaming of letters**: a letter of `r'` is placed at its image. -/
theorem Record.RunIso.seriesPlace (h : Record.RunIso Cat K r r' Φ back fwd Old) {N : ℕ}
    (hOL : Record.OccLetters Cat K r') (hN : N ≤ r'.program.length) (hold : ∀ q < N, Old q) :
    Record.SeriesPlaceBy Cat K N r r' fun x y => Record.WLetter Cat K r' x ∧ y = Φ x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x _ ⟨hx, rfl⟩
    exact h.letter x hx
  · rintro x x' _ _ ⟨-, rfl⟩ ⟨-, rfl⟩
    exact h.linked x x'
  · intro x hx
    exact .inl ⟨x, Φ x, ⟨hx, rfl⟩, Relation.EqvGen.refl _⟩
  · rintro x _ ⟨-, rfl⟩ hy
    exact h.twoEnds hy
  · intro q hq p x hx
    exact ⟨x, Φ x, Φ x, Relation.EqvGen.refl _, ⟨hOL q (by omega) p x hx, rfl⟩, Relation.EqvGen.refl _,
      h.occ' q (hold q hq) p x hx⟩

/-- **A renaming of letters acts on the runs in series**, when the nodes below `N` are old. -/
theorem Record.RunIso.runSeriesBelow (h : Record.RunIso Cat K r r' Φ back fwd Old) (hr : PlusRunInvW Cat K r)
    {N : ℕ} (hN : N ≤ r.program.length) (hOL : Record.OccLetters Cat K r') (hold : ∀ q < N, Old q) :
    Record.RunSeriesBelow Cat K N r r' := by
  have hW := plusRunInvW_of_runIso (Cat := Cat) (K := K) h hr
  have hpre : r.program <+: r'.program := h.same.program ▸ List.prefix_refl _
  exact Record.runSeriesBelow_of_place hpre hN hr hW (h.seriesPlace hOL (le_trans hN hpre.length_le) hold)

end Iso

section Same

variable {r r' : Record}

/-- **The place relation of a record with the same diagram**: every letter is placed at itself. -/
theorem Record.SameDiagram.seriesPlace (h : Record.SameDiagram Cat K r r') {N : ℕ}
    (hOL : Record.OccLetters Cat K r') (hN : N ≤ r'.program.length) :
    Record.SeriesPlaceBy Cat K N r r' fun x y => Record.WLetter Cat K r x ∧ y = x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x _ ⟨hx, rfl⟩
    exact hx
  · rintro x x' _ _ ⟨-, rfl⟩ ⟨-, rfl⟩
    rw [h.wLinked]
  · intro x hx
    rw [h.wLetter] at hx
    exact .inl ⟨x, x, ⟨hx, rfl⟩, Relation.EqvGen.refl _⟩
  · rintro x _ ⟨-, rfl⟩ hy
    unfold Record.TwoEnds
    rw [h.wEnd, h.wLinked]
    exact hy
  · intro q hq p x hx
    have hl := hOL q (by omega) p x hx
    rw [h.wLetter] at hl
    rw [h.wOcc] at hx
    exact ⟨x, x, x, Relation.EqvGen.refl _, ⟨hl, rfl⟩, Relation.EqvGen.refl _, hx⟩

/-- **A record with the same diagram acts on the runs in series.** -/
theorem Record.SameDiagram.runSeriesBelow (h : Record.SameDiagram Cat K r r') (hr : PlusRunInvW Cat K r)
    {N : ℕ} (hN : N ≤ r.program.length) (hOL : Record.OccLetters Cat K r') :
    Record.RunSeriesBelow Cat K N r r' := by
  have hpre : r.program <+: r'.program := h.program ▸ List.prefix_refl _
  exact Record.runSeriesBelow_of_place hpre hN hr (h.plusRunInvW hr)
    (h.seriesPlace hOL (le_trans hN hpre.length_le))

end Same

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-! ## The occurrences of the old nodes along a row -/

/-- **The old nodes occur only where they occurred** from `r` to `r'`, the nodes below `N` taken as old: every
occurrence of an old node that is no shared leaf of `r'` has an occurrence of the same letter in `r`, and the shared
old leaves of `r` stay shared. -/
def Record.OldOccBack (N : ℕ) (r r' : Record) : Prop :=
  (∀ q < N, ¬ Record.SharedLeaf K r' q → ∀ p x, Record.WOcc Cat K r' q p x → ∃ y, Record.WOcc Cat K r q p y) ∧
  (∀ q < N, Record.SharedLeaf K r q → Record.SharedLeaf K r' q)

variable {Cat K}

namespace Record.OldOccBack

theorem refl (N : ℕ) (r : Record) : Record.OldOccBack Cat K N r r :=
  ⟨fun _ _ _ _ x hx => ⟨x, hx⟩, fun _ _ hs => hs⟩

theorem trans {N : ℕ} {r s r' : Record} (h₁ : Record.OldOccBack Cat K N r s) (h₂ : Record.OldOccBack Cat K N s r') :
    Record.OldOccBack Cat K N r r' :=
  ⟨fun q hq hs p x hx => by
    obtain ⟨y, hy⟩ := h₂.1 q hq hs p x hx
    exact h₁.1 q hq (fun h => hs (h₂.2 q hq h)) p y hy,
   fun q hq hs => h₂.2 q hq (h₁.2 q hq hs)⟩

/-- **Along a row of operations** each with old occurrences going back, so do they from the first record to the
last. -/
theorem of_chain {N : ℕ} : ∀ {r : Record} {rs : List Record},
    List.IsChain (Record.OldOccBack Cat K N) (r :: rs) → Record.OldOccBack Cat K N r (rs.getLastD r)
  | r, [], _ => refl N r
  | _, _ :: rs, .cons_cons h hc => by
    rw [List.getLastD_cons]
    exact h.trans (of_chain (rs := rs) hc)

end Record.OldOccBack

/-- **The old nodes occur only where they occurred** from `r` to `r'`: every occurrence of a node below `N` in `r'`
has an occurrence of the same letter in `r`. -/
def Record.OldOccs (Cat : PlusCatalogue Pd) (K : RecordKit) (N : ℕ) (r r' : Record) : Prop :=
  ∀ q < N, ∀ p x, Record.WOcc Cat K r' q p x → ∃ y, Record.WOcc Cat K r q p y

namespace Record.OldOccs

theorem refl (N : ℕ) (r : Record) : Record.OldOccs Cat K N r r := fun _ _ _ x hx => ⟨x, hx⟩

theorem trans {N : ℕ} {r s r' : Record} (h₁ : Record.OldOccs Cat K N r s) (h₂ : Record.OldOccs Cat K N s r') :
    Record.OldOccs Cat K N r r' := fun q hq p x hx => by
  obtain ⟨y, hy⟩ := h₂ q hq p x hx
  exact h₁ q hq p y hy

theorem of_chain {N : ℕ} : ∀ {r : Record} {rs : List Record},
    List.IsChain (Record.OldOccs Cat K N) (r :: rs) → Record.OldOccs Cat K N r (rs.getLastD r)
  | r, [], _ => refl N r
  | _, _ :: rs, .cons_cons h hc => by
    rw [List.getLastD_cons]
    exact h.trans (of_chain (rs := rs) hc)

/-- **The old occurrences off the shared leaves**: with the shared old leaves staying shared. -/
theorem oldOccBack {N : ℕ} {r r' : Record} (h : Record.OldOccs Cat K N r r')
    (hsh : ∀ q < N, Record.SharedLeaf K r q → Record.SharedLeaf K r' q) : Record.OldOccBack Cat K N r r' :=
  ⟨fun q hq _ p x hx => h q hq p x hx, hsh⟩

/-- **From the old occurrences off the shared leaves**, when `r'` keeps the runs of its diagram: a shared leaf of
`r'` occurs nowhere. -/
theorem of_back {N : ℕ} {r r' : Record} (hW : PlusRunInvW Cat K r') (hNl : N ≤ r'.program.length)
    (h : ∀ q < N, ¬ Record.SharedLeaf K r' q → ∀ p x, Record.WOcc Cat K r' q p x → ∃ y, Record.WOcc Cat K r q p y) :
    Record.OldOccs Cat K N r r' := fun q hq p x hx => by
  by_cases hs : Record.SharedLeaf K r' q
  · exact (hW.sharedNoOcc q (by omega) hs p x hx).elim
  · exact h q hq hs p x hx

end Record.OldOccs

section Kinds

variable {r r' : Record} {N : ℕ}

/-- **A transfer of runs whose old nodes include those below `N`**: the old occurrences go back. -/
theorem Record.RunTransfer.oldOccBack {back fwd : WPos → WPos} {New : WPos → Prop} {Old : ℕ → Prop}
    (h : Record.RunTransfer Cat K r r' back fwd New Old) (hold : ∀ q < N, Old q) :
    Record.OldOccBack Cat K N r r' :=
  ⟨fun q hq _ p x hx => by
    obtain ⟨y, hy, -⟩ := h.leafOcc q (hold q hq) p x hx
    exact ⟨y, hy⟩, fun q hq hs => (h.shared q (hold q hq)).mpr hs⟩

/-- **A transfer of runs with removed runs and new leaves, whose old nodes include those below `N`**: the old
occurrences go back. -/
theorem Record.RunTransferN.oldOccBack {back fwd : WPos → WPos} {New Gone : WPos → Prop} {Old NewLeaf : ℕ → Prop}
    (h : Record.RunTransferN Cat K r r' back fwd New Gone Old NewLeaf) (hold : ∀ q < N, Old q) :
    Record.OldOccBack Cat K N r r' :=
  ⟨fun q hq _ p x hx => by
    obtain ⟨y, hy, -⟩ := h.leafOcc q (hold q hq) p x hx
    exact ⟨y, hy⟩, fun q hq hs => (h.shared q (hold q hq)).mpr hs⟩

/-- **A renaming of letters whose old nodes include those below `N`**: the old occurrences go back. -/
theorem Record.RunIso.oldOccBack {Φ : WPos → WPos} {back fwd : ℕ → WBlock → WBlock} {Old : ℕ → Prop}
    (h : Record.RunIso Cat K r r' Φ back fwd Old) (hold : ∀ q < N, Old q) :
    Record.OldOccBack Cat K N r r' :=
  ⟨fun q hq _ p x hx => ⟨Φ x, h.occ' q (hold q hq) p x hx⟩, fun q _ hs => (h.shared q).mpr hs⟩

/-- **A record with the same diagram**, when the shared old leaves stay shared: the old occurrences go back. -/
theorem Record.SameDiagram.oldOccBack (h : Record.SameDiagram Cat K r r')
    (hsh : ∀ q < N, Record.SharedLeaf K r q → Record.SharedLeaf K r' q) :
    Record.OldOccBack Cat K N r r' :=
  ⟨fun _ _ _ p x hx => ⟨x, by rw [h.wOcc] at hx; exact hx⟩, hsh⟩

/-- **A growth of the program**: the old occurrences go back. -/
theorem Record.ExtOK.oldOccs (E : Record.ExtOK Cat K r r') (hN : N ≤ r.program.length) :
    Record.OldOccs Cat K N r r' := fun q hq p x hx => ⟨x, (E.occ (by omega) p x).mp hx⟩

/-- **A transfer of runs whose old nodes include those below `N`**: the old occurrences go back. -/
theorem Record.RunTransfer.oldOccs {back fwd : WPos → WPos} {New : WPos → Prop} {Old : ℕ → Prop}
    (h : Record.RunTransfer Cat K r r' back fwd New Old) (hold : ∀ q < N, Old q) :
    Record.OldOccs Cat K N r r' := fun q hq p x hx => by
  obtain ⟨y, hy, -⟩ := h.leafOcc q (hold q hq) p x hx
  exact ⟨y, hy⟩

/-- **A transfer of runs with removed runs and new leaves**: the old occurrences go back. -/
theorem Record.RunTransferN.oldOccs {back fwd : WPos → WPos} {New Gone : WPos → Prop} {Old NewLeaf : ℕ → Prop}
    (h : Record.RunTransferN Cat K r r' back fwd New Gone Old NewLeaf) (hold : ∀ q < N, Old q) :
    Record.OldOccs Cat K N r r' := fun q hq p x hx => by
  obtain ⟨y, hy, -⟩ := h.leafOcc q (hold q hq) p x hx
  exact ⟨y, hy⟩

/-- **A renaming of letters**: the old occurrences go back. -/
theorem Record.RunIso.oldOccs {Φ : WPos → WPos} {back fwd : ℕ → WBlock → WBlock} {Old : ℕ → Prop}
    (h : Record.RunIso Cat K r r' Φ back fwd Old) (hold : ∀ q < N, Old q) :
    Record.OldOccs Cat K N r r' := fun q hq p x hx => ⟨Φ x, h.occ' q (hold q hq) p x hx⟩

/-- **A record with the same diagram**: the old occurrences go back. -/
theorem Record.SameDiagram.oldOccs (h : Record.SameDiagram Cat K r r') : Record.OldOccs Cat K N r r' :=
  fun _ _ p x hx => ⟨x, by rw [h.wOcc] at hx; exact hx⟩

/-- **A re-rooting on the items**: the old occurrences go back. -/
theorem Record.RerootItems.oldOccs {B : ℕ} {L : List ℕ} (h : Record.RerootItems B L r r') :
    Record.OldOccs Cat K N r r' :=
  (runIso_reroot (Cat := Cat) (K := K) h).oldOccs fun _ _ => trivial


theorem Record.ExtOK.oldOccBack (E : Record.ExtOK Cat K r r') (hN : N ≤ r.program.length) :
    Record.OldOccBack Cat K N r r' :=
  ⟨fun q hq _ p x hx => ⟨x, (E.occ (by omega) p x).mp hx⟩, fun q hq hs => (E.shared (by omega)).mpr hs⟩

/-- **A re-rooting on the items**: the old occurrences go back. -/
theorem Record.RerootItems.oldOccBack {B : ℕ} {L : List ℕ} (h : Record.RerootItems B L r r') :
    Record.OldOccBack Cat K N r r' :=
  (runIso_reroot (Cat := Cat) (K := K) h).oldOccBack fun _ _ => trivial

end Kinds

end SymPlGH.Paper.Section14Record
