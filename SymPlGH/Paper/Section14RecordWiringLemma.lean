module

public import SymPlGH.Paper.Section14RecordWiringRecordRun
public import SymPlGH.Paper.Section14RecordWiringSeriesOcc
public import SymPlGH.Paper.Section14RecordWiringNodesRunConcrete

/-!
# Lemma 14.39 (Step 1: the wiring record), clauses (a)–(d), at the records of the run of Lemma 14.23

`lemma_14_39`: at every even datum, after the entrance and after every move of the run of Lemma 14.23 (every record
of the run):
* (a) every letter of the string of a readout leaf of a tree (a wire at which a tree ends) is an occurrence of a
  letter of a leaf of the program (`Record.readoutLetter_leaf`), and two letters of leaves of the program whose
  occurrences lie on one run are the same letter of the same leaf, for all leaves of the program; a leaf written once
  for all the displacement wires of its type (`Record.SharedLeaf`) does not occur in the diagram;
* (b) the program and the expressions refer backwards, every node of the program has a nonempty string, every node of
  the expressions is used once; the entrance writes no concatenation and only duals of leaves, and every concatenation
  and every dual that a move writes is written for items consecutive in a round (`Record.NodesConsecutive`); and any
  two consecutive records are joined by a row of steps, each of which writes
  the program after the one before it, leaving its nodes as they are, and places every occurrence of an old node on
  the run of an occurrence of the same letter of that node in the record before it;
* (c) the cups, the pairings of the closings and the rotations stand at the items given by the nodes, between
  consecutive items, and the legs of the content of every face stand at the items of its reading;
* (d) every step acts on the runs in series (a subdivision, a removal, a regrouping or an addition), joining no two
  runs and copying no wire, and such operations keep the runs of the diagram;
and the counts of Lemma 14.23 are those of this description.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- **A wire at which a tree ends is a leaf of the program** (Lemma 14.39 (a)): every letter of the string of a
readout leaf of a tree is an occurrence of a letter of a leaf of the program, traced down the concatenations and duals
of the program. -/
theorem Record.readoutLetter_leaf {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {r : Record}
    (hB : Backward r.program) (hFC : Cat.FlatCat) {κ k : ℕ} (hx : Record.WLetter Cat K r (.side κ 2 k)) :
    ∃ ℓ a, IsProgLeaf r.program ℓ ∧ Record.WOcc Cat K r ℓ a (.side κ 2 k) := by
  rcases hx with ⟨p, -, h2, -⟩ | ⟨p, d, hpd, -, hk⟩
  · omega
  · have hpl : p < r.program.length := lt_of_word_ne (fun h => by
      simp [Record.itemLen, h, PlusCatalogue.flatW] at hk)
    obtain ⟨ℓ, a, -, hℓ, ha, kd, hkd, hpos⟩ := traceLeaf_portOccs hB hFC p hpl k hk
    have hsd : Record.sideDual r κ 2 = false := by
      cases h : (Record.crossingInvs r).lookup κ <;> simp [Record.sideDual, h]
    refine ⟨ℓ, a, hℓ, ha, Or.inr ⟨p, d, hpd, rfl⟩, p, Or.inr ⟨d, hpd⟩, kd, ?_, ?_⟩
    · rw [hsd]; exact hkd
    · simp only [occPos] at hpos; exact hpos.symm

/-- **Lemma 14.39 (Step 1: the wiring record)** at every even datum, along the run of Lemma 14.23. After the entrance
and after every move:
(a) every wire at which a tree ends is a leaf of the program, used for no other wire: every letter of the string of a
readout leaf is an occurrence of a letter of a leaf of the program, two letters of leaves of the program whose
occurrences lie on one run are the same letter of the same leaf, and a leaf shared by the displacement wires of its
type does not occur;
(b) the program and the expressions are written backwards, every node of the program has a nonempty string, every node
of the expressions is used once; the entrance writes no concatenation and only duals of leaves, and every
concatenation and every dual that a move writes is written for items consecutive in a round; and consecutive records
are joined by rows of steps, each writing the program after the one before it and leaving its nodes as they are, so
that the program of a record is a prefix of the program of the next;
(c) the cups, the pairings of the closings and the rotations stand at the items given by the nodes, between
consecutive items, and the legs of the content of every face stand at the items of its reading;
(d) every step acts on the runs in series (a subdivision, a removal, a regrouping or an addition), joining no two runs
and copying no wire, and such operations keep the runs of the diagram;
and the counts of Lemma 14.23 are those of this description. -/
theorem lemma_14_39 {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {period : ℕ} (Cy : FramedCyclicPresentation D period)
    (hev : FramedCyclicPresentation.IsEvenDatum D period) (hraw : Cy.HasFiniteRawType) (hroots : D.ConjugationRoots)
    (E : EvenRouteEntrance D Cy) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery Cy hev hraw hroots E W).concrete.pieces
      -- (b), (d): consecutive records are joined by rows of steps, and the program is written after the one before
      (∀ x, List.IsChain (Record.RunRow S.cat S.K) (S.run x).records) ∧
      (∀ x, List.IsChain (fun r r' : Record => r.program <+: r'.program) (S.run x).records) ∧
      -- (b): the entrance writes no concatenation and only duals of leaves; every concatenation and every dual that a
      -- move writes is written for items consecutive in a round
      (∀ x, (S.run x).records.head? = some (S.entrance x) ∧ (S.entrance x).EntranceLeafDuals ∧
        List.IsChain (Record.NodesConsecutive S.cat S.K) (S.run x).records) ∧
      -- (a), (b), (c), the counts
      (∀ x, ∀ r ∈ (S.run x).records,
        (∀ κ k, Record.WLetter S.cat S.K r (.side κ 2 k) →
          ∃ ℓ a, IsProgLeaf r.program ℓ ∧ Record.WOcc S.cat S.K r ℓ a (.side κ 2 k)) ∧
        (∀ q < r.program.length, ∀ q' < r.program.length,
          (∃ c o, r.program.getD q .empty = .letter c o) → (∃ c o, r.program.getD q' .empty = .letter c o) →
          ∀ p p' a b, Record.WOcc S.cat S.K r q p a → Record.WOcc S.cat S.K r q' p' b →
            Record.WLinked S.cat S.K r a b → q = q' ∧ p = p') ∧
        (∀ q < r.program.length, Record.SharedLeaf S.K r q → ∀ p a, ¬ Record.WOcc S.cat S.K r q p a) ∧
        (Backward r.program ∧ (∀ p < r.program.length, r.program.word p ≠ []) ∧ r.ExprsLinear ∧
          r.ExprsBackward) ∧
        (r.ContentItems S.K ∧ ∀ f ∈ r.faces, (nodeValue S.K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord) ∧
        Bounded (gsize D x) r) ∧
      -- (c): the cups, closings and rotations
      (∀ x, ∀ r ∈ (S.run x).records, ∀ i (hi : i < r.exprs.length),
        (∀ p, r.exprs[i] = .cup p → r.exprLegs S.K i = some ([], [Item.node p false, Item.node p true])) ∧
        (∀ p a k, r.exprs[i] = .placeCup p a k → ∀ y, r.exprLegs S.K i = some y →
          ∃ x c, r.exprLegs S.K a = some x ∧ splitItems r.program k x.2 = some c ∧
            y = (x.1, c.1 ++ [Item.node p false, Item.node p true] ++ c.2)) ∧
        (∀ a k p, r.exprs[i] = .close a k p → ∀ y, r.exprLegs S.K i = some y →
          ∃ x c d, r.exprLegs S.K a = some x ∧ splitItems r.program k x.2 = some c ∧
            splitItems r.program (2 * (r.program.word p).length) c.2 = some d ∧
            itemsWord r.program d.1 = r.program.word p ++ WordNode.dualWord (r.program.word p) ∧
            y = (x.1, c.1 ++ d.2)) ∧
        (∀ a k, r.exprs[i] = .rotate a k → ∀ y, r.exprLegs S.K i = some y →
          ∃ x c, r.exprLegs S.K a = some x ∧ x.1 = [] ∧ splitItems r.program k x.2 = some c ∧
            y = (x.1, c.2 ++ c.1))) ∧
      -- (d): operations in series, and rows of the operations of the moves, keep the runs
      (∀ r r', PlusRunInvW S.cat S.K r → Record.RunSeries S.cat S.K r r' → PlusRunInvW S.cat S.K r') ∧
      (∀ r rs, PlusRunInvW S.cat S.K r → List.IsChain (Record.RunLink S.cat S.K) (r :: rs) →
        PlusRunInvW S.cat S.K (rs.getLastD r)) := by
  letI := E.nonempty
  intro W
  obtain ⟨h1, h2, h3, h4, h5⟩ := lemma14_39_run Cy hev hraw hroots E W
  have hinv := (partsEvery Cy hev hraw hroots E W).concrete.pieces.plusRunInvW_records
  have hrun := (partsEvery Cy hev hraw hroots E W).concrete.pieces.runInv_records
  refine ⟨h1, fun x => (h1 x).imp fun _ _ h => Record.RunRow.program_prefix h,
    fun x => concrete_records_nodesConsecutive E.X Cy (partsEvery Cy hev hraw hroots E W) x,
    fun x r hr => ⟨fun κ k hx =>
    Record.readoutLetter_leaf (h2 x r hr).2.1.1 (plusCatalogue_flatCat E.X (routeBlocks E.X) (routeBanks E.X)) hx,
    ?_, ?_, ?_,
    (h2 x r hr).2.2.1, (h2 x r hr).2.2.2⟩, h3, h4, h5⟩
  · intro q hq q' hq' hl hl' p p' a b ha hb hab
    have I := hinv x r hr
    by_cases hs : Record.SharedLeaf (partsEvery Cy hev hraw hroots E W).concrete.pieces.K r q
    · exact absurd ha (I.sharedNoOcc q hq hs p a)
    by_cases hs' : Record.SharedLeaf (partsEvery Cy hev hraw hroots E W).concrete.pieces.K r q'
    · exact absurd hb (I.sharedNoOcc q' hq' hs' p' b)
    exact I.leafWires q hq q' hq' hl hl' hs hs' p p' a b ha hb hab
  · exact (hinv x r hr).sharedNoOcc
  · exact ⟨(h2 x r hr).2.1.1, (h2 x r hr).2.1.2.1, (h2 x r hr).2.1.2.2, (hrun x r hr).exprBackward⟩

end SymPlGH.Paper.Section14Record
