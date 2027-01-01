module

public import SymPlGH.Paper.Section14RecordWiringRunsSeries
public import SymPlGH.Paper.Section14RecordWiringCups

/-!
# Lemma 14.39, clauses (a)–(d), along the run of Lemma 14.23 (Section 14.10.1)

After the entrance and after every move of the run of Lemma 14.23 at an even datum (`partsEvery`):
(a) a leaf of the program is used for one wire only; (b) the program and the expressions are written once and
backwards, and consecutive records are joined by rows of steps, each of which writes the program after the one before
it and leaves its nodes as they are; (c) every cup is the cup of one node of the program with its two legs at items
given by that node, a placed cup puts them between consecutive items, the pairing of a closing is that of consecutive
items whose letters are the string of a node followed by its dual, and a rotation bends items round at an item
boundary (`wiringCups`, at every record of the run); (d) every step acts on the runs in series, joining no two runs
and copying no wire; and the counts of Lemma 14.23 are those of the description (`lemma14_39_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- **Lemma 14.39 (c) at every record of the run of Lemma 14.23**: the cups, closings and rotations of the expressions
of every record of the run, read off the items. -/
theorem Section14Pieces.cups_records {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    (S : Section14Pieces D) (x : Input D) : ∀ r ∈ (S.run x).records, ∀ i (hi : i < r.exprs.length),
    (∀ p, r.exprs[i] = .cup p → r.exprLegs S.K i = some ([], [Item.node p false, Item.node p true])) ∧
    (∀ p a k, r.exprs[i] = .placeCup p a k → ∀ y, r.exprLegs S.K i = some y →
      ∃ x c, r.exprLegs S.K a = some x ∧ splitItems r.program k x.2 = some c ∧
        y = (x.1, c.1 ++ [Item.node p false, Item.node p true] ++ c.2)) ∧
    (∀ a k p, r.exprs[i] = .close a k p → ∀ y, r.exprLegs S.K i = some y →
      ∃ x c d, r.exprLegs S.K a = some x ∧ splitItems r.program k x.2 = some c ∧
        splitItems r.program (2 * (r.program.word p).length) c.2 = some d ∧
        itemsWord r.program d.1 = r.program.word p ++ WordNode.dualWord (r.program.word p) ∧ y = (x.1, c.1 ++ d.2)) ∧
    (∀ a k, r.exprs[i] = .rotate a k → ∀ y, r.exprLegs S.K i = some y →
      ∃ x c, r.exprLegs S.K a = some x ∧ x.1 = [] ∧ splitItems r.program k x.2 = some c ∧ y = (x.1, c.2 ++ c.1)) :=
  fun r hr i hi => wiringCups S.K (S.runInv_records x r hr).exprBackward i hi

/-- **Lemma 14.39 at every even datum, along the run of Lemma 14.23**, clauses (a)–(d) as facts of the run: after the
entrance and after every move, (a) a leaf of the program is used for one wire only; (b) the program and the
expressions are written backwards, every node of the program has a nonempty string and every node of the expressions
is used once, and any two consecutive records are joined by a row of steps, each writing the program after the one
before it and leaving its nodes as they are; (c) the cups, the pairings of the closings and the rotations stand at the
items given by the nodes, between consecutive items, and the legs of the content of every face stand at the items of
its reading; (d) every step acts on the runs in series (a subdivision, a removal, a regrouping or an addition), joining
no two runs and copying no wire, and such operations keep the runs of the diagram; and the counts of Lemma 14.23 are
those of this description. -/
theorem lemma14_39_run {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {period : ℕ} (Cy : FramedCyclicPresentation D period)
    (hev : FramedCyclicPresentation.IsEvenDatum D period) (hraw : Cy.HasFiniteRawType) (hroots : D.ConjugationRoots)
    (E : EvenRouteEntrance D Cy) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery Cy hev hraw hroots E W).concrete.pieces
      -- (b), (d): consecutive records are joined by rows of steps
      (∀ x, List.IsChain (Record.RunRow S.cat S.K) (S.run x).records) ∧
      -- (a), (b), (c), the counts
      (∀ x, ∀ r ∈ (S.run x).records,
        (∀ q < r.program.length, ∀ q' < r.program.length,
          (∃ c o, r.program.getD q .empty = .letter c o) → (∃ c o, r.program.getD q' .empty = .letter c o) →
          ¬ Record.SharedLeaf S.K r q → ¬ Record.SharedLeaf S.K r q' →
          ∀ p p' a b, Record.WOcc S.cat S.K r q p a → Record.WOcc S.cat S.K r q' p' b →
            Record.WLinked S.cat S.K r a b → q = q' ∧ p = p') ∧
        (Backward r.program ∧ (∀ p < r.program.length, r.program.word p ≠ []) ∧ r.ExprsLinear) ∧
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
  obtain ⟨h1, h2, h3, h4⟩ := lemma14_39_rows_concrete Cy hev hraw hroots E W
  exact ⟨h1, h2, (partsEvery Cy hev hraw hroots E W).concrete.pieces.cups_records, h3, h4⟩

end SymPlGH.Paper.Section14Record
