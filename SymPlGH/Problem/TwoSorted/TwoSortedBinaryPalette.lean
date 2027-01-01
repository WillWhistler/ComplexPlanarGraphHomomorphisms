module

public import SymPlGH.Problem.TwoSorted.TwoSortedBlock
public import SymPlGH.Problem.Binary.BinaryCSPPlanarity

/-!
# A finite ordered binary palette for labelled bipartite queries

Two rectangular tables give two ordered binary signatures on the disjoint
union of their colour sets. Entries outside the declared left-to-right
block are zero. The order matters: the tables need not be symmetric.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement

/-- Zero extension of an ordered rectangular table to one colour set. -/
def orderedBlock {K : Type} [Zero K] {l r : ℕ}
    (B : Fin l → Fin r → K) :
    Fin (l + r) → Fin (l + r) → K :=
  fun a b =>
    match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
    | Sum.inl x, Sum.inr y => B x y
    | _, _ => 0

/-- The ordered block reads the block from left to right. -/
@[simp] theorem orderedBlock_left_right {K : Type} [Zero K]
    {l r : ℕ} (B : Fin l → Fin r → K)
    (x : Fin l) (y : Fin r) :
    orderedBlock B (Fin.castAdd r x) (Fin.natAdd l y) = B x y := by
  change orderedBlock B
    (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inr y)) = _
  simp [orderedBlock]

/-- The ordered block vanishes on left pairs. -/
@[simp] theorem orderedBlock_left_left {K : Type} [Zero K]
    {l r : ℕ} (B : Fin l → Fin r → K)
    (x y : Fin l) :
    orderedBlock B (Fin.castAdd r x) (Fin.castAdd r y) = 0 := by
  change orderedBlock B
    (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inl y)) = _
  simp [orderedBlock]

/-- The ordered block vanishes from right to left. -/
@[simp] theorem orderedBlock_right_left {K : Type} [Zero K]
    {l r : ℕ} (B : Fin l → Fin r → K)
    (x : Fin r) (y : Fin l) :
    orderedBlock B (Fin.natAdd l x) (Fin.castAdd r y) = 0 := by
  change orderedBlock B
    (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inl y)) = _
  simp [orderedBlock]

/-- The ordered block vanishes on right pairs. -/
@[simp] theorem orderedBlock_right_right {K : Type} [Zero K]
    {l r : ℕ} (B : Fin l → Fin r → K)
    (x y : Fin r) :
    orderedBlock B (Fin.natAdd l x) (Fin.natAdd l y) = 0 := by
  change orderedBlock B
    (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inr y)) = _
  simp [orderedBlock]

/-- One finite binary signature for an ordered rectangular table. -/
def orderedBlockSignature {K : Type} [Zero K] {l r : ℕ}
    (B : Fin l → Fin r → K) :
    BinaryPlanarCSP.Statement.Signature K (l + r) where
  arity := 2
  arity_one_or_two := Or.inr rfl
  table x := orderedBlock B (x 0) (x 1)

/-- The two signatures used by the labelled Gram query, in label order. -/
def twoBlockPresentation {l r : ℕ}
    (field : ExactFieldPresentation)
    (B C : Fin l → Fin r → field.K) :
    BinaryPlanarCSP.Statement.Presentation (l + r) where
  field := field
  palette := [orderedBlockSignature B, orderedBlockSignature C]

/-- The two-block palette has two signatures. -/
@[simp] theorem twoBlockPresentation_palette_length {l r : ℕ}
    (field : ExactFieldPresentation)
    (B C : Fin l → Fin r → field.K) :
    (twoBlockPresentation field B C).palette.length = 2 := rfl

/-- An edge occurrence retains its ordered left and right endpoints. Its
Boolean label selects one of the two fixed binary signatures. -/
def blockEdgeOccurrence (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool) (e : Fin g.edges.length) :
    BinaryPlanarCSP.Statement.ConstraintOccurrence
      (g.leftVertices + g.rightVertices) where
  label := if labels e then 1 else 0
  args := [Fin.castAdd g.rightVertices
      ⟨(g.edges.get e).1, (h e).1⟩,
    Fin.natAdd g.leftVertices
      ⟨(g.edges.get e).2, (h e).2⟩]

/-- One official binary-CSP occurrence per ordered labelled edge. -/
def labelledBlockCSPRaw (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool) :
    BinaryPlanarCSP.Statement.RawCode where
  variableCount := g.leftVertices + g.rightVertices
  constraints := List.ofFn (blockEdgeOccurrence g h labels)

/-- The raw labelled block CSP has one constraint per edge of the graph code. -/
@[simp] theorem labelledBlockCSPRaw_constraints_length
    (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool) :
    (labelledBlockCSPRaw g h labels).constraints.length =
      g.edges.length := by
  simp [labelledBlockCSPRaw]

/-- The constraint of the raw labelled block CSP at an edge is the block edge occurrence of that
    edge. -/
theorem labelledBlockCSPRaw_get
    (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool) (e : Fin g.edges.length) :
    (labelledBlockCSPRaw g h labels).constraints.get
        (Fin.cast (labelledBlockCSPRaw_constraints_length g h labels).symm e) =
      blockEdgeOccurrence g h labels e := by
  change (List.ofFn (blockEdgeOccurrence g h labels)).get
    (Fin.cast (labelledBlockCSPRaw_constraints_length g h labels).symm e) = _
  rw [List.get_ofFn]
  congr 1

/-- The two entries are fixed palette labels, and each occurrence has
exactly the two declared slots. -/
theorem labelledBlockCSPRaw_wellFormed {l r : ℕ}
    (field : ExactFieldPresentation)
    (B C : Fin l → Fin r → field.K)
    (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool) :
    (labelledBlockCSPRaw g h labels).WellFormed
      (twoBlockPresentation field B C).palette := by
  intro c
  obtain ⟨e, rfl⟩ :=
    (finCongr (labelledBlockCSPRaw_constraints_length g h labels).symm).surjective c
  rw [finCongr_apply]
  rw [labelledBlockCSPRaw_get]
  cases hlabel : labels e <;>
    simp [blockEdgeOccurrence, twoBlockPresentation,
      orderedBlockSignature, hlabel] <;> rfl

end SymPlGH.TwoSorted
