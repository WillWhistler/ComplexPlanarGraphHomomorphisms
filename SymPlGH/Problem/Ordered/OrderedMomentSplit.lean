module

public import SymPlGH.Problem.PaddedBoundaryResidues
public import SymPlGH.Problem.TwoSorted.TwoSortedSingleMomentBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedDegrees
public import SymPlGH.Problem.VertexMomentWord
public import SymPlGH.Problem.VertexPathBlockIncidence
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# Splitting a completed moment word at an ordered private vertex

Padding by whole periods makes room for nonempty consecutive
blocks. Each block has its own literal full-period degree
residue, and the boundary stays in the same order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom PlanarHom.MultiGraph
open SymPlGH.OrderedVertexPathRefinement
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d n : ℕ} (D : TwinPhaseCompletionData F l r c d)
    {word : Fin n → Bool}

/-- Residue boundary gadgets over the full moment palette with the given word. -/
abbrev MomentBoundary := ResidueBoundaryGadget D.fullMomentPalette word

variable {D} (H : D.MomentBoundary (word := word))

/-- The private vertices of a moment boundary gadget: the vertices that are not ports. -/
abbrev PrivateSites := {v : ShoreVertices H.input.graph.val // v ∉ Set.range H.ports}

/-- The moment grades marked at a shore vertex, read from the left or right marks. -/
def vertexMomentGrades : ShoreVertices H.input.graph.val → List ℕ :=
  Sum.elim (fun v => (H.input.leftMarks v).map Fin.val) (fun v => (H.input.rightMarks v).map Fin.val)

/-- The moment word of a private vertex, formed from its marked grades. -/
def privateMomentWord (v : PrivateSites H) : MomentWord :=
  MomentWord.ofList (vertexMomentGrades H v.val)

/-- The grades of the private moment word sum to the vertex degree modulo the period. -/
theorem privateMomentWord_legal (v : PrivateSites H) :
    (∑ i, (privateMomentWord H v).grade i) ≡
      boundaryVertexDegree H.input.graph.val v.val [MOD D.period] := by
  rw [privateMomentWord,MomentWord.ofList_sum]
  rcases v with ⟨v,off⟩
  rcases v with a | b
  · exact H.legal.1 a off
  · exact H.legal.2 b off

/-- The host graph of a moment boundary gadget with its ordered ports. -/
abbrev splitHost := graphWithOrderedPorts H.input.graph H.ports

variable (D)

/-- All block sizes and their residues refer to the exact physical
incidences in the chosen ordered drawing. -/
structure OrderedMomentSplit where
  original : OrderedBoundaryDrawing (splitHost H)
  radius : ℝ
  trimming : original.drawing.Trimming radius
  ordering : (splitHost H).IncidenceOrdering
  size : ∀ v : PrivateSites H, Fin ((privateMomentWord H v).tailLength+1) → ℕ
  total : ∀ v, (∑ i, size v i) = ordering.degree (.inr v)
  positive : ∀ v i, 0 < size v i
  residues : ∀ v i, size v i ≡ (privateMomentWord H v).grade i [MOD D.period]
  drawing : OrderedBoundaryDrawing (reindexOrderedPorts (graph trimming ordering) (boundary ordering))

/-- The block structure of an ordered moment split: one block per private vertex, of length one
    more than the tail of its word. -/
def OrderedMomentSplit.blocks (S : D.OrderedMomentSplit H) : Blocks S.ordering where
  count v := (privateMomentWord H v).tailLength+1
  size := S.size
  total := S.total
  positive := S.positive

/-- A common padding period works for every mark word at once.
Only components with a boundary enter this construction. -/
theorem exists_orderedMomentSplit_after_padding (reaches : H.input.graph.ReachesBoundary H.ports)
    (couponPositive : 0 < D.couponExponent) (periodic : ∀ i j, D.core i j ^ D.couponExponent = 1) :
    ∃ H' : D.MomentBoundary (word := word), H'.tensor = H.tensor ∧
      (H.UnmarkedTerminals → H'.UnmarkedTerminals) ∧ Nonempty (D.OrderedMomentSplit H') := by
  let p := D.couponExponent * D.period
  have pPos : 0 < p := Nat.mul_pos couponPositive D.period_pos
  have divides : D.period ∣ p := dvd_mul_left _ _
  have root (i : Fin c) (j : Fin d) : D.completedPresentation.block i j ^ p = 1 := by
    change D.core i j ^ (D.couponExponent * D.period) = 1
    rw [pow_mul,periodic,one_pow]
  let leftNeed (v : Fin H.input.graph.val.leftVertices) :=
    (MomentWord.ofList (vertexMomentGrades H (.inl v))).room D.period
  let rightNeed (v : Fin H.input.graph.val.rightVertices) :=
    (MomentWord.ofList (vertexMomentGrades H (.inr v))).room D.period
  obtain ⟨extra,equal,leftRoom,rightRoom⟩ := H.exists_room_in_periodicBundles
    p pPos divides divides root reaches leftNeed rightNeed
  let H' := H.replicatePeriodicBundles p divides divides (fun _ => extra)
  obtain ⟨original⟩ := exists_graphWithOrderedPorts_drawing H'.input.graph H'.ports H'.ordered
  obtain ⟨radius,trim,ordering,⟨draw⟩⟩ := exists_orderedRefinement original
  have degree (v : PrivateSites H') :
      ordering.degree (.inr v) = boundaryVertexDegree H'.input.graph.val v.val :=
    (ordering.degree_eq _).trans (graphWithOrderedPorts_degree H'.input.graph H'.ports (.inr v))
  have room (v : PrivateSites H') :
      (privateMomentWord H' v).room D.period < ordering.degree (.inr v) := by
    rw [degree]
    rcases v with ⟨v,off⟩
    rcases v with i | j
    · exact leftRoom i off
    · exact rightRoom j off
  have law (v : PrivateSites H') :
      (∑ i, (privateMomentWord H' v).grade i) ≡ ordering.degree (.inr v) [MOD D.period] :=
    (D.privateMomentWord_legal H' v).trans (by rw [degree])
  choose size total ok using fun v : PrivateSites H' =>
    exists_vertexSplitSizes_of_modEq_of_room (privateMomentWord H' v).grade
      (law v) D.period_pos (room v)
  exact ⟨H',equal,fun bare => bare,⟨⟨original,radius,trim,ordering,size,total,
    fun v i => (ok v i).1,fun v i => (ok v i).2,draw⟩⟩⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
