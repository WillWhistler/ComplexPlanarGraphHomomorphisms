module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedPublicComparison
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport
public import SymPlGH.Problem.RankOneTensorRelabel
public import SymPlGH.Problem.Induction

/-! A symmetric interaction with complete bipartite support can be
evaluated through its rectangular block, with the same field basis. -/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Reduction.Exact
open scoped Classical

variable {q : ℕ} (P : Presentation q) (side : Fin q → Bool)

/-- The number of colours on a declared shore. -/
abbrev bipartiteShoreSize (b : Bool) : ℕ := Fintype.card {c : Fin q // side c = b}

def BipartiteSupportBlock.shoreColour (b : Bool) :
    Fin (bipartiteShoreSize side b) ≃ {c : Fin q // side c = b} :=
  (Fintype.equivFin _).symm
open BipartiteSupportBlock

def orderedColours :
    Fin (bipartiteShoreSize side false) ⊕ Fin (bipartiteShoreSize side true) ≃ Fin q :=
  (Equiv.sumCongr (shoreColour side false)
    ((shoreColour side true).trans (Equiv.subtypeEquivRight
      (fun c => by cases side c <;> simp)))).trans
    (Equiv.sumCompl (fun c => side c = false))

/-- Number the original colours with the left shore first. -/
def bipartiteBlockColourEquiv :
    Fin q ≃ Fin (bipartiteShoreSize side false + bipartiteShoreSize side true) :=
  (orderedColours side).symm.trans finSumFinEquiv

/-- Extract the cross-shore matrix with the original exact field and
empty mark lists. -/
def bipartiteBlockPresentation :
    TwoSorted.Presentation (bipartiteShoreSize side false) (bipartiteShoreSize side true) :=
  TwoSorted.unmarkedPresentation P.field
    (fun i j => P.interaction.table (shoreColour side false i).val (shoreColour side true j).val)

/-- Complete bipartite support gives a zero-free rectangular block, and
surjectivity gives two nonempty colour sorts. -/
theorem bipartiteBlock_nonempty_zeroFree (onto : Function.Surjective side)
    (support : ∀ i j, P.interaction.table i j = 0 ↔ side i = side j) :
    0 < bipartiteShoreSize side false ∧ 0 < bipartiteShoreSize side true ∧
      ∀ i j, (bipartiteBlockPresentation P side).block i j ≠ 0 := by
  have positive (b : Bool) : 0 < bipartiteShoreSize side b := by
    obtain ⟨c, hc⟩ := onto b
    have : Nonempty {c : Fin q // side c = b} := ⟨⟨c, hc⟩⟩
    exact Fintype.card_pos
  refine ⟨positive false, positive true, ?_⟩
  intro i j zero
  let a := shoreColour side false i
  let b := shoreColour side true j
  have same := (support a.val b.val).mp zero
  exact Bool.false_ne_true (a.property.symm.trans (same.trans b.property))

/-- In shore order, the original table agrees entrywise with the
symmetric double of the rectangular block. -/
theorem bipartiteBlock_matrix_relabel
    (support : ∀ i j, P.interaction.table i j = 0 ↔ side i = side j)
    (i j : Fin q) :
    P.interaction.table i j =
      (bipartiteBlockPresentation P side).symmetricBlockPresentation.interaction.table
        (bipartiteBlockColourEquiv side i) (bipartiteBlockColourEquiv side j) := by
  let block := (bipartiteBlockPresentation P side).block
  obtain ⟨a, rfl⟩ := (orderedColours side).surjective i
  obtain ⟨b, rfl⟩ := (orderedColours side).surjective j
  change P.interaction.table (orderedColours side a) (orderedColours side b) =
    TwoSorted.symmetricBlock block
      (bipartiteBlockColourEquiv side (orderedColours side a))
      (bipartiteBlockColourEquiv side (orderedColours side b))
  simp only [bipartiteBlockColourEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases a with i | i <;> rcases b with j | j
  · exact ((support _ _).mpr ((shoreColour side false i).property.trans
      (shoreColour side false j).property.symm)).trans
      (TwoSorted.symmetricBlock_left_left block i j).symm
  · exact (TwoSorted.symmetricBlock_left_right block i j).symm
  · exact (P.interaction.symmetric _ _).trans
      (TwoSorted.symmetricBlock_right_left block j i).symm
  · exact ((support _ _).mpr ((shoreColour side true i).property.trans
      (shoreColour side true j).property.symm)).trans
      (TwoSorted.symmetricBlock_right_right block i j).symm

private abbrev FieldBits := (PlanarHom.Complexity.numberFieldEncoding
  P.field.planarHomBasis).toFinEncoding

end SymPlGH.GHStatement
