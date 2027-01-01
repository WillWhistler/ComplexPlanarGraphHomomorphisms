module

public import SymPlGH.Problem.Numbered.NumberedOccurrencePath
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry

/-!
# Attach two literal end darts to a simple path

The new end vertices are separate from the original path.
Every old occurrence keeps its position between the two additions.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.NumberedOccurrencePath

open Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {n : ℕ}

def withEndsVertex (P : NumberedOccurrencePath G n) (start finish : V) : Fin (n+3) → V :=
  Fin.cases start (Fin.lastCases finish P.vertex)

def withEndsStep (P : NumberedOccurrencePath G n) (first last : Dart E) : Fin (n+2) → Dart E :=
  Fin.cases first (Fin.lastCases last P.step)

theorem midpoint_read (P : NumberedOccurrencePath G n) (start finish : V) (i : Fin (n+1)) :
    withEndsVertex P start finish i.castSucc.succ = P.vertex i := by
  rw [withEndsVertex,Fin.cases_succ,Fin.lastCases_castSucc]

theorem start_read (P : NumberedOccurrencePath G n) (start finish : V) :
    withEndsVertex P start finish 0 = start := rfl

theorem end_read (P : NumberedOccurrencePath G n) (start finish : V) :
    withEndsVertex P start finish (Fin.last (n+2)) = finish := by
  change withEndsVertex P start finish (Fin.last (n+1)).succ = finish
  rw [withEndsVertex,Fin.cases_succ,Fin.lastCases_last]

theorem first_read (P : NumberedOccurrencePath G n) (first last : Dart E) :
    withEndsStep P first last 0 = first := rfl

theorem middle_read (P : NumberedOccurrencePath G n) (first last : Dart E) (i : Fin n) :
    withEndsStep P first last i.castSucc.succ = P.step i := by
  rw [withEndsStep,Fin.cases_succ,Fin.lastCases_castSucc]

theorem last_read (P : NumberedOccurrencePath G n) (first last : Dart E) :
    withEndsStep P first last (Fin.last (n+1)) = last := by
  change withEndsStep P first last (Fin.last n).succ = last
  rw [withEndsStep,Fin.cases_succ,Fin.lastCases_last]

/-- Extend the path by one displayed dart at each end. -/
def withEndDarts (P : NumberedOccurrencePath G n) (start finish : V) (first last : Dart E)
    (apart : start ≠ finish) (freshStart : ∀ i, start ≠ P.vertex i) (freshEnd : ∀ i, finish ≠ P.vertex i)
    (starts : G.dartPair first = (start,P.vertex 0))
    (finishes : G.dartPair last = (P.vertex (Fin.last n),finish)) : NumberedOccurrencePath G (n+2) where
  vertex := withEndsVertex P start finish
  step := withEndsStep P first last
  simple := by
    intro i j equal
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j
      cases j using Fin.lastCases
      · rw [start_read,show (Fin.last (n+1)).succ = Fin.last (n+2) from rfl,end_read] at equal
        exact (apart equal).elim
      · rw [start_read,midpoint_read] at equal
        exact (freshStart _ equal).elim
    · rename_i i
      cases i using Fin.lastCases
      · rw [show (Fin.last (n+1)).succ = Fin.last (n+2) from rfl,end_read,start_read] at equal
        exact (apart equal.symm).elim
      · rw [midpoint_read,start_read] at equal
        exact (freshStart _ equal.symm).elim
    · rename_i i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · rfl
      · rw [show (Fin.last (n+1)).succ = Fin.last (n+2) from rfl,end_read,midpoint_read] at equal
        exact (freshEnd _ equal).elim
      · rw [show (Fin.last (n+1)).succ = Fin.last (n+2) from rfl,midpoint_read,end_read] at equal
        exact (freshEnd _ equal.symm).elim
      · rw [midpoint_read,midpoint_read] at equal
        rw [P.simple equal]
  endpoints i := by
    cases i using Fin.cases
    · rw [first_read,starts]
      change (start,P.vertex 0) = (withEndsVertex P start finish 0,withEndsVertex P start finish
        (0 : Fin (n+1)).castSucc.succ)
      rw [start_read,midpoint_read]
    · rename_i i
      cases i using Fin.lastCases
      · rw [show (Fin.last n).succ = Fin.last (n+1) from rfl,last_read,finishes]
        change _ = (withEndsVertex P start finish (Fin.last n).castSucc.succ,
          withEndsVertex P start finish (Fin.last (n+2)))
        rw [midpoint_read,end_read]
      · rename_i i
        rw [middle_read,P.endpoints]
        change _ = (withEndsVertex P start finish i.castSucc.castSucc.succ,
          withEndsVertex P start finish i.succ.castSucc.succ)
        rw [midpoint_read,midpoint_read]

section

variable (P : NumberedOccurrencePath G n) (start finish : V) (first last : Dart E)
variable (apart : start ≠ finish) (freshStart : ∀ i, start ≠ P.vertex i) (freshEnd : ∀ i, finish ≠ P.vertex i)
variable (starts : G.dartPair first = (start,P.vertex 0)) (finishes : G.dartPair last = (P.vertex (Fin.last n),finish))

abbrev OccurrencePathEnds.path := P.withEndDarts start finish first last apart freshStart freshEnd starts finishes
open OccurrencePathEnds

/-- The path extended by end darts ends at the finish vertex. -/
theorem withEndDarts_finish :
    (path P start finish first last apart freshStart freshEnd starts finishes).vertex (Fin.last (n+2)) = finish :=
  end_read P start finish

/-- The inner steps of the path with end darts are the original steps. -/
theorem withEndDarts_step (i : Fin n) :
    (path P start finish first last apart freshStart freshEnd starts finishes).step i.castSucc.succ = P.step i :=
  middle_read P first last i

/-- Before its final endpoint, a capped path only reads its
new start and its original vertices. -/
theorem withEndDarts_beforeLast (i : Fin (n+2)) :
    (path P start finish first last apart freshStart freshEnd starts finishes).vertex i.castSucc = start ∨
      ∃ j : Fin (n+1),
        (path P start finish first last apart freshStart freshEnd starts finishes).vertex i.castSucc = P.vertex j := by
  cases i using Fin.cases
  · exact Or.inl rfl
  · exact Or.inr ⟨_,midpoint_read P start finish _⟩

/-- Every capped path dart is one of the two caps or an
original path dart at its old position. -/
theorem withEndDarts_step_mem (used : Set E) (atFirst : first.1 ∈ used) (atLast : last.1 ∈ used)
    (within : ∀ i, (P.step i).1 ∈ used) (i : Fin (n+2)) :
    ((path P start finish first last apart freshStart freshEnd starts finishes).step i).1 ∈ used := by
  cases i using Fin.cases
  · exact atFirst
  · rename_i j
    cases j using Fin.lastCases
    · change (withEndsStep P first last (Fin.last (n+1))).1 ∈ used
      rw [last_read]
      exact atLast
    · rw [withEndDarts_step]
      exact within _

end

/-- If all path darts and the initial vertex are selected, every
numbered vertex belongs to the same selected subgraph. -/
theorem vertices_in_subgraph (P : NumberedOccurrencePath G n) (S : SelectedSubgraph G)
    (initial : P.vertex 0 ∈ S.vertices) (steps : ∀ i, (P.step i).1 ∈ S.edges)
    (i : Fin (n+1)) : P.vertex i ∈ S.vertices := by
  refine Fin.cases initial ?_ i
  intro j
  have endAt := congrArg Prod.snd (P.endpoints j)
  change (G.dartPair (P.step j)).2 = P.vertex j.succ at endAt
  rw [← endAt]
  have keep := steps j
  generalize equality : P.step j = dart at keep ⊢
  rcases dart with ⟨edge,side⟩
  cases side
  · exact S.source_mem _ keep
  · exact S.target_mem _ keep

end PlanarHom.MultiGraph.NumberedOccurrencePath
