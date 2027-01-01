module

public import SymPlGH.Problem.Folded.FoldedRegionRecipeData
public import SymPlGH.Problem.Numbered.NumberedComponentBlockSchedule
public import PlanarHom.ListReverseMachines

/-!
# Restore components in the original first-appearance order

Peel the latest first occurrence among the remaining components.
Noninterleaving guarantees its entire component is contiguous.
All earlier first positions survive, so both fields of each deletion
can be computed once on the original numbered rim.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
open scoped List

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines

abbrev NumberedFirstAppearancePeel.N := BitEncoding.nat
open NumberedFirstAppearancePeel
abbrev NumberedFirstAppearancePeel.L := N.list
abbrev NumberedFirstAppearancePeel.Edit := N.prod (N.prod L)

def peelOccurrenceCount (name : ℕ) (row : List ℕ) : ℕ :=
  (row.filter (fun p => decide (name = p))).length

/-- The first positions of the earlier components are unaffected by
all later-first deletions. Compute the span lengths on the original
printed row as well. -/
def firstAppearanceComponentPeel (input : List ℕ × List ℕ) : List BodyEdit :=
  input.2.reverse.map (fun key => (input.1.idxOf key,peelOccurrenceCount key input.1,[]))

/-- Computing the first appearance component peel is in polynomial time. -/
theorem fp_firstAppearanceComponentPeel : FP (L.prod L) Edit.list firstAppearanceComponentPeel := by
  let swap := (fp_snd L N).pair (fp_fst L N)
  let index := swap.comp GraphComponentMachines.fp_index
  have occurrence : FP (N.prod L) N (fun p => peelOccurrenceCount p.1 p.2) :=
    (ListContextFilterMachines.fp_filterWithContext N N
      (fun p => decide (p.1 = p.2)) NatListSumMachines.fp_equal).comp (ListCodecMachines.fp_length N)
  let entry := index.pair ((swap.comp occurrence).pair (fp_const (L.prod N) L []))
  let prepared := (fp_fst L L).pair ((fp_snd L L).comp (ListReverseMachines.fp_reverse N))
  exact prepared.comp (ListContextMachines.fp_mapWithContext L N Edit _ entry)

end SymPlGH

namespace PlanarHom.MultiGraph.RimComponentsNoncrossing

open SymPlGH SymPlGH.Record

variable {A J : Type*} {component : A → J} {word : List A} (key : J ↪ ℕ)
local notation "name" => key ∘ component
local notation "labels" => word.map (name)

end PlanarHom.MultiGraph.RimComponentsNoncrossing
