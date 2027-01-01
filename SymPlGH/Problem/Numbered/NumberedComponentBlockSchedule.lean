module

public import SymPlGH.Problem.Numbered.NumberedComponentBlockScan
public import SymPlGH.Problem.Body.BodyComponentBlockSchedule

/-!
# Compile the order of component block insertions

The forward instructions delete one component at a time. Read
backwards, the same cuts restore the actual original port interval
at its recorded gap. The fuel has one entry per represented label.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines ListFlattenMachines

abbrev NumberedComponentBlockSchedule.N := BitEncoding.nat
open NumberedComponentBlockSchedule
abbrev NumberedComponentBlockSchedule.L := N.list
abbrev NumberedComponentBlockSchedule.Edit := N.prod (N.prod L)

def sameComponentNumber (p : ℕ × ℕ) : Bool := decide (p.1 = p.2)

/-- Keep the first written occurrence of every numerical component key. -/
def numberedDistinctLabels : List ℕ → List ℕ := ListDedupMachines.dedup sameComponentNumber

/-- Computing the distinct labels of a row is in polynomial time. -/
theorem fp_numberedDistinctLabels : FP L L numberedDistinctLabels :=
  ListDedupMachines.fp_dedup N sameComponentNumber NatListSumMachines.fp_equal

private theorem sameComponentNumber_rel (a b : ℕ) :
    ListDedupMachines.Rel sameComponentNumber a b ↔ a = b := by
  simp [ListDedupMachines.Rel,sameComponentNumber]

private theorem sameComponentNumber_equivalence :
    Equivalence (ListDedupMachines.Rel sameComponentNumber) :=
  ⟨fun x => (sameComponentNumber_rel x x).2 rfl,
    fun h => (sameComponentNumber_rel _ _).2 ((sameComponentNumber_rel _ _).1 h).symm,
    fun h₁ h₂ => (sameComponentNumber_rel _ _).2
      (((sameComponentNumber_rel _ _).1 h₁).trans ((sameComponentNumber_rel _ _).1 h₂))⟩

/-- A label is among the distinct labels of a row exactly when it occurs in the row. -/
@[simp] theorem mem_numberedDistinctLabels (row : List ℕ) (label : ℕ) :
    label ∈ numberedDistinctLabels row ↔ label ∈ row := by
  constructor
  · intro seen
    exact (ListDedupMachines.dedup_sublist sameComponentNumber row).subset seen
  · intro seen
    obtain ⟨other,kept,read⟩ :=
      ListDedupMachines.dedup_coverage sameComponentNumber sameComponentNumber_equivalence row label seen
    exact (sameComponentNumber_rel label other).1 read ▸ kept

def componentBlockFold (row fuel : List ℕ) : List ℕ × List BodyEdit :=
  generatedBodyRoster (fun input : List ℕ × List ℕ => numberedNextComponentBlock input.2) ([],row,fuel)

/-- A chronological edit for each represented component of the
numbered rim. The edit counts original port occurrences. -/
def numberedComponentBlockSchedule (row : List ℕ) : List BodyEdit :=
  (componentBlockFold row (numberedDistinctLabels row)).2

/-- The component block schedule is polynomial-time computable. -/
theorem fp_numberedComponentBlockSchedule : FP L Edit.list numberedComponentBlockSchedule := by
  have selector : FP (L.prod L) Edit (fun p => numberedNextComponentBlock p.2) :=
    (fp_snd L L).comp fp_numberedNextComponentBlock
  have fold := fp_generatedBodyRoster_boundedCut L _ selector (fun context row => by
    obtain ⟨cursor,cut,noInsertion⟩ := numberedNextComponentBlock_bounds row
    exact ⟨cursor,cut.trans (by omega),by simp [noInsertion,payloadSize,BitEncoding.frames]⟩)
  let fuel := fp_numberedDistinctLabels
  let input := (fp_const L L []).pair ((fp_id L).pair fuel)
  exact (input.comp fold).comp (fp_snd L Edit.list)

/-- The same compiler reads the label next to each actual port address.
Its interval indices refer to that paired input row. -/
def numberedRimComponentSchedule (row : List (ℕ × ℕ)) : List BodyEdit :=
  numberedComponentBlockSchedule (row.map Prod.snd)

/-- Computing the rim component schedule is in polynomial time. -/
theorem fp_numberedRimComponentSchedule :
    FP (N.prod N).list Edit.list numberedRimComponentSchedule :=
  (ListMapMachines.fp_map (N.prod N) N Prod.snd (fp_snd N N)).comp fp_numberedComponentBlockSchedule

end SymPlGH

namespace PlanarHom.MultiGraph

open SymPlGH

/-- Each emitted instruction consumes the whole named block at
the printed position. The successor keeps every other original
port in order. -/
inductive NumberedComponentBlockSchedule {P J : Type*} (component : P → J) :
    List P → List BodyEdit → Prop
  | nil : NumberedComponentBlockSchedule component [] []
  | remove (front block back : List P) (label : J) (nonempty : block ≠ [])
      (same : ∀ p ∈ block, component p = label)
      (outside : ∀ p ∈ front ++ back, component p ≠ label)
      {rest : List BodyEdit} (next : NumberedComponentBlockSchedule component (front ++ back) rest) :
      NumberedComponentBlockSchedule component (front ++ block ++ back)
        ((front.length,block.length,[]) :: rest)

namespace NumberedComponentBlockSchedule

variable {P J : Type*} {component : P → J} {word : List P} {edits : List BodyEdit}

/-- Reading the computed edits in reverse gives the typed gap
insertions of the component evaluation. -/
theorem restore (T : NumberedComponentBlockSchedule component word edits) :
    ComponentBlockSchedule component word edits.length := by
  induction T with
  | nil => exact .nil
  | remove front block back label live same outside _ ih =>
    exact .insert front block back label live same outside ih

/-- Replaying the edits on any numbering of the original ports
removes exactly that port word. -/
theorem clears (T : NumberedComponentBlockSchedule component word edits) (port : P → ℕ) :
    writeBodyRosterSequence (word.map port,edits) = [] := by
  induction T with
  | nil => rfl
  | remove front block back label live same outside next ih =>
    have cut := writeBodyRoster_at_originalCut port front block back []
    simp only [List.map_nil,List.nil_append,← List.append_assoc] at cut
    change writeBodyRosterSequence (writeBodyRoster ((front ++ block ++ back).map port,
      front.length,block.length,[]),_) = _
    rw [cut]
    exact ih

end NumberedComponentBlockSchedule

namespace RimComponentsNoncrossing

variable {P J : Type*} {component : P → J} {word : List P}

end RimComponentsNoncrossing
end PlanarHom.MultiGraph
