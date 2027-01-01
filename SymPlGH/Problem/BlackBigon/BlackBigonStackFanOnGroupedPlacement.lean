module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOnGrouped
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanRegistration

/-!
# Install the same numbered fan on the grouped tape

The typed flow reads the registry that created its seam. Extending
that registry and its word tape keeps the source and both aliases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.PlacedCopyFanVisit

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}

attribute [local irreducible] blackBigonOneStripFanProgram

/-- Rebase the occupied visit through a literal word extension and
an append-only registry edit, without changing its source or flow. -/
def extend {physical : List DecoratedRootSlot} {command : BlackBigonStackFanCommand} {registry : List ℕ}
    {directory : ℕ → NativeArchivedHostStrip words ports sources one}
    (visit : PlacedCopyFanVisit physical registry directory command)
    (extended : WordDag.Extension words) (after : List ℕ)
    (placed : ℕ → NativeArchivedHostStrip extended.dag ports sources one)
    (kept : registry <+: after)
    (reads : ∀ i < registry.length, placed i = (directory i).extendWordTable extended) :
    PlacedCopyFanVisit physical after placed command := by
  let i := command.1.2.1
  let j := command.1.2.2
  have moved (strip : NativeArchivedHostStrip extended.dag ports sources one)
      (same : strip = (directory i).extendWordTable extended) :
      Σ' u v : strip.Carrier,
        { flow : Fin (physical.length+1) → strip.Carrier //
          placed j = strip.withEnds strip.target u ∧ placed (j+1) = strip.withEnds v strip.source ∧
          flow 0 = v ∧ flow (Fin.last physical.length) = u } := by
    subst strip
    refine ⟨visit.lower,visit.upper,visit.flow,?_,?_,visit.starts,visit.ends⟩
    · exact (reads j (Nat.lt_of_succ_lt visit.lastFits)).trans
        (congrArg (fun pkt => pkt.extendWordTable extended) visit.firstAlias)
    · exact (reads (j+1) visit.lastFits).trans (congrArg (fun pkt => pkt.extendWordTable extended) visit.lastAlias)
  let cuts := moved (placed i) (reads i visit.sourceFits)
  exact ⟨visit.sourceFits.trans_le kept.length_le,visit.lastFits.trans_le kept.length_le,
    cuts.1,cuts.2.1,cuts.2.2.property.1,cuts.2.2.property.2.1,cuts.2.2.val,
    cuts.2.2.property.2.2.1,cuts.2.2.property.2.2.2,visit.distinct⟩

/-- The original occupied context supplies the cut coordinates and
registered addresses for its corresponding compiled command. -/
theorem ofOccupiedVisit (physical : List DecoratedRootSlot) (mark : LiveHostProjectorMark) (orders : List Bool)
    (directory : ℕ → NativeArchivedHostStrip words ports sources one)
    (registry : List ℕ) (context : ProjectedHostCornerContext) (old : I)
    (chosen : CornerStackChoice directory context) (fits : (context.atMark mark).StripsBelow registry.length)
    (registered : ∀ i < registry.length, registry[i]? = some (directory i).wordAddress.val)
    (visit : BlackCornerOccupiedVisit directory)
    (belongs : visit ∈ cornerStackOccupiedVisits directory registry.length old context chosen)
    (flow : Fin (physical.length+1) →
      (directory visit.address).Carrier)
    (starts : flow 0 = visit.upper) (ends : flow (Fin.last _) = visit.lower)
    (distinct : physical.Nodup) :
    ∃ read : PlacedCopyFanVisit physical (context.cornerStackRegistry registry)
      (cornerStackDirectory directory registry.length context chosen) ((mark,visit.numbered directory),orders),
        HEq read.flow flow := by
  let placed := cornerStackDirectory directory registry.length context chosen
  obtain ⟨originalFits,aliasFits,_,same,_⟩ :=
    cornerStackOccupiedVisit_registered directory mark registry context old chosen fits registered visit belongs
  obtain ⟨first,last⟩ := cornerStackOccupiedVisits_atAliases directory registry.length old context chosen visit belongs
  have onSource (strip : NativeArchivedHostStrip words ports sources one) (read : strip = directory visit.address) :
      ∃ (u v : strip.Carrier) (path : Fin (physical.length+1) → strip.Carrier),
          placed visit.firstAlias = strip.withEnds strip.target u ∧ placed (visit.firstAlias+1) =
              strip.withEnds v strip.source ∧
          path 0 = v ∧ path (Fin.last physical.length) = u ∧ HEq path flow := by
    subst strip
    exact ⟨visit.lower,visit.upper,flow,first,last,starts,ends,HEq.rfl⟩
  obtain ⟨u,v,path,writtenFirst,writtenLast,atStart,atEnd,exactFlow⟩ := onSource (placed visit.address) same
  exact ⟨⟨originalFits,aliasFits,u,v,writtenFirst,writtenLast,path,atStart,atEnd,distinct⟩,exactFlow⟩

end SymPlGH.Record.PlacedCopyFanVisit

namespace SymPlGH.Record.BlackBigonFanPlacedVisit

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}

/-- Extend a placed fan by one visit. -/
abbrev extend {clock : CopyFanClock} {command : BlackBigonStackFanCommand} {registry : List ℕ}
    {directory : ℕ → NativeArchivedHostStrip words ports sources one}
    (visit : BlackBigonFanPlacedVisit clock registry directory command)
    (extended : WordDag.Extension words) (after : List ℕ)
    (placed : ℕ → NativeArchivedHostStrip extended.dag ports sources one)
    (kept : registry <+: after)
    (reads : ∀ i < registry.length, placed i = (directory i).extendWordTable extended) :
    BlackBigonFanPlacedVisit clock after placed command :=
  PlacedCopyFanVisit.extend visit extended after placed kept reads

/-- Interpret the original black-bigon command on its measured fan. -/
theorem ofOccupiedVisit (clock : CopyFanClock) (mark : LiveHostProjectorMark) (orders : List Bool)
    (directory : ℕ → NativeArchivedHostStrip words ports sources one)
    (registry : List ℕ) (context : ProjectedHostCornerContext) (old : I)
    (chosen : CornerStackChoice directory context) (fits : (context.atMark mark).StripsBelow registry.length)
    (registered : ∀ i < registry.length, registry[i]? = some (directory i).wordAddress.val)
    (visit : BlackCornerOccupiedVisit directory)
    (belongs : visit ∈ cornerStackOccupiedVisits directory registry.length old context chosen)
    (flow : Fin ((blackBigonOneStripFanProgram.run ((mark,clock.2.1),clock.1,clock.2.2)).length+1) →
      (directory visit.address).Carrier)
    (starts : flow 0 = visit.upper) (ends : flow (Fin.last _) = visit.lower)
    (distinct : (blackBigonOneStripFanProgram.run ((mark,clock.2.1),clock.1,clock.2.2)).Nodup) :
    ∃ read : BlackBigonFanPlacedVisit clock (context.cornerStackRegistry registry)
      (cornerStackDirectory directory registry.length context chosen) ((mark,visit.numbered directory),orders),
        HEq read.flow flow :=
  PlacedCopyFanVisit.ofOccupiedVisit _ mark orders directory registry context old chosen fits registered visit
    belongs flow starts ends distinct

end SymPlGH.Record.BlackBigonFanPlacedVisit
