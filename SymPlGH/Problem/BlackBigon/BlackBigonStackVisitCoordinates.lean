module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackBounds
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackValue
public import SymPlGH.Problem.ArchivedHostStripPackets

/-!
# The occupied coordinates at the numbered stack visits

One stack assignment determines the colour passed from each layer
to the next. Each visit keeps its original typed source, both interior
coordinates and its two numbered aliases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.ProjectedHostCornerContext

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}
  (directory : ℕ → NativeArchivedHostStrip words ports sources one)

/-- The occupied coordinates of a stack visit. -/
structure BlackCornerOccupiedVisit where
  address : ℕ
  firstAlias : ℕ
  lower : (directory address).Carrier
  upper : (directory address).Carrier
  before : I
  after : I

/-- The numbered address of a visit. -/
abbrev BlackCornerOccupiedVisit.numbered (visit : BlackCornerOccupiedVisit directory) : ℕ × ℕ :=
  (visit.address,visit.firstAlias)

/-- The coefficient of a visit on a side. -/
abbrev BlackCornerOccupiedVisit.coefficient (side : Bool) (visit : BlackCornerOccupiedVisit directory) : ℂ :=
  (directory visit.address).reverseCopyBlock side visit.before visit.after visit.lower visit.upper

/-- The typed visits are only a proof interpretation of the
printed addresses. They are not enumerated by the tape writer. -/
def cornerStackOccupiedVisits (first : ℕ) (original : I) :
    (context : ProjectedHostCornerContext) → CornerStackChoice directory context →
        List (BlackCornerOccupiedVisit directory)
  | .hole _, _ => []
  | .strip address _ child, chosen =>
    let fresh := first+2*(child.splitCornerStack first).visits.length
    cornerStackOccupiedVisits first original child chosen.1 ++
      [⟨address,fresh,chosen.2.1,chosen.2.2.1,cornerStackColour directory original child chosen.1,chosen.2.2.2⟩]
  | .leftFactor _ child _, chosen | .rightFactor _ _ child,
      chosen => cornerStackOccupiedVisits first original child chosen

omit [Nonempty I] in
/-- The occupied stack visits carry their visit numbers. -/
theorem cornerStackOccupiedVisits_numbered (first : ℕ) (original : I) (context : ProjectedHostCornerContext)
    (chosen : CornerStackChoice directory context) :
    (cornerStackOccupiedVisits directory first original context chosen).map
        (BlackCornerOccupiedVisit.numbered directory) =
      (context.splitCornerStack first).visits := by
  induction context with
  | hole => rfl
  | strip address hints child ih =>
    simp only [cornerStackOccupiedVisits,List.map_append,ih,splitCornerStack,List.map_cons,List.map_nil,
      BlackCornerOccupiedVisit.numbered]
  | leftFactor hints child right ih | rightFactor hints left child ih => exact ih chosen

omit [Nonempty I] in
/-- Both printed aliases retain their old physical strip with the
chosen endpoint in the corresponding output or input position. -/
theorem cornerStackOccupiedVisits_atAliases (first : ℕ) (original : I) (context : ProjectedHostCornerContext)
    (chosen : CornerStackChoice directory context) (visit : BlackCornerOccupiedVisit directory)
    (appears : visit ∈ cornerStackOccupiedVisits directory first original context chosen) :
    let source := directory visit.address
    let next := cornerStackDirectory directory first context chosen
    next visit.firstAlias = source.withEnds source.target visit.lower ∧
      next (visit.firstAlias+1) = source.withEnds visit.upper source.source := by
  induction context with
  | hole => cases appears
  | strip address hints child ih =>
    let next := cornerStackDirectory directory first (.strip address hints child) chosen
    let old := cornerStackDirectory directory first child chosen.1
    let cut := (child.splitCornerStack first).visits
    let own := first+2*cut.length
    change visit ∈ (cornerStackOccupiedVisits directory first original child chosen.1) ++ [_] at appears
    rcases List.mem_append.mp appears with earlier | last
    · have visitAt := List.mem_map_of_mem (f := BlackCornerOccupiedVisit.numbered directory) earlier
      rw [cornerStackOccupiedVisits_numbered] at visitAt
      obtain ⟨j, same⟩ := List.mem_iff_get.mp visitAt
      have before : visit.firstAlias+1 < own := by
        have numbered := child.splitCornerStack_numbered first j
        rw [same] at numbered
        have range := j.isLt
        change j.val < cut.length at range
        change visit.firstAlias = first+2*j.val at numbered
        dsimp only [own]
        omega
      have keeps (i : ℕ) (less : i < own) : next i = old i := by
        change (if i = own then _ else if i = own+1 then _ else _) = _
        rw [ite_eq_right (Nat.ne_of_lt less),ite_eq_right (by omega : i ≠ own+1)]
      change next visit.firstAlias = _ ∧ next (visit.firstAlias+1) = _
      rw [keeps _ (by omega),keeps _ before]
      exact ih chosen.1 earlier
    · have same := List.mem_singleton.mp last
      subst visit
      exact cornerStackDirectory_newVisits directory first address hints child chosen
  | leftFactor hints child right ih | rightFactor hints left child ih => exact ih chosen appears

variable (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

end SymPlGH.Record.ProjectedHostCornerContext
