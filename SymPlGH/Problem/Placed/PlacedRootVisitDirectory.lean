module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyBoundaryContour
public import SymPlGH.Problem.Live.LiveRootBank
public import SymPlGH.Problem.Measured.MeasuredCopyContour

/-!
# Read the printed root visits on a measured placement
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.TwoSorted NativeSeamPlacement
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W : Type} {Port : S → Type} (A : NativeSeamPlacement R Port W) [Finite W]

/-- The program keeps the decoder visits and the printed black flags of this row. -/
abbrev physicalVisitsAtRoot (roots : RootRoster) (black : List ℕ) (i : Fin roots.length) :
    List PhysicalRootPort :=
  physicalVisitsOfRootContourProgram.run (black,roots.get i)

/-- A visit's printed rank chooses one actual cut socket of the paid COPY.
The orientation and packing refer to this same ordered boundary. -/
structure PlacedRootVisitRow (visits : List PhysicalRootPort) where
  side : Bool
  arms : ℕ
  boundary : A.MeasuredCopyBoundary side arms
  rank : Fin visits.length ≃ Option (Fin arms)
  positive : Bool
  packed : boundary.inventory.PackedNeutralOrderedContour positive
    (List.ofFn (boundary.name ∘ rank))

namespace PlacedRootVisitRow

variable {A} {visits : List PhysicalRootPort} (row : PlacedRootVisitRow A visits)

/-- The complete cut socket equivalence follows the printed visit order. -/
def sockets : Fin visits.length ≃ A.CutSocket (row.boundary.inventory.region : Set S) :=
  row.rank.trans row.boundary.order

/-- The boundary name of the `j`-th root visit. -/
def name (j : Fin visits.length) : W × Bool :=
  row.boundary.name (row.rank j)

/-- The socket of each root visit is at its name. -/
theorem at_name (j : Fin visits.length) :
    ((row.sockets j).val.1.val,(row.sockets j).val.2) = row.name j :=
  row.boundary.at_name _

/-- Each root visit name is on the row's side. -/
theorem shore (j : Fin visits.length) : A.shore (row.name j).1 = row.side :=
  row.boundary.shore _

/-- The old physical end chart remains the same when the printed list is
identified with an equal list. -/
def reindex {written : List PhysicalRootPort} (same : visits = written) :
    PlacedRootVisitRow A written :=
  same ▸ row

/-- Each root visit is owned by the row's boundary. -/
theorem owns (j : Fin visits.length) :
    (A.ends.symm (row.name j)).1 ∈ row.boundary.inventory.region :=
  (row.at_name j) ▸ (cutSocket_isCutEnd (row.sockets j)).1

end PlacedRootVisitRow

/-- One physical chart for each row of the existing live root roster. -/
structure PlacedRootVisitDirectory (roots : RootRoster) (black : List ℕ) where
  row : ∀ i : Fin roots.length, PlacedRootVisitRow A (physicalVisitsAtRoot roots black i)

namespace PlacedRootVisitDirectory

variable {A} {roots : RootRoster} {black : List ℕ}

/-- A name in the old root writer determines its row and its exact visit rank. -/
structure Address (slot : DecoratedRootSlot) where
  root : Fin roots.length
  visit : Fin (physicalVisitsAtRoot roots black root).length
  atSlot : (physicalVisitsAtRoot roots black root).get visit = slot

variable {slot : DecoratedRootSlot}

private theorem Address.on_row (p : Address (roots := roots) (black := black) slot) :
    slot ∈ roots.get p.root := by
  have on := p.atSlot ▸ List.get_mem (physicalVisitsAtRoot roots black p.root) p.visit
  rw [physicalVisitsAtRoot,physicalVisitsOfRootContourProgram_exact] at on
  exact List.mem_of_mem_filter on

/-- The global numeric slot census determines the physical row and visit
with no independent choice of another occurrence. -/
theorem Address.unique (p r : Address (roots := roots) (black := black) slot)
    (distinct : roots.flatten.Nodup) : p = r := by
  obtain ⟨within,between⟩ := List.nodup_flatten.mp distinct
  have separates := List.pairwise_iff_getElem.mp between
  have same : p.root = r.root := by
    apply Fin.ext
    rcases lt_trichotomy p.root.val r.root.val with before | yes | after
    · exact (separates _ _ p.root.isLt r.root.isLt before p.on_row r.on_row).elim
    · exact yes
    · exact (separates _ _ r.root.isLt p.root.isLt after r.on_row p.on_row).elim
  cases p with
  | mk i j own =>
    cases r with
    | mk i' j' other =>
      change i = i' at same
      subst i'
      have noRepeats : (physicalVisitsAtRoot roots black i).Nodup := by
        rw [physicalVisitsAtRoot,physicalVisitsOfRootContourProgram_exact]
        exact (within _ (List.get_mem roots i)).filter _
      have eq : j = j' := Fin.ext ((List.Nodup.getElem_inj_iff noRepeats).mp (own.trans other.symm))
      subst j'
      rfl

variable (directory : PlacedRootVisitDirectory A roots black)

/-- The cut socket at which a root visit address ends. -/
def endpoint (p : Address (roots := roots) (black := black) slot) :
    A.CutSocket ((directory.row p.root).boundary.inventory.region : Set S) :=
  (directory.row p.root).sockets p.visit

end PlacedRootVisitDirectory
end SymPlGH.Record
