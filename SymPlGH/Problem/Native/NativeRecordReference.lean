module

public import SymPlGH.Problem.NormalizedRecordClosedFamily
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Select the original normalization ledger from the support frame

The first witness in a nonempty frame is a supported assignment.
Its intact entry ledger supplies the reference. The empty frame
uses an arbitrary unit ledger and has an identically zero record.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen PlanarCounting.Statement

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {d k : ℕ} {Context : Type}
variable (bits : BitEncoding Context)

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "R" => listBitEncoding (finBitEncoding d)
variable (witness : Program Context (List Unit × List (List (Fin d))) bits (physicalTypeSearchSourceEncoding d))
variable (entry : Program (RecordEntryQuery Context d) (Option (ScalarLedger G k))
  (recordEntryQueryBits bits) (optionBitEncoding (scalarLedgerBits G k)))

/-- The polynomial-time program sending `x` to `(witness.run x).2[0]?.getD []`. -/
def nativeRecordReferenceAssignment : Program Context (List (Fin d)) bits R :=
  let rows := (projectSecond (listBitEncoding unitBitEncoding) (listBitEncoding R)).comp witness
  (selectFramedListGetD R []).comp ((constant bits natBitEncoding 0).fanout rows)

/-- The reference assignment is the first assignment of the witness, or empty. -/
@[simp] theorem nativeRecordReferenceAssignment_run (x : Context) :
    (nativeRecordReferenceAssignment bits witness).run x = (witness.run x).2[0]?.getD [] := by
  simp [nativeRecordReferenceAssignment]

/-- The polynomial-time program sending `x` to `(entry.run (x,(nativeRecordReferenceAssignment bits
    witness).run x)).getD 1`. -/
def nativeRecordReferenceLedger : Program Context E bits L :=
  let query := (Program.identity bits).fanout (nativeRecordReferenceAssignment bits witness)
  (optionGetD L 1).comp (entry.comp query)

/-- The reference ledger is the entry at the reference assignment, or one. -/
@[simp] theorem nativeRecordReferenceLedger_run (x : Context) :
    (nativeRecordReferenceLedger bits witness entry).run x =
      (entry.run (x,(nativeRecordReferenceAssignment bits witness).run x)).getD 1 := by
  simp [nativeRecordReferenceLedger]

private theorem listOfFn_get_cast {n : ℕ} (a : List (Fin d)) (h : a.length = n) :
    List.ofFn (fun i : Fin n => a.get (Fin.cast h.symm i)) = a := by
  cases h
  simpa only [Fin.cast_eq_self] using List.ofFn_get a

/-- The recorded reference is a genuine nonzero entry whenever
any assignment has a nonzero value. -/
theorem nativeRecordReferenceLedger_exact_of_live {F : Type} [Field F]
    (evaluate : E →* Fˣ) (value : Context → List (Fin d) → F) (arity : Context → ℕ)
    (entryRead : ∀ x a, probeCoordinateValue evaluate (entry.run (x,a)) = value x a)
    (offArity : ∀ x a, a.length ≠ arity x → value x a = 0)
    (witnessArity : ∀ x, (witness.run x).1.length = arity x)
    (witnessRows : ∀ x, ∀ a ∈ (witness.run x).2, a.length = (witness.run x).1.length)
    (witnessFrame : ∀ x, MalTsevFrame
      (fun a : Fin (witness.run x).1.length → Fin d => value x (List.ofFn a) ≠ 0)
      (fun a => List.ofFn a ∈ (witness.run x).2))
    (x : Context) (a : List (Fin d)) (live : value x a ≠ 0) :
    (evaluate ((nativeRecordReferenceLedger bits witness entry).run x) : F) =
      value x ((nativeRecordReferenceAssignment bits witness).run x) := by
  have arityA : a.length = (witness.run x).1.length := by
    rw [witnessArity]
    by_contra wrong
    exact live (offArity x a wrong)
  obtain ⟨w,hw⟩ := (witnessFrame x).nonempty_of_nonempty
    (fun i => a.get (Fin.cast arityA.symm i)) (by
      rwa [listOfFn_get_cast])
  obtain ⟨b,front⟩ : ∃ b, (witness.run x).2[0]? = some b := by
    cases rows : (witness.run x).2 with
    | nil =>
      change List.ofFn w ∈ (witness.run x).2 at hw
      rw [rows] at hw
      exact (List.not_mem_nil hw).elim
    | cons b tail => exact ⟨b,rfl⟩
  have chosen : (nativeRecordReferenceAssignment bits witness).run x = b := by
    simp [front]
  have bMem : b ∈ (witness.run x).2 := List.mem_of_getElem? front
  let bTuple (i : Fin (witness.run x).1.length) :=
    b.get (Fin.cast (witnessRows x b bMem).symm i)
  have bRead : List.ofFn bTuple = b := listOfFn_get_cast b (witnessRows x b bMem)
  have liveB := (witnessFrame x).subset bTuple (by rwa [bRead])
  change value x (List.ofFn bTuple) ≠ 0 at liveB
  rw [bRead] at liveB
  rw [nativeRecordReferenceLedger_run,chosen]
  have read := entryRead x b
  cases h : entry.run (x,b) with
  | none =>
    rw [h] at read
    change 0 = value x b at read
    exact (liveB read.symm).elim
  | some u =>
    rw [h] at read
    exact read

end SymPlGH.TwoSorted
