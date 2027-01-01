module

public import SymPlGH.Problem.Rational.RationalSweptSegmentRead
public import SymPlGH.Problem.Swept.SweptCrossingRoster
public import SymPlGH.Source.Numeric.NumericRationalSweptContacts

/-!
# Print the named contacts of a supplied rational subdivision

Every chart piece has its own rational endpoints. The Cartesian scan
finds the complete original crossing roster, including the two exact
segment clocks and the orientation of each successful pair.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart

open Set Polygonal SymPlGH.Source
open scoped BigOperators

variable {A B : Type} {C : Plane ≃ₜ Plane} {old : A → Set Plane} {rim : B → Set Plane}
  (P : SweptSegmentChart C old) (Q : SweptSegmentChart C rim)

/-- An exact rational presentation of the written pieces in the same chart. -/
structure RationalRows where
  segment : P.Address → RationalSweptSegment
  distinct : ∀ a, (segment a).1 ≠ (segment a).2
  reads : ∀ a, rationalSweptLinearPiece (segment a) (distinct a) = P.segmentAt a

/-- Keep the two original names distinct even when several pieces share a trace. -/
def segmentNumber (name : A ↪ ℕ) (a : P.Address) : SweepSegmentAddress := (name a.1,a.2.val)

variable {P Q} (p : P.RationalRows) (q : Q.RationalRows)

/-- The row of named sweep segments of the subdivision, in the given order of addresses. -/
def RationalRows.numberedRow {m : ℕ} (name : A ↪ ℕ) (order : Fin m ≃ P.Address) :
    List RationalNamedSweepSegment :=
  List.ofFn (fun i => (P.segmentNumber name (order i),p.segment (order i)))

/-- An entry lies in the numbered row exactly when it is the segment number and segment of some
    address. -/
@[simp] theorem RationalRows.mem_numberedRow_iff {m : ℕ} (name : A ↪ ℕ) (order : Fin m ≃ P.Address)
    (x : RationalNamedSweepSegment) : x ∈ p.numberedRow name order ↔
      ∃ a, (P.segmentNumber name a,p.segment a) = x := by
  rw [RationalRows.numberedRow,List.mem_ofFn]
  constructor
  · rintro ⟨i,eq⟩
    exact ⟨order i,eq⟩
  · rintro ⟨a,eq⟩
    exact ⟨order.symm a,(congrArg (fun b => (P.segmentNumber name b,p.segment b))
      (order.apply_symm_apply a)).trans eq⟩

variable {m n : ℕ} (oldName : A ↪ ℕ) (rimName : B ↪ ℕ)
  (oldOrder : Fin m ≃ P.Address) (rimOrder : Fin n ≃ Q.Address)

variable [Fintype A] [Fintype B]

end PlanarHom.MultiGraph.SweptSegmentChart
