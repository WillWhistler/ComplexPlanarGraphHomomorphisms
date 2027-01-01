module

public import SymPlGH.Source.Map.MapRimSide
public import SymPlGH.Source.CyclicPortShift
public import SymPlGH.Source.FinRotateFirstReturn

/-!
# Side of the gap immediately preceding a rim port

The two rim arms at a vertex cut its cyclic port order into two sectors.
Each gap belongs to one sector. Crossing a port changes sectors exactly
at the two rim arms, including in a row of length two.
-/

@[expose] public section

namespace SymPlGH.Source

/-- The gap just before `port` lies on the forward interval from `first`
to `last`, with the gap ending at `last` included. -/
def rimSectorBefore {n : ℕ} (first last port : Fin n) : Bool :=
  letI : Decidable (CyclicPortBetween first last port) := by unfold CyclicPortBetween; infer_instance
  decide (CyclicPortBetween first last port ∨ port = last)

/-- The sector before the first rim port is on the false side. -/
@[simp] theorem rimSectorBefore_first {n : ℕ} {first last : Fin n} (distinct : first ≠ last) :
    rimSectorBefore first last first = false := by
  simp [rimSectorBefore, CyclicPortBetween, distinct]
  exact le_of_lt

/-- The sector before the last rim port is on the true side. -/
@[simp] theorem rimSectorBefore_last {n : ℕ} (first last : Fin n) :
    rimSectorBefore first last last = true := by
  simp [rimSectorBefore]

namespace MapCode

variable {code : MapCode} {rim inside : Fin code.dartCount → Bool}

end MapCode
end SymPlGH.Source
