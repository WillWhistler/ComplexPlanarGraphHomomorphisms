module

public import SymPlGH.Statement.ScalarLedgerPrograms
public import SymPlGH.Complexity.Structured.FixedProgramTable
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Coherent probe coordinates from bounded port data

The table at a port contains the cap coefficient and the chosen
representative coordinate together. The strip and child contribute
their scale ledgers. An absent child or a zero coefficient writes zero.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH UnitEquation Complexity Complexity.Structured
open scoped Classical

noncomputable section

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k b s m : ℕ}

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k

/-- The input of the probe coordinate program: a scalar ledger and, for each of the `b` ports, an
    optional probe index with its ledger. -/
abbrev ProbeCoordinateInput (G : Type) [CommGroup G] (k b s : ℕ) :=
  ScalarLedger G k × (Fin b → Option (Fin s) × ScalarLedger G k)

/-- The bit encoding of `ProbeCoordinateInput G k b s`. -/
abbrev probeCoordinateInputBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)]
    (k b s : ℕ) : BitEncoding (ProbeCoordinateInput G k b s) :=
  prodBitEncoding (scalarLedgerBits G k) (finitePiBitEncoding fun _ : Fin b =>
    prodBitEncoding (optionBitEncoding (finBitEncoding s)) (scalarLedgerBits G k))

def probeCoordinateProgram (owner : Fin b) (coefficient : Fin s → Option E) :
    Program (ProbeCoordinateInput G k b s) (Option E)
      (probeCoordinateInputBits G k b s) (optionBitEncoding L) := by
  let label := optionBitEncoding (finBitEncoding s)
  let entry := prodBitEncoding label L
  let children := finitePiBitEncoding fun _ : Fin b => entry
  let input := probeCoordinateInputBits G k b s
  let strip := projectFirst L children
  let child := (finitePiGet (fun _ => entry) owner).comp (projectSecond L children)
  let selected := (projectFirst label L).comp child
  let base := (projectSecond label L).comp child
  let staticFactor := (ofFiniteDomain label (optionBitEncoding L)
    (fun a : Option (Fin s) => a.bind coefficient)).comp selected
  let factor := (optionGetD L 1).comp staticFactor
  let scales := multiplyLedgerProgram.comp (strip.fanout base)
  let value := multiplyLedgerProgram.comp (factor.fanout scales)
  exact (selectByBool (optionBitEncoding L)).comp
    (((optionIsSome L).comp staticFactor).fanout
      (((optionSome L).comp value).fanout (constant input (optionBitEncoding L) none)))

@[simp] theorem probeCoordinateProgram_run (owner : Fin b)
    (coefficient : Fin s → Option E) (data : ProbeCoordinateInput G k b s) :
    (probeCoordinateProgram owner coefficient).run data =
      ((data.2 owner).1.bind coefficient).map (fun c => c * (data.1 * (data.2 owner).2)) := by
  rcases data with ⟨strip, children⟩
  simp only [probeCoordinateProgram, Program.comp_run, Program.fanout_run, selectByBool_run,
    projectFirst_run, projectSecond_run, finitePiGet_run, ofFiniteDomain_run,
    multiplyLedgerProgram_run, optionGetD_run, optionIsSome_run, optionSome_run, constant_run]
  cases (children owner).1.bind coefficient <;> rfl

/-- Assemble the whole row using the same strip scale at every
coordinate and the scale of that coordinate's original child column. -/
def probeCoordinatesProgram (owner : Fin m → Fin b) (coefficient : Fin m → Fin s → Option E) :
    Program (ProbeCoordinateInput G k b s) (Fin m → Option E)
      (probeCoordinateInputBits G k b s) (finitePiBitEncoding fun _ => optionBitEncoding L) :=
  tableFixedPrograms (probeCoordinateInputBits G k b s) (optionBitEncoding L)
    fun i => probeCoordinateProgram (owner i) (coefficient i)

/-- Running `probeCoordinatesProgram` on `data i` returns `((data.2 (owner i)).1.bind (coefficient
    i)).map (fun c => c * (data.1 * (data.2 (owner i)).2))`. -/
@[simp] theorem probeCoordinatesProgram_run (owner : Fin m → Fin b)
    (coefficient : Fin m → Fin s → Option E) (data : ProbeCoordinateInput G k b s)
    (i : Fin m) :
    (probeCoordinatesProgram owner coefficient).run data i =
      ((data.2 (owner i)).1.bind (coefficient i)).map
        (fun c => c * (data.1 * (data.2 (owner i)).2)) := by
  simp [probeCoordinatesProgram]

omit [Fintype (CommGroup.torsion G)] in
/-- Absent entries encode the zero field value. -/
def probeCoordinateValue {F : Type} [Field F] (evaluate : E →* Fˣ) (u : Option E) : F :=
  u.elim 0 fun entry => (evaluate entry : F)

end
end SymPlGH.TwoSorted
