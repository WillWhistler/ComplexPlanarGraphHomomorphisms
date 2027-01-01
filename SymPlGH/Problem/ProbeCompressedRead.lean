module

public import SymPlGH.Problem.ProbeCoordinateProgram
public import SymPlGH.Statement.FieldLedgerEquality
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListSelect
/-!
# Read the coherent row in the fixed line bank

For comparison the phase is read as a fixed field constant. The
original compressed phase and exponents at the selected pivot
are available to later record nodes.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Statement UnitEquation Complexity Complexity.Structured
open scoped Classical NumberField

noncomputable section

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {d k m n : ℕ}
variable (P : Presentation d)

local notation "T" => CommGroup.torsion G
local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k

/-- Put the finite phase in ordinary coordinates, preserving every
binary exponent. An absent ledger becomes the zero field factor. -/
def probeLedgerAsFieldProgram (evaluate : E →* P.Kˣ) :
    Program (Option E) (FieldLedgerValue P k) (optionBitEncoding L) (P.fieldLedgerValueBits k) := by
  let phase := finiteTypeBitEncoding T
  let free := integerVectorEncoding k
  let input := optionBitEncoding L
  let payload := optionGetD L (1 : E)
  let readPhase := (ofFiniteDomain phase P.bitEncoding
    (fun a : T => (evaluate (a,1) : P.K))).comp ((projectFirst phase free).comp payload)
  let readFree := (projectSecond phase free).comp payload
  let present := readFree.fanout readPhase
  let absent := constant input (P.fieldLedgerValueBits k) (0,0)
  exact (selectByBool (P.fieldLedgerValueBits k)).comp ((optionIsSome L).fanout (present.fanout absent))

/-- Reading the phase separately preserves the represented value. -/
theorem probeLedgerAsFieldProgram_exact (evaluate : E →* P.Kˣ) (u : Option E) :
    FieldLedgerValue.denote P (fun i => evaluate (ledgerUnitGenerator i))
      ((probeLedgerAsFieldProgram P evaluate).run u) = probeCoordinateValue evaluate u := by
  cases u with
  | none => simp [probeLedgerAsFieldProgram, FieldLedgerValue.denote, probeCoordinateValue]
  | some u =>
    let eval := (Units.coeHom P.K).comp evaluate
    change eval (u.1,1) * (∏ i, eval (ledgerUnitGenerator i) ^ u.2.toAdd i) = eval u
    simpa only [map_mul, map_prod, map_zpow] using congrArg eval (ledgerGenerator_product u)

omit [Fintype ↥T] in
/-- Independence of the free generator columns follows from the
faithfulness of their exact embedding into the finite-place unit group. -/
theorem ledgerFieldGenerators_independent [NumberField P.K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 P.K)))
    (embedding : E →* S.unit P.K) (faithful : Function.Injective embedding)
    (v : Fin k → ℤ)
    (torsion : IsOfFinOrder (((∏ i, embedding (ledgerUnitGenerator i) ^ v i : S.unit P.K).val) : P.K)) :
    v = 0 := by
  let u : E := (1, Multiplicative.ofAdd v)
  have decomposition : (∏ i, (ledgerUnitGenerator i : E) ^ v i) = u := by
    have fact := ledgerGenerator_product u
    change (1 : E) * (∏ i, (ledgerUnitGenerator i : E) ^ v i) = u at fact
    simpa only [one_mul] using fact
  have order : IsOfFinOrder u := by
    apply faithful.isOfFinOrder_iff.mp
    apply (fieldUnitSubgroup_finiteOrder_iff P.K _ _).mp
    rw [← decomposition, map_prod]
    simpa only [map_zpow] using torsion
  have right := (MonoidHom.snd T (Multiplicative (Fin k → ℤ))).isOfFinOrder order
  exact (isOfFinOrder_iff_eq_one _).mp right

end
end SymPlGH.TwoSorted
