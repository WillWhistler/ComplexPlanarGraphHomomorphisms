module

public import SymPlGH.Problem.Native.NativeRecordReference
public import SymPlGH.Problem.NormalizedRecordOutput

/-!
# Compile the corrected native record sum to a scalar ledger

Choose the first supported assignment, sum the normalized rows and
combine the correction with the reference ledger. Free powers are
kept compressed for the caller's answer bound.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Statement PlanarCounting.Statement
open scoped NumberField BigOperators

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {d k : ℕ} {Context : Type}
variable (F : ExactFieldPresentation) (bits : BitEncoding Context)

local notation "P" => F.toMatrixValuePresentation d
local notation "K" => SymPlGH.Statement.Presentation.K (F.toMatrixValuePresentation d)
local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k

/-- Pair the computed normalized sum with the original factors.
This endpoint supplies the same compressed value at a graph output
or at either closed norm query. -/
theorem exists_compressedNativeRecordSumProgram [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (embedding : E →* S.unit K) (faithful : Function.Injective embedding)
    (arity : Context → ℕ) (family : ClosedRecordFamily P)
    (finite : ∀ n, (projectiveRay K '' family.functions n).Finite)
    (fallback : Fin d) (defaultContext : Context)
    (operation : Fin d → Fin d → Fin d → Fin d) (malTsev : IsMalTsev operation)
    (support : ∀ n f, f ∈ family.functions n → PreservesRelation operation (fun a => f a ≠ 0))
    (pairs : ∀ n f, f ∈ family.functions (n+1) →
      PreservesRelation operation (SymPlGH.Problem.NonplanarNonzeroRowRayRelation P f))
    (entry : Program (RecordEntryQuery Context d) (Option E) (recordEntryQueryBits bits) (optionBitEncoding L))
    (witness : Program Context (List Unit × List (List (Fin d))) bits (physicalTypeSearchSourceEncoding d))
    (value : Context → List (Fin d) → K)
    (entryRead : ∀ x a, probeCoordinateValue ((S.unit K).subtype.comp embedding) (entry.run (x,a)) = value x a)
    (member : ∀ x, (fun a : Fin (arity x) → Fin d => value x (List.ofFn a)) ∈ family.functions (arity x))
    (offArity : ∀ x a, a.length ≠ arity x → value x a = 0)
    (witnessArity : ∀ x, (witness.run x).1.length = arity x)
    (witnessRows : ∀ x, ∀ a ∈ (witness.run x).2, a.length = (witness.run x).1.length)
    (witnessFrame : ∀ x, MalTsevFrame
      (fun a : Fin (witness.run x).1.length → Fin d => value x (List.ofFn a) ≠ 0)
      (fun a => List.ofFn a ∈ (witness.run x).2))
    (correction : Program Context E bits L)
    : ∃ ledger : Program Context (FieldLedgerValue P k) bits ((P).fieldLedgerValueBits k),
      ∀ x, FieldLedgerValue.denote P (fun j => (embedding (ledgerUnitGenerator j)).val) (ledger.run x) =
        ((embedding (correction.run x)).val : K) *
          (∑ a : Fin (arity x) → Fin d, value x (List.ofFn a)) := by
  let evaluate := (S.unit K).subtype.comp embedding
  let base := nativeRecordReferenceLedger bits witness entry
  let reference := (nativeRecordReferenceAssignment bits witness).run
  let combined := multiplyLedgerProgram.comp (correction.fanout base)
  have injective : Function.Injective evaluate := Subtype.val_injective.comp faithful
  have baseRead (x : Context) (a : List (Fin d)) (live : value x a ≠ 0) :
      (evaluate (base.run x) : K) = value x (reference x) :=
    nativeRecordReferenceLedger_exact_of_live bits witness entry evaluate value arity entryRead
      offArity witnessArity witnessRows witnessFrame x a live
  obtain ⟨sum,readSum⟩ := exists_normalizedRecordSumProgram_of_closedFamily F bits evaluate injective
    base entry arity family finite fallback defaultContext operation malTsev support pairs witness value reference
    baseRead entryRead member offArity witnessArity witnessRows witnessFrame
  let normalized : Program Context K bits (P).bitEncoding := sum
  let scalar := constant bits (P).bitEncoding 1
  let ledger := scaledRecordLedgerProgram P bits evaluate combined scalar normalized
  refine ⟨ledger,fun x => ?_⟩
  change FieldLedgerValue.denote P (fun j => evaluate (ledgerUnitGenerator j)) (ledger.run x) = _
  have ledgerRead : FieldLedgerValue.denote P (fun j => evaluate (ledgerUnitGenerator j)) (ledger.run x) =
    scalar.run x * (normalized.run x * (evaluate (combined.run x) : K)) :=
      scaledRecordLedgerProgram_exact P bits evaluate combined scalar normalized x
  have sumRead : normalized.run x = (∑ a : Fin (arity x) → Fin d, value x (List.ofFn a)) /
    (evaluate (base.run x) : K) := readSum x
  rw [ledgerRead,show scalar.run x = 1 from rfl,one_mul,sumRead]
  have factor : (evaluate (combined.run x) : K) = (evaluate (correction.run x) : K) * (evaluate (base.run x) : K) := by
    simp [combined,map_mul]
  rw [factor]
  let total : K := ∑ a : Fin (arity x) → Fin d, value x (List.ofFn a)
  let c := evaluate (correction.run x)
  let b := evaluate (base.run x)
  change total / (b : K) * ((c : K) * (b : K)) = (c : K) * total
  rw [mul_left_comm,div_mul_cancel₀ _ b.ne_zero]

end SymPlGH.TwoSorted
