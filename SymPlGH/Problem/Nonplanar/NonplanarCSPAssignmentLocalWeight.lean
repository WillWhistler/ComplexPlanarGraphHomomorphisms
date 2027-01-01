module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPAssignmentLocalColours
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Fixed-language local weight lookup for CSP assignments

For each fixed language label, the program stores every finite-domain
local colour tuple and its exact field weight in a fixed lookup table.
The source-paid local-colour gather constructs the key from one raw
constraint and a physically framed assignment. A checked occurrence
always hits the table; invalid keys return zero.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

/-- The finite fixed-palette table contains each label and every local
assignment of that label in canonical list form. -/
noncomputable def rawLocalWeightKeys {K : Type*}
    {d : ℕ} (L : WeightedLanguage K d) :
    List (ℕ × List (Fin d)) :=
  (List.finRange L.signatureCount).flatMap fun label =>
    (Finset.univ : Finset
      (Fin (L.arity label) → Fin d)).toList.map
        (fun row => (label.val, List.ofFn row))

/-- Every label and local row of the language occurs among the local weight keys. -/
theorem rawLocalWeightKeys_mem {K : Type*}
    {d : ℕ} (L : WeightedLanguage K d)
    (label : Fin L.signatureCount)
    (row : Fin (L.arity label) → Fin d) :
    (label.val, List.ofFn row) ∈
      rawLocalWeightKeys L := by
  classical
  unfold rawLocalWeightKeys
  apply List.mem_flatMap.mpr
  refine ⟨label, List.mem_finRange label, ?_⟩
  exact List.mem_map.mpr
    ⟨row, Finset.mem_toList.mpr (Finset.mem_univ row), rfl⟩

/-- Total exact weight associated to a numeric label and finite colour
list. Malformed labels or arities are sent to zero. -/
noncomputable def rawLocalWeightKeyValue {K : Type*}
    {d : ℕ} (L : WeightedLanguage K d) [Zero K]
    (key : ℕ × List (Fin d)) : K :=
  if hlabel : key.1 < L.signatureCount then
    if hlength : key.2.length =
      L.arity ⟨key.1, hlabel⟩ then
      L.signature ⟨key.1, hlabel⟩
        (fun port => key.2.get
          ⟨port.val, by omega⟩)
    else 0
  else 0

/-- The value stored under a local weight key is the signature value of that label on that row. -/
theorem rawLocalWeightKeyValue_valid {K : Type*}
    {d : ℕ} (L : WeightedLanguage K d) [Zero K]
    (label : Fin L.signatureCount)
    (row : Fin (L.arity label) → Fin d) :
    rawLocalWeightKeyValue L
      (label.val, List.ofFn row) =
        L.signature label row := by
  unfold rawLocalWeightKeyValue
  simp

/-- An exact local-weight lookup over a fixed finite table. The table
may be large as a constant of the fixed language, but its size does
not depend on the CSP instance. -/
noncomputable def rawLocalWeightLookupProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (ℕ × List (Fin d)) P.K
      (prodBitEncoding natBitEncoding
        (listBitEncoding (finBitEncoding d)))
      P.bitEncoding :=
  fixedFiniteValueTableProgram
    (prodBitEncoding natBitEncoding
      (listBitEncoding (finBitEncoding d)))
    P.bitEncoding (rawLocalWeightKeys L)
    (rawLocalWeightKeyValue L) 0

/-- The local weight lookup program returns the signature value of a label on a row. -/
theorem rawLocalWeightLookupProgram_valid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (label : Fin L.signatureCount)
    (row : Fin (L.arity label) → Fin d) :
    (rawLocalWeightLookupProgram P L).run
      (label.val, List.ofFn row) =
        L.signature label row := by
  rw [rawLocalWeightLookupProgram,
    fixedFiniteValueTableProgram_mem
      _ _ _ _ _ _ (rawLocalWeightKeys_mem L label row)]
  exact rawLocalWeightKeyValue_valid L label row

/-- Form the numeric label and ordered local colour tuple from a raw
constraint and a complete physically framed assignment. -/
noncomputable def rawConstraintLocalWeightKeyProgram
    {d : ℕ} (default : Fin d) :
    Program (List (Fin d) × RawConstraint)
      (ℕ × List (Fin d))
      (prodBitEncoding
        (listBitEncoding (finBitEncoding d))
        RawConstraint.bitEncoding)
      (prodBitEncoding natBitEncoding
        (listBitEncoding (finBitEncoding d))) := by
  let A := listBitEncoding (finBitEncoding d)
  let R := RawConstraint.bitEncoding
  let item : Program (List (Fin d) × RawConstraint)
      RawConstraint (prodBitEncoding A R) R :=
    projectSecond A R
  exact (rawConstraintLabelProgram.comp item).fanout
    (rawConstraintLocalColoursProgram d default)

/-- Running `rawConstraintLocalWeightKeyProgram` on `(values, item)` returns `(item.label,
    (rawConstraintLocalColoursProgram d default).run (values, item))`. -/
@[simp] theorem rawConstraintLocalWeightKeyProgram_run
    {d : ℕ} (default : Fin d)
    (values : List (Fin d)) (item : RawConstraint) :
    (rawConstraintLocalWeightKeyProgram default).run
      (values, item) =
        (item.label,
          (rawConstraintLocalColoursProgram d default).run
            (values, item)) := by
  simp [rawConstraintLocalWeightKeyProgram]

/-- The public source-paid local weight client. -/
noncomputable def rawConstraintLocalWeightProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d) :
    Program (List (Fin d) × RawConstraint) P.K
      (prodBitEncoding
        (listBitEncoding (finBitEncoding d))
        RawConstraint.bitEncoding)
      P.bitEncoding :=
  (rawLocalWeightLookupProgram P L).comp
    (rawConstraintLocalWeightKeyProgram default)

/-- On a checked occurrence, the costed table client returns precisely
the original language's local signature value. -/
theorem rawConstraintLocalWeightProgram_checked
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d) (item : RawConstraint)
    (hitem : item.WellFormed L.toIndexedArityFamily n)
    (assignment : Fin n → Fin d) :
    (rawConstraintLocalWeightProgram P L default).run
      (List.ofFn assignment, item) =
        item.weightAt L n assignment := by
  rw [rawConstraintLocalWeightProgram,
    Program.comp_run,
    rawConstraintLocalWeightKeyProgram_run,
    rawConstraintLocalColoursProgram_checked
      L default item hitem assignment]
  let label : Fin L.signatureCount :=
    ⟨item.label, hitem.label_lt⟩
  let row : Fin (L.arity label) → Fin d :=
    fun port => assignment
      (SymPlGH.Encoding.Table.boundedEntry
        item.scope hitem.scopeLength
          hitem.variables_lt port)
  change (rawLocalWeightLookupProgram P L).run
    (label.val, List.ofFn row) =
      item.weightAt L n assignment
  rw [rawLocalWeightLookupProgram_valid]
  exact (RawConstraint.weightAt_checked
    L n item hitem assignment).symm

end SymPlGH.Problem.CaiChen
