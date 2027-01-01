module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubledIncidencePlanarity
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubledIncidenceProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubledIncidenceValue
public import SymPlGH.Bridge.Palette.PaletteLabelTableProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# The doubled incidence map on official planar inputs

The output of the raw doubling program has the required singleton
labels, arities, and planar rotations. The exact value theorem then
compares the two official oracle targets.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiFuDoubledIncidence

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

/-- The presentation with one copy signature and one right table. -/
abbrev copySinglePresentation (P : Presentation 2) (degree : ℕ) {n : ℕ}
    (table : (Fin n → Fin 2) → P.K) : Presentation 2 :=
  P.withPalette (copySinglePalette degree table)

/-- The presentation with one copy signature and one binary table. -/
abbrev binaryPresentation (P : Presentation 2) (degree : ℕ)
    (table : (Fin 2 → Fin 2) → P.K) : Presentation 2 :=
  P.withPalette (binaryPalette degree table)

/-- The presentation with the doubled copy signature and one four-ary table. -/
abbrev doubledBinaryPresentation (P : Presentation 2) (degree : ℕ)
    (table : (Fin 4 → Fin 2) → P.K) : Presentation 2 :=
  P.withPalette (doubledBinaryPalette degree table)

theorem singletonRow_valid {K : Type} {e : ℕ} (sig : Statement.Signature K 2) (row : Row e) :
    row.Valid [sig] ↔ row.label = 0 ∧ row.ports.length = sig.arity := by
  rcases row with ⟨label, entries⟩
  constructor
  · intro valid
    obtain ⟨bound, width⟩ := valid
    change label < 1 at bound
    have zero : label = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
    subst label
    exact ⟨rfl, width⟩
  · rintro ⟨zero, width⟩
    change label = 0 at zero
    subst label
    exact ⟨Nat.zero_lt_succ 0, width⟩

variable (P : Presentation 2) (degree : ℕ) {n : ℕ}
  (table : (Fin n → Fin 2) → P.K) (doubled : (Fin (2 * n) → Fin 2) → P.K)

abbrev BooleanCSPCaiFuDoubledIncidenceQuery.original := copySinglePresentation P degree table
open BooleanCSPCaiFuDoubledIncidenceQuery
abbrev BooleanCSPCaiFuDoubledIncidenceQuery.target := copySinglePresentation P (2 * degree) doubled

/-- Double the ordered incidence word and certify both shores against
their prescribed new arities. -/
def doubledCopySinglePlaneInput (input : PlaneInput (original P degree table)) :
    PlaneInput (target P degree doubled) := by
  let code := input.val
  obtain ⟨left, right, onceLeft, onceRight⟩ := input.property.1
  refine ⟨doubledRawCode code, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro row member
    obtain ⟨prior, occurs, rfl⟩ := List.mem_map.mp member
    have width := ((singletonRow_valid (caiFuCopySignature degree) prior).mp (left prior occurs)).2
    apply (singletonRow_valid _ _).mpr
    refine ⟨rfl, ?_⟩
    change (ports false prior.ports).length = 2 * degree
    exact (ports_length false prior.ports).trans (congrArg (fun size => 2 * size) width)
  · intro row member
    obtain ⟨prior, occurs, rfl⟩ := List.mem_map.mp member
    have width := ((singletonRow_valid ⟨n, table⟩ prior).mp (right prior occurs)).2
    apply (singletonRow_valid _ _).mpr
    refine ⟨rfl, ?_⟩
    change (ports true prior.ports).length = 2 * n
    exact (ports_length true prior.ports).trans (congrArg (fun size => 2 * size) width)
  · exact doubledRows_incidence false _ onceLeft
  · exact doubledRows_incidence true _ onceRight
  · exact doubledRawCode_isPlane code onceLeft onceRight input.property.2

/-- The standard TM2 emits the official encoding of the doubled query. -/
def doubledCopySinglePlaneInputProgram :
    Program (PlaneInput (original P degree table)) (PlaneInput (target P degree doubled))
      (planeInputBitEncoding (original P degree table))
      (planeInputBitEncoding (target P degree doubled)) := by
  let write := doubledRawCodeProgram.comp (erasePlaneInputProgram (original P degree table))
  let certified : Program (PlaneInput (original P degree table)) (PlaneInput (target P degree doubled))
      (planeInputBitEncoding (original P degree table))
      (planeInputRawBackedBitEncoding (target P degree doubled)) :=
    { run := doubledCopySinglePlaneInput P degree table doubled
      outputSize := PolynomialOutputSize.transport_encoding (rawFunction := write.run) id _
        (fun _ => rfl) (fun _ => rfl) write.outputSize
      polytime := PolytimeComputable.transport_encoding (rawFunction := write.run) id _
        (fun _ => rfl) (fun _ => rfl) write.polytime }
  exact (planeInputRawBackedToOfficialProgram (target P degree doubled)).comp certified

/-- The doubling program computes the doubled plane input. -/
@[simp] theorem doubledCopySinglePlaneInputProgram_run (input : PlaneInput (original P degree table)) :
    (doubledCopySinglePlaneInputProgram P degree table doubled).run input =
      doubledCopySinglePlaneInput P degree table doubled input := by
  apply Subtype.ext
  rfl

section Binary

variable (P : Presentation 2) (degree : ℕ)
  (table : (Fin 2 → Fin 2) → P.K) (doubled : (Fin 4 → Fin 2) → P.K)

/-- The doubled incidence input of a plane input. -/
def doubledPlaneInput (input : PlaneInput (binaryPresentation P degree table)) :
    PlaneInput (doubledBinaryPresentation P degree doubled) :=
  doubledCopySinglePlaneInput P degree table doubled input

/-- The polynomial-time program sending `input` to `doubledPlaneInput P degree table doubled
    input`. -/
def doubledPlaneInputProgram :
    Program (PlaneInput (binaryPresentation P degree table))
      (PlaneInput (doubledBinaryPresentation P degree doubled))
      (planeInputBitEncoding (binaryPresentation P degree table))
      (planeInputBitEncoding (doubledBinaryPresentation P degree doubled)) :=
  doubledCopySinglePlaneInputProgram P degree table doubled

/-- The doubled plane input program computes the doubled plane input. -/
@[simp] theorem doubledPlaneInputProgram_run (input : PlaneInput (binaryPresentation P degree table)) :
    (doubledPlaneInputProgram P degree table doubled).run input =
      doubledPlaneInput P degree table doubled input :=
  doubledCopySinglePlaneInputProgram_run P degree table doubled input

/-- When the doubled signature restricts to the binary table, the doubled input has the same planar
    value. -/
theorem doubledPlaneInput_value
    (relation : ∀ u v : Fin 2, doubled ![u,u,v,v] = table ![u,v])
    (input : PlaneInput (binaryPresentation P degree table)) :
    planarHolantTarget (doubledBinaryPresentation P degree doubled)
        (doubledPlaneInput P degree table doubled input) =
      planarHolantTarget (binaryPresentation P degree table) input :=
  doubledRawCode_value degree table doubled input.val relation
    (fun row occurs => (singletonRow_valid _ row).mp (input.property.1.1 row occurs))
    (fun row occurs => (singletonRow_valid _ row).mp (input.property.1.2.1 row occurs))
    input.property.1.2.2.1

end Binary

end

end SymPlGH.Bridge.CaiFuDoubledIncidence
