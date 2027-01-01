module

public import SymPlGH.Problem.Medial.MedialStrandCountProgram
public import SymPlGH.Bridge.Numeric.NumericMapComponentRootProgram

/-!
# Numeric names for medial strands

The minimum component root of a numbered port carrier is a canonical
numeric strand name. The program takes source-map successor tables and
one port number; equality of names agrees exactly with equality in
the straight-ahead strand quotient.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open PlanarHom.RadialPotts.Assembly

abbrev N_medialStrandRootProgram := SymPlGH.natBitEncoding
abbrev MedialStrandRootProgram.L := SymPlGH.listBitEncoding N_medialStrandRootProgram
open MedialStrandRootProgram
abbrev MedialStrandRootProgram.Tables := SymPlGH.prodBitEncoding L L
abbrev MedialStrandRootProgram.Input := SymPlGH.prodBitEncoding Tables N_medialStrandRootProgram

/-- Standard TM2 least port name of the strand through one port. -/
noncomputable def numericStrandRootProgram :
    Program ((List ℕ × List ℕ) × ℕ) ℕ Input N_medialStrandRootProgram := by
  let tables : Program _ _ Input Tables :=
    projectFirst Tables N_medialStrandRootProgram
  let port : Program _ _ Input N_medialStrandRootProgram :=
    projectSecond Tables N_medialStrandRootProgram
  exact SymPlGH.Bridge.numericMapComponentRootProgram.comp
    ((numericStrandPortTablesProgram.comp tables).fanout port)

/-- Running `numericStrandRootProgram` on `(tables, port)` returns
    `SymPlGH.Bridge.numericMapComponentRootProgram.run (numericStrandPortTables tables, port)`. -/
@[simp] theorem numericStrandRootProgram_run
    (tables : List ℕ × List ℕ) (port : ℕ) :
    numericStrandRootProgram.run (tables, port) =
      SymPlGH.Bridge.numericMapComponentRootProgram.run
        (numericStrandPortTables tables, port) := by
  simp [numericStrandRootProgram]

/-- Two ports receive the same numeric name exactly when they define
the same proof-side medial strand. -/
theorem numericStrandRootProgram_eq_iff
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount × Bool) :
    numericStrandRootProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing),
          (dartIndexEquiv code.dartCount first).val) =
      numericStrandRootProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing),
          (dartIndexEquiv code.dartCount second).val) ↔
      (⟦first⟧ : Strand code hwell) =
        (⟦second⟧ : Strand code hwell) := by
  rw [numericStrandRootProgram_run,
    numericStrandRootProgram_run,
    numericStrandPortTables_mapCode code hwell]
  have hnumeric :=
    SymPlGH.Bridge.numericMapComponentRootProgram_eq_iff
      (strandPortMap code hwell)
      (strandPortMap_wellFormed code hwell)
      (dartIndexEquiv code.dartCount first)
      (dartIndexEquiv code.dartCount second)
  constructor
  · intro h
    apply Quotient.sound
    exact ((strandPortSystemIsomorphism code hwell).connected_iff
      first second).mpr (hnumeric.mp h)
  · intro h
    apply hnumeric.mpr
    exact ((strandPortSystemIsomorphism code hwell).connected_iff
      first second).mp (Quotient.exact h)

end SymPlGH.Medial
