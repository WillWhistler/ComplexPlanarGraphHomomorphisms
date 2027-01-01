module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetExactRecovery
public import SymPlGH.Statement.BinaryPlanarCSPEncodingProperties
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# A costed one-query reduction for the paired-Gram graph value

On planar checked source codes, the two-centre construction prints one
official fixed-palette binary-CSP query. The exact-field recovery program
restores the source value, including the factor from declared isolates.
The source planarity proof and the target drawing proof carry no bytes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Problem.GraphMatrix
open PlanarHom.Complexity

/-- A checked graph query with the planar promise used by the physical
two-centre compiler. -/
abbrev GramPlaneCode :=
  {source : Code // source.toPlanarHomMultiGraph.Planar}

abbrev TwoSortedGramGadgetFiniteQuery.SourceBits :=
  SymPlGH.BitEncoding.restrict bitEncoding
    (fun source : Code => source.toPlanarHomMultiGraph.Planar)
open TwoSortedGramGadgetFiniteQuery

private abbrev FieldBits (field : ExactFieldPresentation) :=
  (numberFieldEncoding field.planarHomBasis).toFinEncoding

noncomputable def twoBlockBits {l r : ℕ}
    (field : ExactFieldPresentation)
    (left right : Fin l → Fin r → field.K) :=
  bitizedEncoding
    (BinaryPlanarCSP.Statement.encodePlaneInput
      (twoBlockPresentation field left right))
    (BinaryPlanarCSP.Statement.encodePlaneInput_injective
      (twoBlockPresentation field left right))

/-- The source-paid physical word writer, restricted to planar checked
codes, constructs the proof-carrying official binary-CSP input. -/
def gramTwoCentreOfficialQueryProgram {l r : ℕ}
    (field : ExactFieldPresentation)
    (left right : Fin l → Fin r → field.K) :
    Program GramPlaneCode
      (BinaryPlanarCSP.Statement.PlaneInput
        (twoBlockPresentation field left right))
      SourceBits (twoBlockBits field left right) := by
  let query : GramPlaneCode →
      BinaryPlanarCSP.Statement.PlaneInput
        (twoBlockPresentation field left right) :=
    fun source => gramTwoCentreOfficialBinaryCSPInput
      field left right (printedActiveCode source.val)
      (printedActiveCode_planar source.val source.property)
  have hraw : Nonempty (Turing.TM2ComputableInPolyTime
      SourceBits.encode
      (BinaryPlanarCSP.Statement.encodePlaneInput
        (twoBlockPresentation field left right))
      query) := by
    obtain ⟨machine⟩ :=
      gramTwoCentreActiveWord_public_polytime
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro source
    have h := machine.outputsFun source.val
    rw [← gramTwoCentreActiveWordProgram_run source.val] at h
    rw [gramTwoCentreActiveWord_eq_officialInput
      field left right source.val source.property] at h
    simpa only [SourceBits, SymPlGH.BitEncoding.restrict,
      query, id_eq] using h
  have hbit := TM2OutputSize.comp_polytime_witnesses hraw
    ⟨AlphabetMachine.bitizeOutputWitness
      (BinaryPlanarCSP.Statement.encodePlaneInput
        (twoBlockPresentation field left right))
      (BinaryPlanarCSP.Statement.encodePlaneInput_injective
        (twoBlockPresentation field left right))⟩
  exact Program.ofPolytime SourceBits (twoBlockBits field left right)
    query (by
      change Nonempty (Turing.TM2ComputableInPolyTime
        SourceBits.encode (twoBlockBits field left right).encode
        query)
      simpa only [twoBlockBits, Function.comp_def, id_eq] using hbit)

/-- The official query program prints the two-centre binary CSP input of the printed active code. -/
@[simp] theorem gramTwoCentreOfficialQueryProgram_run
    {l r : ℕ} (field : ExactFieldPresentation)
    (left right : Fin l → Fin r → field.K)
    (source : GramPlaneCode) :
    (gramTwoCentreOfficialQueryProgram field left right).run source =
      gramTwoCentreOfficialBinaryCSPInput field left right
        (printedActiveCode source.val)
        (printedActiveCode_planar source.val source.property) := rfl

end SymPlGH.TwoSorted
