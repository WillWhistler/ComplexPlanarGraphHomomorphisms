module

public import SymPlGH.Problem.AdaptiveStructuredInputWriter
public import SymPlGH.Problem.Binary.BinaryCSPAdaptiveQueryMap
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine

/-!
# Public adaptive GH machines under structured fixed-field encodings

The physical structured-to-public source/history writer feeds the public
adaptive machines. The public option parser and natural-code reader restore
their structured outputs without changing their semantic functions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

variable {q : ℕ} (P : Presentation q)
variable {source : List Bool → ℕ}

/-- The public next-round machine becomes a structured fixed-field program. -/
noncomputable def AdaptiveOracleReduction.ghStructuredNextProgram
    (initial : AdaptiveOracleReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source) :
    Program (List Bool × List (List P.field.K))
      (Option (List PlaneGraphInput))
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)))
      (optionBitEncoding
        (listBitEncoding publicInputBits.toFinEncoding)) := by
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    (adaptiveFramedGHInput_to_public_polytime P.field)
    initial.nextPolynomialTime
  have hstructured := TM2OutputSize.comp_polytime_witnesses
    hpublic publicGHOption_to_framed_polytime
  have hrun : (id ∘ initial.next ∘ id) = initial.next := rfl
  rw [hrun] at hstructured
  exact Program.ofPolytime _ _ initial.next
    (by simpa only [PolytimeComputable, ghBits,
      publicInputBits, BitEncoding.toFinEncoding,
      BitEncoding.ofLocal] using hstructured)

/-- The structured next program of an adaptive reduction computes the reduction's next-query
    function. -/
@[simp] theorem AdaptiveOracleReduction.ghStructuredNextProgram_run
    (initial : AdaptiveOracleReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source)
    (pair : List Bool × List (List P.field.K)) :
    (AdaptiveOracleReduction.ghStructuredNextProgram P initial).run pair =
      initial.next pair := rfl

/-- The public final recovery machine becomes a structured fixed-field
program returning the same natural number. -/
noncomputable def AdaptiveOracleReduction.ghStructuredRecoveryProgram
    (initial : AdaptiveOracleReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source) :
    Program (List Bool × List (List P.field.K)) ℕ
      (prodBitEncoding bitstringEncoding
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)))
      natBitEncoding := by
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    (adaptiveFramedGHInput_to_public_polytime P.field)
    initial.recoveryPolynomialTime
  have hnat : SymPlGH.Statement.encodeNat =
      PlanarCounting.Statement.encodeNat := rfl
  rw [← hnat] at hpublic
  have hstructured := TM2OutputSize.comp_polytime_witnesses
    hpublic ⟨statementToNaturalPolytimeWitness⟩
  have hrun : (id ∘ initial.recover ∘ id) = initial.recover := rfl
  rw [hrun] at hstructured
  exact Program.ofPolytime _ _ initial.recover
    (by exact hstructured)

/-- The structured recovery program of an adaptive reduction computes the reduction's recovery
    function. -/
@[simp] theorem AdaptiveOracleReduction.ghStructuredRecoveryProgram_run
    (initial : AdaptiveOracleReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source)
    (pair : List Bool × List (List P.field.K)) :
    (AdaptiveOracleReduction.ghStructuredRecoveryProgram P initial).run pair =
      initial.recover pair := rfl

end SymPlGH.GHStatement
