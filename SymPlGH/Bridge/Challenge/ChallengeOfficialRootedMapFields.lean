module

public import SymPlGH.Bridge.Challenge.ChallengeOfficialPrintedFaceGaugeCanonicalTables
public import SymPlGH.Bridge.Map.MapNumericVertexOrbitIndicator
public import SymPlGH.Core.Finite.FiniteRootedTreeIncidence
public import SymPlGH.Source.Map.MapPhysicalEdgeRelation
public import SymPlGH.Bridge.Map.MapTreeCotreeCertificate
public import SymPlGH.Bridge.Map.MapNumericVertexCrossingTree
public import SymPlGH.Source.Map.MapModTwoPlanarFacePotential
public import SymPlGH.Statement.EncodingSize
public import Mathlib.Tactic

/-!
# Canonical roots and source-printed map fields

On a positive-dart map, dart zero is a canonical vertex and face
identifier. The physical pairing and ordered vertex rotation are
printed from the official numeric code, with these two root IDs.
The selected primal parent-dart row is bounded separately for every
physical tree/cotree certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_challengeOfficialRootedMapFields := natBitEncoding
abbrev LN_challengeOfficialRootedMapFields := listBitEncoding N_challengeOfficialRootedMapFields
abbrev ChallengeOfficialRootedMapFields.Tables := prodBitEncoding LN_challengeOfficialRootedMapFields LN_challengeOfficialRootedMapFields
open ChallengeOfficialRootedMapFields
abbrev Fields_challengeOfficialRootedMapFields := prodBitEncoding (prodBitEncoding Tables N_challengeOfficialRootedMapFields) N_challengeOfficialRootedMapFields

/-- Standard-TM2 packet containing the physical pairing, canonical
rotation and two zero root IDs. It is total on arbitrary numeric
codes; its root interpretation applies to positive-dart plane maps. -/
noncomputable def numericRawCanonicalRootedMapFieldsProgram :
    Program NumericCode (((List ℕ × List ℕ) × ℕ) × ℕ)
      numericCodeBitEncoding Fields_challengeOfficialRootedMapFields := by
  let pairing := numericRawPairingTableProgram
  let rotation := numericRawRotationTableProgram
  let zero : Program NumericCode ℕ numericCodeBitEncoding N_challengeOfficialRootedMapFields :=
    constant numericCodeBitEncoding N_challengeOfficialRootedMapFields 0
  exact ((pairing.fanout rotation).fanout zero).fanout zero

/-- The rooted map fields program computes the pairing and rotation tables with the root. -/
@[simp] theorem numericRawCanonicalRootedMapFieldsProgram_run
    (raw : NumericCode) :
    numericRawCanonicalRootedMapFieldsProgram.run raw =
      (((numericRawPairingTable raw,
          numericRawRotationTable raw), 0), 0) := by
  simp [numericRawCanonicalRootedMapFieldsProgram]

private theorem natBitEncoding_size_le_succ_self (value : ℕ) :
    natBitEncoding.size value ≤ value + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  calc
    value < 2 ^ value := Nat.lt_two_pow_self
    _ < 2 ^ (value + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)

end SymPlGH.Bridge
