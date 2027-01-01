module

public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Bridge.Challenge.ChallengeDisjoint
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Certified planar-input disjoint union as a finite machine

The official three-bit statement input is translated to the raw Boolean code
and then sent through the statement-code union program. The output uses a
decodable raw-backed encoding of the certified planar subtype. The semantic
constructor and its planarity proof are from `ChallengeDisjoint`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A certified planar input with the same bytes as its reusable raw code.
The decoder validates the certificate; only the encoder is used by the TM2
time statement. -/
noncomputable def planeInputRawBackedBitEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (PlaneInput P) := by
  classical
  exact
    { encode := fun input => rawCodeBitEncoding.encode input.val
      decode := fun bits => do
        let code ← rawCodeBitEncoding.decode bits
        if h : code.WellFormed P.palette ∧ code.IsPlane then
          some ⟨code, h⟩
        else none
      decode_encode := by
        intro input
        rcases input with ⟨code, h⟩
        simp [rawCodeBitEncoding.decode_encode, h] }

/-- Exact input-word translation from one official certified code to its
raw-backed statement record. -/
noncomputable def erasePlaneInputProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding where
  run input := input.val
  outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
  polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P

end SymPlGH.Bridge
