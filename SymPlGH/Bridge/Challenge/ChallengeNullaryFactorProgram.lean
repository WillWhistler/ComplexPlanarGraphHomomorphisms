module

public import SymPlGH.Statement.NullaryFactorProgram
public import SymPlGH.Bridge.Challenge.ChallengeDisjointMachine

/-!
# Official-input nullary scalar

Every isolated zero-port vertex contributes its palette coefficient. The
public-input program computes their complete product from the encoded code,
including invalid labels, and the exact Holant value factors through it.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A source-paid program for the scalar of all zero-port vertices of an
official planar input. -/
noncomputable def planeInputNullaryFactorProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) P.K
      (planeInputBitEncoding P) P.bitEncoding :=
  (rawCodeNullaryFactorProgram P).comp
    (erasePlaneInputProgram P)

/-- The nullary factor program computes the nullary factor of the input. -/
@[simp] theorem planeInputNullaryFactorProgram_run
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P) :
    (planeInputNullaryFactorProgram P).run input =
      input.val.nullaryFactor P.palette := rfl

end SymPlGH.Bridge
