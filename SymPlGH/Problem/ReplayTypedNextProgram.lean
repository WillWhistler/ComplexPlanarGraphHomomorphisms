module

public import SymPlGH.Reduction.OracleTM2ReplayFuelProgram
public import SymPlGH.Problem.Public.PublicQuerySafety
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Typed planar GH query after physical oracle replay

Uniform query safety supplies a plane-graph witness for every raw word
printed by the capped replay machine. The typed query has exactly that
physical binary code, including on arbitrary answer histories.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Decode a promised public raw query to its plane-graph witness. -/
def planeQueryOfRaw {q : ℕ} (P : Presentation q)
    (raw : List Bool) : Option PlaneGraphInput := by
  classical
  exact if h : (publicBitProblem P).valid raw then
    some (planeInputOfPromisedRaw P ⟨raw, h⟩)
  else none

/-- Select the public plane graph represented by a physically printed
query word, using uniform query safety for its promise proof. -/
def replayTypedNext {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (_safe : m.UniformQueryPromise (publicBitProblem P)
      (fun input => p.eval input.length))
    (input : List Bool × List (List Bool)) :
    Option PlaneGraphInput :=
  ((m.replayNextRawQueryWithFuelProgram p).run input).bind
    (planeQueryOfRaw P)

/-- The typed query prints precisely the raw query machine word. -/
theorem replayTypedNext_encode {q : ℕ} (P : Presentation q)
    (m : OracleTM2) (p : Polynomial ℕ)
    (safe : m.UniformQueryPromise (publicBitProblem P)
      (fun input => p.eval input.length))
    (input : List Bool × List (List Bool)) :
    (optionBitEncoding publicInputBits.toFinEncoding).encode
        (replayTypedNext P m p safe input) =
      (optionBitEncoding bitstringEncoding).encode
        ((m.replayNextRawQueryWithFuelProgram p).run input) := by
  cases h : (m.replayNextRawQueryWithFuelProgram p).run input with
  | none =>
      simp [replayTypedNext, h]
      rfl
  | some raw =>
      have hvalid := m.replayNextRawQueryWithFuelProgram_valid
        (publicBitProblem P) p safe
        input.1 input.2 raw h
      simp [replayTypedNext, planeQueryOfRaw,
        h, hvalid,
        optionBitEncoding]
      change publicInputBits.encode
        (planeInputOfPromisedRaw P ⟨raw, hvalid⟩) = raw
      exact planeInputOfPromisedRaw_encode P ⟨raw, hvalid⟩

/-- An actual standard-TM2 program for the typed public plane query. -/
noncomputable def replayTypedNextProgram {q : ℕ}
    (P : Presentation q) (m : OracleTM2)
    (p : Polynomial ℕ)
    (safe : m.UniformQueryPromise (publicBitProblem P)
      (fun input => p.eval input.length)) :
    Program (List Bool × List (List Bool))
      (Option PlaneGraphInput)
      replayRawAdaptiveInputEncoding
      (optionBitEncoding publicInputBits.toFinEncoding) :=
  Program.ofPolytime
    replayRawAdaptiveInputEncoding
    (optionBitEncoding publicInputBits.toFinEncoding)
    (replayTypedNext P m p safe)
    (PolytimeComputable.transport_encoding
      id (replayTypedNext P m p safe)
      (by intro input; rfl)
      (by intro input; exact
        (replayTypedNext_encode P m p safe input).symm)
      (m.replayNextRawQueryWithFuelProgram p).polytime)

/-- The typed next query program computes the typed next query of the replay. -/
@[simp] theorem replayTypedNextProgram_run {q : ℕ}
    (P : Presentation q) (m : OracleTM2)
    (p : Polynomial ℕ)
    (safe : m.UniformQueryPromise (publicBitProblem P)
      (fun input => p.eval input.length))
    (input : List Bool × List (List Bool)) :
    (replayTypedNextProgram P m p safe).run input =
      replayTypedNext P m p safe input :=
  rfl

end SymPlGH.GHStatement
