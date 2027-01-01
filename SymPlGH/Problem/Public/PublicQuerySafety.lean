module

public import SymPlGH.Reduction.OracleTM2UniformQueryPromise
public import SymPlGH.Problem.Public.PublicBitPromise

/-!
# Typed public GH queries from promised raw words

A proved raw-query promise supplies a plane-graph input whose public binary
encoding is exactly that word. Uniform query safety makes this equality
available on every answer history used by an adaptive next-round function.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2

/-- Read the plane-graph witness carried by an accepted public raw query. -/
def planeInputOfPromisedRaw {q : ℕ} (P : Presentation q)
    (raw : {bits : Bits // (publicBitProblem P).valid bits}) :
    PlaneGraphInput :=
  Classical.choose
    (show ∃ input : PlaneGraphInput,
      publicInputBits.encode input = raw.val from raw.property)

/-- Encoding the plane input decoded from promised raw bits returns those bits. -/
theorem planeInputOfPromisedRaw_encode {q : ℕ}
    (P : Presentation q)
    (raw : {bits : Bits // (publicBitProblem P).valid bits}) :
    publicInputBits.encode (planeInputOfPromisedRaw P raw) = raw.val :=
  Classical.choose_spec
    (show ∃ input : PlaneGraphInput,
      publicInputBits.encode input = raw.val from raw.property)

end SymPlGH.GHStatement
