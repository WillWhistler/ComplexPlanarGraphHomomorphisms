module

public import PlanarHom.LocalIntegerRecode
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Encoding.Rational

/-!
# Source rational words to local rational words

The source and local rational codecs encode the same reduced numerator and
positive denominator. The numerator is physically recoded; the denominator
uses the same binary natural word. A local fanout writes their product in
the local rational codec.
-/

@[expose] public section

namespace PlanarHom.LocalRationalRecode

open PlanarHom.Complexity
open PlanarHom.ArithmeticCircuitPrimitives
open SymPlGH
open SymPlGH.Complexity.Structured

/-- Exact source-rational to local-rational conversion is polynomial-time
under both canonical bit encodings. -/
theorem fp_recode :
    FP BitEncoding.rat (BitEncoding.ofLocal ratBitEncoding) id := by
  have numerator :
      FP BitEncoding.rat (BitEncoding.ofLocal intBitEncoding)
        Rat.num :=
    fp_rat_num.comp LocalIntegerRecode.fp_recode
  have denominator :
      FP BitEncoding.rat (BitEncoding.ofLocal natBitEncoding)
        Rat.den :=
    fp_rat_den.transportOutput (by intro _; rfl)
  let numeratorProgram :
      Program ℚ ℤ BitEncoding.rat.toFinEncoding intBitEncoding :=
    numerator.toLocalProgram intBitEncoding (by intro _; rfl)
  let denominatorProgram :
      Program ℚ ℕ BitEncoding.rat.toFinEncoding natBitEncoding :=
    denominator.toLocalProgram natBitEncoding (by intro _; rfl)
  let paired := numeratorProgram.fanout denominatorProgram
  have hlocal := FP.ofLocalProgram paired
  have hsource :
      FP BitEncoding.rat
        (BitEncoding.ofLocal
          (prodBitEncoding intBitEncoding natBitEncoding))
        (fun q : ℚ => (q.num, q.den)) :=
    (FP.transportInput (ea := BitEncoding.rat) id
      (by intro _; rfl) hlocal).congr (by
        intro q
        change (numeratorProgram.run q, denominatorProgram.run q) =
          (q.num, q.den)
        constructor <;> rfl)
  exact hsource.transportOutput (by intro q; rfl)

end PlanarHom.LocalRationalRecode
