module

public import SymPlGH.Problem.Medial.MedialIsingPublicProgram
/-!
# Product over printed Ising edges

The sparse edge writer repeats each distinct numeric strand pair by
half its crossing count. Any commutative coefficient product over the
printed edge row therefore factors into one power per distinct pair.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

private abbrev N := SymPlGH.natBitEncoding
private abbrev NN := SymPlGH.prodBitEncoding N N

end SymPlGH.Medial
