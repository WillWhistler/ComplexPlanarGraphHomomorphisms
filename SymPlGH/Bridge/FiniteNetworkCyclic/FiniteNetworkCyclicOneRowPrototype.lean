module

public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Encoding.FinitePi

/-!
# Fixed-modulus cyclic one-row prototype

For a fixed positive modulus, a single equation in one cyclic
variable has a finite coefficient/target input domain. The finite
lookup machine returns its complete solution list. This establishes
the typed cyclic arithmetic and exact standard-TM2 interface for a
finite equation row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicOneRowPrototype.F (modulus : ℕ) := finBitEncoding modulus
open FiniteNetworkCyclicOneRowPrototype

/-- The canonical residues solving one equation `a*x=b (mod m)`.
Both input residues are typed, so malformed residue bytes are excluded
by the input decoder. -/
def cyclicOneRowSolutions (modulus : ℕ)
    (coefficient target : Fin modulus) : List (Fin modulus) :=
  (List.finRange modulus).filter fun value =>
    decide ((coefficient.val * value.val) % modulus = target.val)

/-- A standard-TM2 finite lookup for one cyclic equation, with the
fixed modulus compiled into its control table. -/
noncomputable def cyclicOneRowProgram (modulus : ℕ) :
    Program (Fin modulus × Fin modulus) (List (Fin modulus))
      (prodBitEncoding (F modulus) (F modulus))
      (listBitEncoding (F modulus)) :=
  ofFiniteDomain
    (prodBitEncoding (F modulus) (F modulus))
    (listBitEncoding (F modulus))
    (fun pair => cyclicOneRowSolutions modulus pair.1 pair.2)

/-- The one-row program lists the solutions of a one-variable congruence. -/
@[simp] theorem cyclicOneRowProgram_run (modulus : ℕ)
    (coefficient target : Fin modulus) :
    (cyclicOneRowProgram modulus).run (coefficient, target) =
      cyclicOneRowSolutions modulus coefficient target := rfl

end SymPlGH.Bridge
