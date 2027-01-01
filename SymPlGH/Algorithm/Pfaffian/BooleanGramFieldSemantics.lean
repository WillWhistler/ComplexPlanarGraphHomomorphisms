module

public import SymPlGH.Algorithm.Pfaffian.BooleanGramProgram
public import SymPlGH.Algorithm.Pfaffian.OrientationParityCharacter

/-!
# Boolean Gram rows and matrix multiplication over `ZMod 2`

The physical Boolean dot product is the exact two-element-field dot
product on fixed-width rows. This identifies the Gram program's cells
with the entries of a finite matrix multiplied by its transpose.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical BigOperators

private theorem boolFlipBit_xor (first second : Bool) :
    boolFlipBit (first ^^ second) =
      boolFlipBit first + boolFlipBit second := by
  cases first <;> cases second <;> decide

private theorem boolFlipBit_and (first second : Bool) :
    boolFlipBit (first && second) =
      boolFlipBit first * boolFlipBit second := by
  cases first <;> cases second <;> decide

/-- The Boolean dot product of two rows, read in `ZMod 2`, is the field dot product of the rows. -/
theorem boolFlipBit_boolDot_ofFn
    {n : ℕ} (first second : Fin n → Bool) :
    boolFlipBit
        (boolDot (List.ofFn first) (List.ofFn second)) =
      ∑ i : Fin n,
        boolFlipBit (first i) * boolFlipBit (second i) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      simp only [List.ofFn_succ, boolDot_cons,
        Fin.sum_univ_succ, boolFlipBit_xor, boolFlipBit_and]
      rw [ih]

/-- One Boolean incidence entry; both ends of a loop cancel. -/
def booleanEndpointIncidence
    {V E : Type*} [DecidableEq V]
    (source target : E → V) (vertex : V) (edge : E) : Bool :=
  decide (source edge = vertex) ^^ decide (target edge = vertex)

end SymPlGH.Algorithm.Pfaffian
