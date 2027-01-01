module

public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Encoding.FinitePi
public import SymPlGH.Encoding.DependentPair
public import Mathlib.Data.Fintype.EquivFin

/-!
# Bit encoding for signatures over a fixed presented field

An ordered signature is a finite table. Its arity and all table entries
have a canonical self-delimiting encoding from the presentation's rational
coordinates. The input problem keeps its palette fixed; this encoding is
for intermediate source and gadget machines that carry a signature value.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH

/-- Encode the finite table of an arity-`n` signature using the canonical
enumeration of its ordered domain assignments. -/
noncomputable def Presentation.signatureTableBitEncoding
    {d : ℕ} (P : Presentation d) (n : ℕ) :
    BitEncoding ((Fin n → Fin d) → P.K) := by
  let equiv := Fintype.equivFin (Fin n → Fin d)
  let entries := finitePiBitEncoding
    (fun _ : Fin (Fintype.card (Fin n → Fin d)) => P.bitEncoding)
  exact {
    encode := fun table => entries.encode (fun i => table (equiv.symm i))
    decode := fun bits => (entries.decode bits).map
      (fun values assignment => values (equiv assignment))
    decode_encode := by
      intro table
      simp only [entries.decode_encode, Option.map_some]
      congr 1
      funext assignment
      simp
  }

end SymPlGH.Statement
