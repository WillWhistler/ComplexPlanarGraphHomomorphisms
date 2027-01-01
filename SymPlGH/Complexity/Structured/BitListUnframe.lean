module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.TM2.BitListUnframer

/-!
# Physical decoding of a framed Boolean list

This registers the exact standard-TM2 unframer at the structured-program
interface, including the encoded-output bound.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Erase the canonical four-bit-per-entry list framing and return the
same Boolean sequence as a raw bit word. -/
noncomputable def unframeBoolList :
    Program (List Bool) (List Bool)
      (listBitEncoding boolBitEncoding)
      bitstringEncoding where
  run := id
  outputSize := by
    refine ⟨1, 1, ?_⟩
    intro bits
    have h := length_le_listBitEncodingSize boolBitEncoding bits
    simpa [BitEncoding.size] using
      h.trans (by omega :
        (listBitEncoding boolBitEncoding).size bits ≤
          ((listBitEncoding boolBitEncoding).size bits + 1))
  polytime :=
    ⟨SymPlGH.Complexity.TM2BitListUnframer.polytimeWitness⟩

/-- The bit-list unframing program computes the identity on Boolean lists. -/
@[simp] theorem unframeBoolList_run (bits : List Bool) :
    unframeBoolList.run bits = bits :=
  rfl

end SymPlGH.Complexity.Structured
