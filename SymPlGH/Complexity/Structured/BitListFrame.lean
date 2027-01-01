module

public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.TM2.BitListFramer

/-!
# Physical framing of a raw Boolean word

This registers the proved standard-TM2 bit-list framer as a structured
program whose semantic function is the identity on Boolean lists.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- A raw Boolean word becomes a canonically framed Boolean list. -/
noncomputable def frameBoolList :
    Program (List Bool) (List Bool)
      bitstringEncoding
      (listBitEncoding boolBitEncoding) :=
  Program.ofPolytime
    bitstringEncoding (listBitEncoding boolBitEncoding)
    id SymPlGH.Complexity.TM2BitListFramer.polytime

/-- The bit-list framing program computes the identity on Boolean lists. -/
@[simp] theorem frameBoolList_run (bits : List Bool) :
    frameBoolList.run bits = bits :=
  rfl

end SymPlGH.Complexity.Structured
