module

public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Expose an encoded value as its raw Boolean word

When the semantic result is the input's own encoding, the identity TM2
copies the word. This is useful when a typed oracle answer must be supplied
to a raw-bit oracle-machine replay.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity

/-- Read a value's code as a raw bitstring using the identity machine. -/
noncomputable def encodeAsBits {α : Type}
    (encoding : BitEncoding α) :
    Program α (List Bool) encoding bitstringEncoding := by
  let witness := Turing.idComputableInPolyTime encoding.encode
  have h : PolytimeComputable encoding bitstringEncoding
      encoding.encode := by
    refine ⟨{ witness with outputsFun := ?_ }⟩
    intro value
    simpa [bitstringEncoding_encode] using witness.outputsFun value
  exact Program.ofPolytime encoding bitstringEncoding
    encoding.encode h

/-- The program returns the bit encoding of its input. -/
@[simp] theorem encodeAsBits_run {α : Type}
    (encoding : BitEncoding α) (value : α) :
    (encodeAsBits encoding).run value = encoding.encode value :=
  rfl

end SymPlGH.Complexity.Structured
