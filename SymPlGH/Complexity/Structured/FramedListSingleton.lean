module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.TM2.FramedListSingleton

/-!
# Structured framed-list singleton

Proof-carrying registration of the generic opaque singleton-framing machine.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Wrap one arbitrarily encoded value as a canonical framed singleton list. -/
noncomputable def singletonFramedList
    {α : Type}
    (encoding : BitEncoding α) :
    Program α (List α)
      encoding (listBitEncoding encoding) where
  run := TM2FramedListSingleton.singleton
  outputSize :=
    TM2FramedListSingleton.singleton_polynomialOutputSize
      encoding
  polytime :=
    TM2FramedListSingleton.singleton_polytime encoding

/-- The program returns the one-entry list of its input. -/
@[simp]
theorem singletonFramedList_run
    {α : Type}
    (encoding : BitEncoding α)
    (value : α) :
    (singletonFramedList encoding).run value =
      [value] :=
  rfl

end SymPlGH.Complexity.Structured
