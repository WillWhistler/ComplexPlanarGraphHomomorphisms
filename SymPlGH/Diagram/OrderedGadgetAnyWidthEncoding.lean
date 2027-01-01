module

public import SymPlGH.Diagram.OrderedGadgetMachine

/-!
# Raw-backed encoding of typed gadgets with variable boundary width

The numeric shape already records its boundary count. The existential
type-level width therefore adds no bytes. Decoding first reconstructs the
labelled shape, checks well-formedness, and uses its stored boundary count
to build the typed gadget.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH

variable {R : Type} {d : ℕ}

/-- A typed gadget whose external width is carried as data. -/
def AnyWidthGadget (R : Type) (d : ℕ) :=
  Σ width : ℕ, OrderedGadget R d width

/-- Recover the existential width from the raw-backed numeric shape. -/
noncomputable def anyWidthGadgetBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (AnyWidthGadget R d) := by
  classical
  let codeEncoding :=
    LabelledCode.rawBackedBitEncoding signatureEncoding
  exact {
    encode := fun gadget =>
      codeEncoding.encode gadget.2.toLabelledCode
    decode := fun bits => do
      let code ← codeEncoding.decode bits
      if hwell : code.shape.WellFormed then
        some ⟨code.shape.boundaryCount,
          ⟨code.shape, rfl, hwell, code.signatureCode⟩⟩
      else none
    decode_encode := by
      intro ⟨width, gadget⟩
      rcases gadget with ⟨shape, hwidth, hwell, signature⟩
      cases hwidth
      simp [codeEncoding, toLabelledCode, hwell]
  }

end SymPlGH.Diagram.OrderedGadget
