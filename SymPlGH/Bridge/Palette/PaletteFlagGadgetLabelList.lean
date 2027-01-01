module

public import SymPlGH.Bridge.Palette.PaletteFlagGadget

/-!
# Vertex-label lists of actual palette gadget operations

Closing or retyping boundary ports retains the vertex list.
Juxtaposition concatenates it. These laws let a raw constructor print
the exact palette tags of a certified composite gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFlagGadget

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d m n : ℕ}
variable {palette : Palette F d}
variable {first : OrderedGadget F d m}
variable {second : OrderedGadget F d n}

/-- The label list of a juxtaposition is the concatenation of the label lists. -/
theorem labelsList_juxtapose
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second) :
    List.ofFn (firstCert.juxtapose secondCert).labels =
      List.ofFn firstCert.labels ++ List.ofFn secondCert.labels := by
  change List.ofFn (Fin.addCases firstCert.labels secondCert.labels) = _
  simpa [Fin.append] using
    (List.ofFn_fin_append firstCert.labels secondCert.labels)

/-- Casting the port count keeps the label list. -/
theorem labelsList_castPortCount
    (cert : PaletteFlagGadget palette first)
    (hcount : m = n) :
    List.ofFn (cert.castPortCount hcount).labels =
      List.ofFn cert.labels := by
  cases hcount
  rfl

end SymPlGH.Bridge.PaletteFlagGadget
