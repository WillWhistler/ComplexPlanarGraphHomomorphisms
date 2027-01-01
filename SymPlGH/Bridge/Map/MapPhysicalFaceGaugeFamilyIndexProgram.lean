module

public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugePaletteFamily
public import SymPlGH.Complexity.Structured.Finite

/-!
# Fixed-table indices for cyclic face functions

The palette is fixed before the input diagram. A shore, palette label
and bounded cyclic offset determine one member of its face-function
list. This finite-domain program returns that member's index with a
standard TM2, once those three indices have been extracted from the
physical vertex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Source

variable {G K : Type} [Group G] [Zero K] {d : ℕ}

/-- The finite fixed-palette key for one cyclic bent signature. -/
abbrev OfficialCyclicFaceKey (palette : Palette K d) :=
  Σ shore : Bool,
    Σ label : Fin (paletteSide palette shore).length,
      Fin (((paletteSide palette shore).get label).arity)

/-- A fixed encoding of the shore, signature label and cyclic offset. -/
noncomputable def officialCyclicFaceKeyBitEncoding
    (palette : Palette K d) :
    BitEncoding (OfficialCyclicFaceKey palette) :=
  sigmaBitEncoding boolBitEncoding fun shore =>
    sigmaBitEncoding
      (finBitEncoding (paletteSide palette shore).length)
      (fun label =>
        finBitEncoding
          (((paletteSide palette shore).get label).arity))

/-- Select a physical index of the fixed family member. Repeated
signature tables may select the first occurrence; the table equation
is independent of that choice. -/
noncomputable def officialCyclicFaceIndex
    (palette : Palette K d) (states : Fin d ≃ G)
    (key : OfficialCyclicFaceKey palette) :
    Fin (officialPaletteCyclicFaceFamily palette states).length := by
  rcases key with ⟨shore, label, offset⟩
  let signature := (paletteSide palette shore).get label
  have hmember :
      officialSignatureCyclicFaceFunction signature states
        shore offset.val ∈
      officialPaletteCyclicFaceFamily palette states :=
    officialSignatureCyclicFaceFunction_mem_family
      palette states shore signature
      (List.get_mem _ label) offset.val offset.isLt
  exact Classical.choose (List.mem_iff_get.mp hmember)

/-- A fixed finite table compiles the key to the certified family
index; its machine and output bound are independent of the input map. -/
noncomputable def officialCyclicFaceIndexProgram
    (palette : Palette K d) (states : Fin d ≃ G) :
    Program (OfficialCyclicFaceKey palette)
      (Fin (officialPaletteCyclicFaceFamily palette states).length)
      (officialCyclicFaceKeyBitEncoding palette)
      (finBitEncoding
        (officialPaletteCyclicFaceFamily palette states).length) :=
  ofFiniteDomain
    (officialCyclicFaceKeyBitEncoding palette)
    (finBitEncoding
      (officialPaletteCyclicFaceFamily palette states).length)
    (officialCyclicFaceIndex palette states)

/-- The cyclic face index program computes the cyclic face index. -/
@[simp] theorem officialCyclicFaceIndexProgram_run
    (palette : Palette K d) (states : Fin d ≃ G)
    (key : OfficialCyclicFaceKey palette) :
    (officialCyclicFaceIndexProgram palette states).run key =
      officialCyclicFaceIndex palette states key := rfl

end SymPlGH.Bridge
