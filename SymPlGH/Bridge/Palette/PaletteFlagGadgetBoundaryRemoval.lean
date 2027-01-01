module

public import SymPlGH.Bridge.Palette.PaletteFlagGadget
public import SymPlGH.Encoding.IndexRemovalCorrectness

/-!
# Boundary-side colour after deleting two glued ports

The palette flag certificate transports surviving boundary colours
through a pair closure. This indexed form is useful when proving that
every join in a concrete multi-step planar gadget matches opposite
bipartite shores.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFlagGadget

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.IndexRemoval
open SymPlGH.Encoding.FinRemoval

variable {F : Type} [Field F] {d n : ℕ}
variable {palette : Palette F d} {gadget : OrderedGadget F d n}

/-- A surviving old port retains its typed boundary colour at its
compressed numeric index. -/
theorem typedColour_closePair_compress
    (cert : PaletteFlagGadget palette gadget)
    (first second old : Fin n)
    (hdistinct : first ≠ second)
    (hopposite : cert.typedColour first ≠ cert.typedColour second)
    (holdFirst : old ≠ first) (holdSecond : old ≠ second) :
    (cert.closePair first second hdistinct hopposite).typedColour
        ⟨compressTwo first.val second.val old.val,
          compressTwo_lt first.isLt second.isLt
            (by
              intro h
              exact hdistinct (Fin.ext h))
            old.isLt
            (by
              intro h
              exact holdFirst (Fin.ext h))
            (by
              intro h
              exact holdSecond (Fin.ext h))⟩ =
      cert.typedColour old := by
  let firstCode := gadget.codePort first
  let secondCode := gadget.codePort second
  let oldCode := gadget.codePort old
  let hcode : firstCode ≠ secondCode := gadget.codePort_ne hdistinct
  let hcodeFirst : oldCode ≠ firstCode := gadget.codePort_ne holdFirst
  let hcodeSecond : oldCode ≠ secondCode := gadget.codePort_ne holdSecond
  let equiv := removeTwoEquivOfDistinct firstCode secondCode hcode
  let newIndex : Fin (n - 2) :=
    ⟨compressTwo first.val second.val old.val,
      compressTwo_lt first.isLt second.isLt
        (by
          intro h
          exact hdistinct (Fin.ext h))
        old.isLt
        (by
          intro h
          exact holdFirst (Fin.ext h))
        (by
          intro h
          exact holdSecond (Fin.ext h))⟩
  have hcompress : equiv ⟨oldCode, hcodeFirst, hcodeSecond⟩ =
      (gadget.closePair first second hdistinct).codePort newIndex := by
    apply Fin.ext
    rw [removeTwoEquivOfDistinct_val]
    simp only [newIndex, firstCode, secondCode, oldCode,
      SymPlGH.Bridge.PaletteFlagGadget.codePort_val]
  have hexpand := equiv.symm_apply_apply
    ⟨oldCode, hcodeFirst, hcodeSecond⟩
  rw [hcompress] at hexpand
  have hsurvivor := congrArg Subtype.val hexpand
  change cert.boundaryColour
      (equiv.symm
        ((gadget.closePair first second hdistinct).codePort newIndex)).val =
          cert.boundaryColour oldCode
  rw [hsurvivor]

/-- Deleting adjacent positions `position, position+1` leaves earlier
colours at the same indices and shifts later colours forward by two. -/
theorem typedColour_closeAdjacent
    (cert : PaletteFlagGadget palette gadget)
    (position : ℕ) (hposition : position + 1 < n)
    (hopposite : cert.typedColour ⟨position, by omega⟩ ≠
      cert.typedColour ⟨position + 1, hposition⟩)
    (index : Fin (n - 2)) :
    (cert.closePair ⟨position, by omega⟩
        ⟨position + 1, hposition⟩
        (Fin.ne_of_val_ne
          (i := ⟨position, by omega⟩)
          (j := ⟨position + 1, hposition⟩)
          (by norm_num)) hopposite).typedColour index =
      cert.typedColour
        ⟨if index.val < position then index.val else index.val + 2,
          by split_ifs <;> omega⟩ := by
  let old : Fin n :=
    ⟨if index.val < position then index.val else index.val + 2,
      by split_ifs <;> omega⟩
  have holdFirst : old ≠ (⟨position, by omega⟩ : Fin n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [old] at hv
    split_ifs at hv <;> omega
  have holdSecond : old ≠ (⟨position + 1, hposition⟩ : Fin n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [old] at hv
    split_ifs at hv <;> omega
  have hcompressed :
      compressTwo position (position + 1) old.val = index.val := by
    dsimp [old]
    unfold compressTwo removedBelow
    split_ifs <;> omega
  have h := cert.typedColour_closePair_compress
    ⟨position, by omega⟩ ⟨position + 1, hposition⟩ old
    (Fin.ne_of_val_ne
      (i := ⟨position, by omega⟩)
      (j := ⟨position + 1, hposition⟩)
      (by norm_num)) hopposite
    holdFirst holdSecond
  have hindex :
      (⟨compressTwo position (position + 1) old.val,
        compressTwo_lt (by omega) hposition (by omega :
          position ≠ position + 1)
          old.isLt (by
            intro heq
            exact holdFirst (Fin.ext heq))
          (by
            intro heq
            exact holdSecond (Fin.ext heq))⟩ : Fin (n - 2)) = index :=
    Fin.ext hcompressed
  rw [hindex] at h
  exact h

end SymPlGH.Bridge.PaletteFlagGadget
