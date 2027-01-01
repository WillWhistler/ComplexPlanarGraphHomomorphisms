module

public import SymPlGH.Bridge.Gaussian.GaussianWireModeOffsetProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.TM2.NatShift
public import SymPlGH.Core.PortOrder

/-!
# A costed numeric physical index for one chart mode

Given a row's numeric ports, the complete edge-sort row, and one
local chart mode specified by `(slot, mode number)`, this standard
TM2 calculates the physical global mode number. It sums the mode
counts before the selected edge, adds the local mode number, and
prints the even left or odd right endpoint of that wire-mode pair.
Malformed slot indices default to edge zero; the semantic theorem
for actual typed rows must establish that this default is unused.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} {Γ : Grading d}

abbrev modeSiteEncoding :=
  prodBitEncoding natBitEncoding natBitEncoding

abbrev physicalIndexInputEncoding :=
  prodBitEncoding (listBitEncoding natBitEncoding)
    (prodBitEncoding (listBitEncoding natBitEncoding)
      modeSiteEncoding)

/-- The numerical global index of one local chart mode, with shore
specified at construction time. -/
noncomputable def numericPhysicalModeIndexProgram
    (B : CommonFockBases Γ) (right : Bool) :
    Program (List ℕ × (List ℕ × (ℕ × ℕ))) ℕ
      physicalIndexInputEncoding natBitEncoding := by
  let ports := projectFirst
    (listBitEncoding natBitEncoding)
    (prodBitEncoding
      (listBitEncoding natBitEncoding) modeSiteEncoding)
  let rest := projectSecond
    (listBitEncoding natBitEncoding)
    (prodBitEncoding
      (listBitEncoding natBitEncoding) modeSiteEncoding)
  let sorts := (projectFirst
    (listBitEncoding natBitEncoding) modeSiteEncoding).comp rest
  let site := (projectSecond
    (listBitEncoding natBitEncoding) modeSiteEncoding).comp rest
  let slot := (projectFirst natBitEncoding natBitEncoding).comp site
  let number := (projectSecond natBitEncoding natBitEncoding).comp site
  let edge := (selectFramedListGetD natBitEncoding 0).comp
    (slot.fanout ports)
  let offset := (numericWireModeOffsetProgram B).comp
    (edge.fanout sorts)
  let pair := add.comp (offset.fanout number)
  exact (if right then TM2NatShift.doubleAddOneProgram
    else TM2NatShift.doubleProgram).comp pair

/-- The physical mode index program computes the mode index of a port slot. -/
@[simp] theorem numericPhysicalModeIndexProgram_run
    (B : CommonFockBases Γ) (right : Bool)
    (ports sorts : List ℕ) (slot number : ℕ) :
    (numericPhysicalModeIndexProgram B right).run
        (ports, (sorts, (slot, number))) =
      2 * (numericWireModeOffsetProgram B).run
          (ports[slot]?.getD 0, sorts) + number * 2 +
        right.toNat := by
  cases right <;>
    simp [numericPhysicalModeIndexProgram,
      TM2NatShift.doubleProgram,
      TM2NatShift.doubleAddOneProgram,
      mul_add] <;>
    omega

end SymPlGH.Bridge.Gaussian
