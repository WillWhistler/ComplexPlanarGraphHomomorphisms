module

public import SymPlGH.Bridge.Palette.PaletteOperatorFamily
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryEvaluation

/-!
# Palette closure under complete operator trace

The generic trace radical pairs gadgets by an actual closed diagram.
This module certifies that every intermediate trace is still a diagram
over the same fixed bipartite palette, including possible free circles.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFlagGadget

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open SymPlGH.Encoding.IndexRemoval

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}

/-- The surviving trace ports keep their colours. -/
theorem traceColour_survivor (remaining old new : ℕ)
    (hleft : old ≠ remaining)
    (hright : old ≠ remaining + 1)
    (hnew : new = if old < remaining then old else old - 2) :
    decide (remaining + 1 ≤ old) = decide (remaining ≤ new) := by
  by_cases hbefore : old < remaining
  · have heq : new = old := by simpa [hbefore] using hnew
    rw [heq]
    simp [Nat.not_le.mpr (by omega : old < remaining),
      Nat.not_le.mpr (by omega : old < remaining + 1)]
  · have heq : new = old - 2 := by simpa [hbefore] using hnew
    rw [heq]
    have hlarge : remaining + 2 ≤ old := by omega
    simp [show remaining + 1 ≤ old by omega,
      show remaining ≤ old - 2 by omega]

/-- One last-wire trace keeps a standard palette boundary. -/
def partialTraceLast {width : ℕ}
    {source : OrderedGadget F d ((width + 1) + (width + 1))}
    (cert : PaletteFlagGadget palette source)
    (hstandard : cert.IsStandard) :
    PaletteFlagGadget palette source.partialTraceLast := by
  let first := OrderedGadget.traceLastColumnPort width
  let second := OrderedGadget.traceLastRowPort width
  have hopposite : cert.boundaryColour (source.codePort first) ≠
      cert.boundaryColour (source.codePort second) := by
    have hfirst := isStandard_boundaryColour cert hstandard
      (source.codePort first)
    have hsecond := isStandard_boundaryColour cert hstandard
      (source.codePort second)
    rw [codePort_val] at hfirst hsecond
    have hlt : ¬ width + 1 ≤ first.val := by
      simp [first, OrderedGadget.traceLastColumnPort]
    have hle : width + 1 ≤ second.val := by
      simp [second, OrderedGadget.traceLastRowPort]
    simp [hlt] at hfirst
    simp [hle] at hsecond
    rw [hfirst, hsecond]
    decide
  let closed := cert.closePair first second
    (OrderedGadget.traceLastColumnPort_ne_rowPort width) hopposite
  exact closed.castPortCount (by omega)

/-- The partial trace over the last strand of a standard operator is standard. -/
theorem partialTraceLast_isStandard {width : ℕ}
    {source : OrderedGadget F d ((width + 1) + (width + 1))}
    (cert : PaletteFlagGadget palette source)
    (hstandard : cert.IsStandard) :
    (cert.partialTraceLast hstandard).IsStandard := by
  let first := OrderedGadget.traceLastColumnPort width
  let second := OrderedGadget.traceLastRowPort width
  let hd := OrderedGadget.traceLastColumnPort_ne_rowPort width
  let p := source.codePort first
  let q := source.codePort second
  let e := removeTwoEquivOfDistinct p q (source.codePort_ne hd)
  let closed := cert.closePair first second hd
    (by
      have hfirst := isStandard_boundaryColour cert hstandard p
      have hsecond := isStandard_boundaryColour cert hstandard q
      simp only [p, q, codePort_val, first, second,
        OrderedGadget.traceLastColumnPort,
        OrderedGadget.traceLastRowPort] at hfirst hsecond
      have hlt : ¬ width + 1 ≤ width := by omega
      simp [hlt] at hfirst
      simp at hsecond
      change cert.boundaryColour (source.codePort first) = false at hfirst
      change cert.boundaryColour (source.codePort second) = true at hsecond
      rw [hfirst, hsecond]
      decide)
  have hboundary (boundary : Fin
      (source.closePair first second hd).shape.boundaryCount) :
      closed.boundaryColour boundary = decide (width ≤ boundary.val) := by
    let old := (e.symm boundary).val
    have hleft : old.val ≠ width := by
      intro heq
      have hp : old = p := Fin.ext (by simpa [p, first,
        OrderedGadget.traceLastColumnPort, codePort_val] using heq)
      exact (e.symm boundary).property.1 hp
    have hright : old.val ≠ width + 1 := by
      intro heq
      have hq : old = q := Fin.ext (by simpa [q, second,
        OrderedGadget.traceLastRowPort, codePort_val] using heq)
      exact (e.symm boundary).property.2 hq
    have hcompress := compressTwo_removeTwoEquivOfDistinct_symm_val
      p q (source.codePort_ne hd) boundary
    change compressTwo p.val q.val old.val = boundary.val at hcompress
    have hpval : p.val = width := by
      simp [p, first, OrderedGadget.traceLastColumnPort]
    have hqval : q.val = width + 1 := by
      simp [q, second, OrderedGadget.traceLastRowPort]
    rw [hpval, hqval] at hcompress
    have hnew : boundary.val =
        if old.val < width then old.val else old.val - 2 := by
      by_cases hbefore : old.val < width
      · have hpbelow : ¬ width < old.val := by omega
        have hqbelow : ¬ width + 1 < old.val := by omega
        simp only [compressTwo, removedBelow, hpbelow,
          hqbelow, ite_false, Nat.zero_add, Nat.sub_zero] at hcompress
        simpa [hbefore] using hcompress.symm
      · have hlarge : width + 2 ≤ old.val := by omega
        have hpbelow : width < old.val := by omega
        have hqbelow : width + 1 < old.val := by omega
        simp only [compressTwo, removedBelow, hpbelow,
          hqbelow, ite_true] at hcompress
        simpa [hbefore] using hcompress.symm
    have hcolour := isStandard_boundaryColour cert hstandard old
    have hsurvive := traceColour_survivor width old.val
      boundary.val hleft hright hnew
    change cert.boundaryColour old =
      decide (width + 1 ≤ old.val) at hcolour
    change cert.boundaryColour old = decide (width ≤ boundary.val)
    exact hcolour.trans hsurvive
  have hcount : ((width + 1) + (width + 1)) - 2 = width + width := by omega
  change (closed.castPortCount hcount).IsStandard
  exact isStandard_castPortCount_of_boundary closed hcount hboundary

/-- Every stage of the actual complete trace has a fixed-palette
certificate, including the final closed scalar. -/
def traceAll : (width : ℕ) →
    {source : OrderedGadget F d (width + width)} →
    (cert : PaletteFlagGadget palette source) →
    cert.IsStandard →
    PaletteFlagGadget palette (source.traceAll width)
  | 0, _, cert, _ => cert.castPortCount (by omega)
  | width + 1, _, cert, hstandard =>
      traceAll width (cert.partialTraceLast hstandard)
        (partialTraceLast_isStandard cert hstandard)

end SymPlGH.Bridge.PaletteFlagGadget

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- An admitted fixed-palette square operator has an admitted planar
scalar closure under the same `traceAll` used by the trace radical. -/
theorem palette_traceAll_mem
    (palette : Palette F d) {width : ℕ}
    (gadget : OrderedGadget F d (width + width))
    (hallowed : gadget ∈
      (paletteRectangularGadgetClass palette).allowed width width) :
    gadget.traceAll width ∈
      (paletteRectangularGadgetClass palette).allowed 0 0 := by
  obtain ⟨hplanar, cert, hstandard⟩ := hallowed
  refine ⟨OrderedGadget.traceAll_planar width gadget hplanar, ?_⟩
  refine ⟨cert.traceAll width hstandard, ?_⟩
  funext port
  exact port.elim0

end SymPlGH.Bridge
