module

public import SymPlGH.Problem.Planar.PlanarHomReverseGraphWriter
public import SymPlGH.Problem.Planar.PlanarHomGraphPromise
public import PlanarHom.GraphCodeNormalization

/-!
# Raw promised graph words in the public GH encoding

A raw binary graph word may use a noncanonical header. The source
normalizer decodes it before the physical graph writer prints the
public GH word. Planarity is a promise and adds no runtime bytes.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity

def rawGraphView
    (raw : {bits : Bits // PlanarHom.Complexity.GraphCode.PlanarInput bits}) :
    BitEncoding.ValidWord PlanarHom.Complexity.GraphCode.encoding :=
  ⟨raw.val, by obtain ⟨g, hd, _⟩ := raw.property; exact ⟨g, hd⟩⟩

theorem rawGraphView_planar
    (raw : {bits : Bits // PlanarHom.Complexity.GraphCode.PlanarInput bits}) :
    (rawGraphView raw).value.PlanarValid := by
  obtain ⟨g, hd, hg⟩ := raw.property
  have he : (rawGraphView raw).value = g :=
    BitEncoding.ValidWord.value_eq hd
  simpa only [he] using hg

/-- A raw promised planar graph word as a public plane graph input. -/
noncomputable def PlaneGraphInput.ofPlanarHomGraphRaw
    (raw : {bits : Bits // PlanarHom.Complexity.GraphCode.PlanarInput bits}) :
    PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid
    (rawGraphView raw).value (rawGraphView_planar raw)

/-- A standard TM2 prints the exact public GH input word from every raw
successfully decoded planar graph word, including noncanonical headers. -/
theorem PlaneGraphInput.ofPlanarHomGraphRaw_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (BitEncoding.bits.restrict
        PlanarHom.Complexity.GraphCode.PlanarInput).encode
      encodePlaneGraphInput
      PlaneGraphInput.ofPlanarHomGraphRaw) := by
  have hraw := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨PlanarHom.Complexity.GraphCode.normalizer⟩
    planarHomGraph_to_public_polytime
  obtain ⟨machine⟩ := hraw
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro raw
  simpa [BitEncoding.restrict, BitEncoding.bits,
    BitEncoding.ValidWord.encoding, BitEncoding.ValidWord.raw,
    BitEncoding.toFinEncoding, rawGraphView, Function.comp_def,
    PlaneGraphInput.ofPlanarHomGraphRaw, encodePlaneGraphInput,
    PlaneGraphInput.ofPlanarHomPlanarValid] using
      machine.outputsFun (rawGraphView raw)

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- The binary graph oracle answer on an arbitrary promised raw word is
the fixed-field encoding of the corresponding public GH value. -/
theorem graphOracleValue_raw {q : ℕ} (P : Presentation q)
    (raw : {bits : Bits // PlanarHom.Complexity.GraphCode.PlanarInput bits}) :
    graphOracleValue P raw.val =
      (numberFieldEncoding P.field.planarHomBasis).encode
        (value P (PlaneGraphInput.ofPlanarHomGraphRaw raw)) := by
  have hdecode := BitEncoding.ValidWord.decode_raw
    (rawGraphView raw)
  change PlanarHom.Complexity.GraphCode.encoding.decode raw.val =
    some (rawGraphView raw).value at hdecode
  simp [graphOracleValue, hdecode, rawGraphView_planar,
    PlaneGraphInput.ofPlanarHomGraphRaw]

end SymPlGH.GHStatement
