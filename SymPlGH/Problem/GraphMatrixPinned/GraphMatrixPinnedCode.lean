module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafPinnedPolynomial
public import SymPlGH.Encoding.List
public import SymPlGH.Encoding.Product
public import SymPlGH.Encoding.Subtype

/-!
# Checked graph codes with singleton state pins

The graph retains the ordinary checked binary-CSP word. A framed row
of numeric vertex/state pairs follows it. Validation checks every pin
against the graph's declared vertex count and the fixed state domain;
duplicates and contradictions remain physical entries.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH
open scoped Classical BigOperators

/-- One numeric variable/state pin. -/
abbrev RawGraphPin := ℕ × ℕ

/-- A graph word and an ordered pin row. -/
abbrev RawPinnedGraphCode := Code × List RawGraphPin

/-- Every pin names an existing vertex and a state in the fixed domain. -/
def RawPinnedGraphCode.Valid (d : ℕ)
    (raw : RawPinnedGraphCode) : Prop :=
  ∀ pin ∈ raw.2,
    pin.1 < raw.1.val.variableCount ∧ pin.2 < d

/-- A checked graph with in-range singleton pins. -/
abbrev PinnedGraphCode (d : ℕ) :=
  {raw : RawPinnedGraphCode // raw.Valid d}

/-- Construct a checked pinned code from typed pins. -/
def pinnedGraphCodeOfRows {d : ℕ} (source : Code)
    (pins : List (Fin source.val.variableCount × Fin d)) :
    PinnedGraphCode d := by
  let rawPins : List RawGraphPin := pins.map fun pin =>
    (pin.1.val, pin.2.val)
  refine ⟨(source, rawPins), ?_⟩
  intro pin hpin
  obtain ⟨typed, _, rfl⟩ := List.mem_map.mp hpin
  exact ⟨typed.1.isLt, typed.2.isLt⟩

/-- Recover typed pins from the physical row. -/
def PinnedGraphCode.pins {d : ℕ}
    (source : PinnedGraphCode d) :
    List (Fin source.val.1.val.variableCount × Fin d) :=
  source.val.2.attach.map fun pin =>
    (⟨pin.val.1, (source.property pin.val pin.property).1⟩,
      ⟨pin.val.2, (source.property pin.val pin.property).2⟩)

/-- Typed pins survive their physical round trip in their original
order, including duplicates and contradictions. -/
theorem pinnedGraphCodeOfRows_pins {d : ℕ}
    (source : Code)
    (pins : List (Fin source.val.variableCount × Fin d)) :
    (pinnedGraphCodeOfRows source pins).pins = pins := by
  simp [PinnedGraphCode.pins, pinnedGraphCodeOfRows,
    List.attach_map, List.map_map, Function.comp_def]
  calc
    _ = pins.attach.map Subtype.val := by
      apply List.map_congr_left
      intro pin _
      ext <;> rfl
    _ = pins := List.attach_map_subtype_val pins

/-- Reading the typed pins and erasing their range proofs recovers
the exact physical pin row. -/
theorem pinnedGraphCode_pins_raw {d : ℕ}
    (source : PinnedGraphCode d) :
    source.pins.map (fun pin => (pin.1.val, pin.2.val)) =
      source.val.2 := by
  simp [PinnedGraphCode.pins, List.map_map,
    Function.comp_def, List.attach_map_subtype_val]

/-- Graph-matrix evaluation with singleton state pins. The pin row
filters complete assignments without changing edge weights. -/
noncomputable def pinnedGraphValue
    {R : Type*} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R)
    (source : PinnedGraphCode d) : R :=
  ∑ assignment : Fin source.val.1.val.variableCount → Fin d,
    if ExponentPinCompatible source.pins assignment then
      edgeWeight M (edgesOfCode source.val.1) assignment
    else 0

/-- One self-delimiting numeric pin pair. -/
def rawGraphPinBitEncoding : BitEncoding RawGraphPin :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- The graph and complete pin row have a physical product word. -/
noncomputable def rawPinnedGraphCodeBitEncoding :
    BitEncoding RawPinnedGraphCode :=
  prodBitEncoding bitEncoding
    (listBitEncoding rawGraphPinBitEncoding)

/-- Checked source encoding with validation evidence erased. -/
noncomputable def pinnedGraphCodeBitEncoding (d : ℕ) :
    BitEncoding (PinnedGraphCode d) :=
  BitEncoding.restrict rawPinnedGraphCodeBitEncoding
    (RawPinnedGraphCode.Valid d)

/-- The pinned code encoding encodes the underlying raw pinned code. -/
@[simp] theorem pinnedGraphCodeBitEncoding_encode {d : ℕ}
    (source : PinnedGraphCode d) :
    (pinnedGraphCodeBitEncoding d).encode source =
      rawPinnedGraphCodeBitEncoding.encode source.val := rfl

end SymPlGH.Problem.GraphMatrix
