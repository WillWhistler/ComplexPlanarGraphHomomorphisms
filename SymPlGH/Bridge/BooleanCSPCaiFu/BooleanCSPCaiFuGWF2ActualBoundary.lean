module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherPortTensors
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRawHolant
public import SymPlGH.Bridge.Challenge.ChallengePalettePlanarInsertion
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxContraction
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity

/-!
# Degree-three F₂ as an actual planar three-vertex boundary

The upper and lower EQ₃ corollas are joined by one named right binary
`[a,1,b]`. The boundary is ordered upper-left, upper-right,
lower-left, lower-right. Each join uses the certified planar adjacent
boundary operation, so the resulting gadget carries a literal
componentwise outer-plane certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K]

/-- The palette of the generator signature with the bounded copy signatures. -/
def guoWilliamsF2Palette (a b : K) : Palette K 2 :=
  caiFuBoundedCopyPalette
    [caiFuBinaryCoreSignature (fun p : Fin 2 → Fin 2 =>
      guoWilliamsGenerator a b (p 0) (p 1))] 4

/-- The index of the three-copy signature in the palette. -/
def guoWilliamsF2CopyThreeIndex (a b : K) :
    Fin (paletteSide (guoWilliamsF2Palette a b) false).length :=
  ⟨3, by simp [guoWilliamsF2Palette, caiFuBoundedCopyPalette, paletteSide]⟩

/-- The index of the generator signature in the palette. -/
def guoWilliamsF2GeneratorIndex (a b : K) :
    Fin (paletteSide (guoWilliamsF2Palette a b) true).length :=
  ⟨0, by simp [guoWilliamsF2Palette, caiFuBoundedCopyPalette, paletteSide]⟩

/-- The `EQ₃` vertex as a boundary. -/
def guoWilliamsF2EqThree (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 3 => true) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    (guoWilliamsF2Palette a b) false (guoWilliamsF2CopyThreeIndex a b) 3
    (by simp [guoWilliamsF2CopyThreeIndex, guoWilliamsF2Palette,
      caiFuBoundedCopyPalette, paletteSide,
      List.get_eq_getElem, List.getElem_map, List.getElem_range,
      caiFuCopySignature])

/-- The generator edge as a two-port boundary. -/
def guoWilliamsF2GeneratorBoundary (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    (guoWilliamsF2Palette a b) true (guoWilliamsF2GeneratorIndex a b) 2
    (by simp [guoWilliamsF2GeneratorIndex, guoWilliamsF2Palette,
      caiFuBoundedCopyPalette, paletteSide,
      List.get_eq_getElem, caiFuBinaryCoreSignature])

/-- `EQ₃` with a generator edge attached at its last port. -/
def guoWilliamsF2First (a b : K) :=
  (guoWilliamsF2EqThree a b).attachTwoPortAtLast (guoWilliamsF2GeneratorBoundary a b)
    (by decide)

/-- `guoWilliamsF2First` and a further `EQ₃` side by side. -/
def guoWilliamsF2Pair (a b : K) :=
  (guoWilliamsF2First a b).juxtapose (guoWilliamsF2EqThree a b)

/-- The pair with its adjacent ports joined. -/
def guoWilliamsF2Closed (a b : K) :=
  (guoWilliamsF2Pair a b).closeAdjacentCanonical
    (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Degree-three `F₂` as a four-port planar boundary. -/
def guoWilliamsF2ActualBoundary (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true) :=
  (guoWilliamsF2Closed a b).relabelColour (by
    funext i
    fin_cases i <;> decide)

/-- The `EQ₃` corolla of the `F₂` palette has the ternary equality as its value. -/
theorem guoWilliamsF2EqThree_sourceValue (a b : K) :
    (guoWilliamsF2EqThree a b).sourceValue =
      (caiFuCopySignature (F := K) 3).table := by
  funext ports
  rw [guoWilliamsF2EqThree,
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue]
  rfl

/-- The generator boundary of the `F₂` palette has the Guo–Williams generator as its value. -/
theorem guoWilliamsF2GeneratorBoundary_sourceValue (a b : K) :
    (guoWilliamsF2GeneratorBoundary a b).sourceValue =
      fun ports => guoWilliamsGenerator a b (ports 0) (ports 1) := by
  funext ports
  rw [guoWilliamsF2GeneratorBoundary,
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue]
  rfl

/-- The actual degree-three `F₂` boundary has the degree-three port tensor as its value. -/
theorem guoWilliamsF2ActualBoundary_value
    (a b : K) (u v x y : Fin 2) :
    (guoWilliamsF2ActualBoundary a b).sourceValue ![u, v, x, y] =
      guoWilliamsF2PortTensor 3 a b ![u, v] ![x, y] := by
  rw [guoWilliamsF2ActualBoundary, PaletteFormalBoundary.sourceValue_relabelColour,
    guoWilliamsF2Closed, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  simp only [guoWilliamsF2Pair, PaletteFormalBoundary.sourceValue_juxtapose,
    Diagram.HalfEdge.contractBoundaryPair,
    juxtaposeBoundaryTensor]
  have harg1 (z : Fin 2) :
      (Diagram.HalfEdge.extendBoundaryAssignment (5 : Fin 6) (0 : Fin 6)
        (![u, v, x, y] ∘ ⇑(Encoding.FinRemoval.removeTwoEquivOfDistinct
          5 0 (by decide))) z ∘ Fin.castAdd 3) = ![z, u, v] := by
    funext i
    fin_cases i
    · simp [Diagram.HalfEdge.extendBoundaryAssignment]
    · have hm :
        Encoding.FinRemoval.removeTwoEquivOfDistinct
          (5 : Fin 6) (0 : Fin 6) (by decide)
          ⟨1, by decide⟩ = (0 : Fin 4) := Fin.ext rfl
      simp [Diagram.HalfEdge.extendBoundaryAssignment, hm]
    · have hm :
        Encoding.FinRemoval.removeTwoEquivOfDistinct
          (5 : Fin 6) (0 : Fin 6) (by decide)
          ⟨2, by decide⟩ = (1 : Fin 4) := Fin.ext rfl
      simp [Diagram.HalfEdge.extendBoundaryAssignment, hm]
  have harg2 (z : Fin 2) :
      (Diagram.HalfEdge.extendBoundaryAssignment (5 : Fin 6) (0 : Fin 6)
        (![u, v, x, y] ∘ ⇑(Encoding.FinRemoval.removeTwoEquivOfDistinct
          5 0 (by decide))) z ∘ Fin.natAdd 3) = ![x, y, z] := by
    funext i
    fin_cases i
    · have hm : Encoding.FinRemoval.removeTwoEquivOfDistinct
        (5 : Fin 6) (0 : Fin 6) (by decide)
        ⟨3, by decide⟩ = (2 : Fin 4) := Fin.ext rfl
      simp [Diagram.HalfEdge.extendBoundaryAssignment, hm]
    · have hm : Encoding.FinRemoval.removeTwoEquivOfDistinct
        (5 : Fin 6) (0 : Fin 6) (by decide)
        ⟨4, by decide⟩ = (3 : Fin 4) := Fin.ext rfl
      simp [Diagram.HalfEdge.extendBoundaryAssignment, hm]
    · simp [Diagram.HalfEdge.extendBoundaryAssignment]
  simp_rw [harg1, harg2]
  simp only [guoWilliamsF2First, PaletteFormalBoundary.sourceValue_attachTwoPortAtLast]
  simp only [PaletteFormalBoundary.twoPortLastContract, guoWilliamsF2EqThree_sourceValue,
    guoWilliamsF2GeneratorBoundary_sourceValue]
  fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;>
    simp [caiFuCopySignature, guoWilliamsF2PortTensor,
      guoWilliamsGenerator, funext_iff, Fin.forall_fin_succ]

end SymPlGH.Bridge
