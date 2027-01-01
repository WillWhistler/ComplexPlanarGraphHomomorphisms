module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWMarkedDiagonalInterpolation
public import SymPlGH.Bridge.SingleLeftDynamicBoundaryQuery

/-!
# Physical queries for the marked Guo–Williams diagonal

The source's marked occurrences pay for the number of starter blocks.
The chosen finisher runs on the resulting literal labelled boundary.
Its left binary code replaces every marked occurrence in the host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable (P : Presentation 2) (valueZero valueOne : P.K)

abbrev BooleanCSPCaiFuGWMarkedDiagonalActualQuery.RightCode (palette : Palette P.K 2) :=
  PaletteLabelledOpenBoundary palette (fun _ : Fin 2 => false)
open BooleanCSPCaiFuGWMarkedDiagonalActualQuery

abbrev BooleanCSPCaiFuGWMarkedDiagonalActualQuery.LeftCode :=
  PaletteLabelledOpenBoundary P.palette (fun _ : Fin 2 => true)

abbrev BooleanCSPCaiFuGWMarkedDiagonalActualQuery.rightBits (palette : Palette P.K 2) :
    BitEncoding (RightCode P palette) :=
  paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 2 => false)

abbrev BooleanCSPCaiFuGWMarkedDiagonalActualQuery.leftBits : BitEncoding (LeftCode P) :=
  paletteLabelledOpenBoundaryEncoding P.palette (fun _ : Fin 2 => true)

def install :=
  singleLeftDynamicBoundaryQueryProgram P (guoWilliamsMarkedDiagonalSignature valueZero valueOne) rfl

variable {starterPalette : Palette P.K 2}
  (starter : Program (List Unit) (RightCode P starterPalette)
    (listBitEncoding unitBitEncoding) (rightBits P starterPalette))
  (finisher : Program (ℕ × RightCode P starterPalette) (LeftCode P)
    (prodBitEncoding natBitEncoding (rightBits P starterPalette)) (leftBits P))

/-- Print the complete official query for a selected starter index and
finisher label, including all copies of the same diagonal gadget. -/
def guoWilliamsMarkedDiagonalPhysicalQueryProgram :
    let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
    Program ((PlaneInput Q × ℕ) × ℕ) (PlaneInput P)
      (prodBitEncoding (prodBitEncoding (planeInputBitEncoding Q) natBitEncoding) natBitEncoding)
      (planeInputBitEncoding P) := by
  let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
  let inputBits := planeInputBitEncoding Q
  let labelledBits := prodBitEncoding inputBits natBitEncoding
  let labelled := projectFirst labelledBits natBitEncoding
  let source := (projectFirst inputBits natBitEncoding).comp labelled
  let label := (projectSecond inputBits natBitEncoding).comp labelled
  let index := projectSecond labelledBits natBitEncoding
  let markers := (guoWilliamsMarkedDiagonalStarterMarkersProgram P valueZero valueOne).comp
    (source.fanout index)
  let left := finisher.comp (label.fanout (starter.comp markers))
  exact (install P valueZero valueOne).comp (source.fanout left)

private theorem install_value (u v : P.K)
    (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (circle_free : actual.gadget.shape.circles = 0)
    (table : ∀ x y : Fin 2, actual.sourceValue ![x,y] = guoWilliamsDiagonal u v x y) :
    planarHolantTarget P ((install P valueZero valueOne).run
      (source, PaletteLabelledOpenBoundary.ofBoundary actual)) =
    planarHolantTarget (guoWilliamsMarkedDiagonalPresentation P u v)
      (guoWilliamsMarkedDiagonalReweight P valueZero valueOne u v source) := by
  let old := guoWilliamsMarkedDiagonalSignature valueZero valueOne
  let short := guoWilliamsMarkedDiagonalSignature u v
  let reweighted := guoWilliamsMarkedDiagonalReweight P valueZero valueOne u v source
  let code := PaletteLabelledOpenBoundary.ofBoundary actual
  have same := singleLeftDynamicBoundaryQueryProgram_same_host P old short rfl rfl
    source reweighted rfl code
  change planarHolantTarget P ((singleLeftDynamicBoundaryQueryProgram P old rfl).run (source, code)) = _
  rw [same]
  apply singleLeftDynamicBoundaryQueryProgram_value P short rfl reweighted actual circle_free
  change ∀ ports : Fin 2 → Fin 2, actual.sourceValue ports =
    closedPaletteSignature (P.palette.extend [guoWilliamsMarkedDiagonalSignature u v] []) 2
      (false, P.palette.left.length) (ports ∘ Fin.revPerm)
  intro ports
  have order : (![ports 0, ports 1] : Fin 2 → Fin 2) = ports := by
    funext j
    fin_cases j <;> rfl
  have actualTable : actual.sourceValue ports = guoWilliamsDiagonal u v (ports 0) (ports 1) :=
    congrArg actual.sourceValue order.symm |>.trans (table (ports 0) (ports 1))
  exact actualTable.trans ((guoWilliamsMarkedDiagonalSignature_table u v ports).symm.trans
    (singletonAppendedLeft_closedDecoder P (guoWilliamsMarkedDiagonalSignature u v) ports).symm)

/-- Once the two paid open-boundary machines have their literal
boundary law, this is their exact value on every selected query. -/
theorem guoWilliamsMarkedDiagonalPhysicalQueryProgram_value
    (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
    (label : Fin 3)
    (i : Fin (guoWilliamsStarterBatchWidth (guoWilliamsMarkedDiagonalDegree P.palette source.val)))
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (printed : finisher.run (label.val, starter.run (List.replicate i.val ())) =
      PaletteLabelledOpenBoundary.ofBoundary actual)
    (circle_free : actual.gadget.shape.circles = 0)
    (u v : P.K)
    (table : ∀ x y : Fin 2, actual.sourceValue ![x,y] = guoWilliamsDiagonal u v x y) :
    planarHolantTarget P
      ((guoWilliamsMarkedDiagonalPhysicalQueryProgram P valueZero valueOne starter finisher).run
        ((source, label.val), i.val)) =
    planarHolantTarget (guoWilliamsMarkedDiagonalPresentation P u v)
      (guoWilliamsMarkedDiagonalReweight P valueZero valueOne u v source) := by
  change planarHolantTarget P ((install P valueZero valueOne).run
    (source, finisher.run (label.val, starter.run
      ((guoWilliamsMarkedDiagonalStarterMarkersProgram P valueZero valueOne).run (source, i.val))))) = _
  rw [guoWilliamsMarkedDiagonalStarterMarkersProgram_exact P valueZero valueOne source i, printed]
  exact install_value P valueZero valueOne u v source actual circle_free table

/-- An interpolation entry inherits the left labels of the official
host and the printed finisher. -/
theorem guoWilliamsMarkedDiagonalPhysicalQueryProgram_leftLabels
    (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
    (label : Fin 3)
    (i : Fin (guoWilliamsStarterBatchWidth (guoWilliamsMarkedDiagonalDegree P.palette source.val)))
    (accept : ℕ → Prop)
    (host : ∀ row ∈ source.val.left, accept row.label)
    (gadget : PaletteCodeUsesLabels (fun label => label.1 = false → accept label.2)
      (finisher.run (label.val, starter.run (List.replicate i.val ()))).val) :
    ∀ row ∈ ((guoWilliamsMarkedDiagonalPhysicalQueryProgram P valueZero valueOne starter finisher).run
      ((source, label.val), i.val)).val.left, accept row.label := by
  change ∀ row ∈ ((install P valueZero valueOne).run
    (source, finisher.run (label.val, starter.run
      ((guoWilliamsMarkedDiagonalStarterMarkersProgram P valueZero valueOne).run (source, i.val))))).val.left,
    accept row.label
  rw [guoWilliamsMarkedDiagonalStarterMarkersProgram_exact P valueZero valueOne source i]
  exact singleLeftDynamicBoundaryQueryProgram_leftLabels P _ rfl source _ accept host gadget

end

end SymPlGH.Bridge
