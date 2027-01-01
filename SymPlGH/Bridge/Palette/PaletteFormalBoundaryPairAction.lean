module

public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
public import SymPlGH.Bridge.OuterPairContractionKernel
public import SymPlGH.Bridge.Group.GroupActualInversionCircleFree
public import SymPlGH.Bridge.ActualLabelledTraceClosureCertificates
public import SymPlGH.Bridge.ActualLabelledVerticalFoldMachine

/-!
# Ordered two-port contraction of a four-port boundary

Juxtapose a same-shore two-port boundary with a four-port block.
Two wrap closures consume exactly the block's last two ports, leaving
the first two in order.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFormalBoundary

open SymPlGH.Statement SymPlGH.Diagram.HalfEdge
open scoped Matrix

variable {K : Type} [Field K] {d : ℕ} {palette : Palette K d}
variable {inputShore outputShore : Bool}

def pairActionFirst
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore)) :=
  (source.juxtapose block).closeAdjacentCanonical
    (5 : Fin 6) (0 : Fin 6) (4 : Fin 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by cases inputShore <;> cases outputShore <;> decide)

/-- Contract the last two opposite-shore ports against the source
boundary, leaving the first two block ports in their physical order. -/
def applyLastPair
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => outputShore) :=
  ((pairActionFirst block source).closeAdjacentCanonical
    (3 : Fin 4) (0 : Fin 4) (2 : Fin 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by cases inputShore <;> cases outputShore <;> decide)).relabelColour (by
      funext i
      fin_cases i <;> rfl)

private theorem sourceValue_pairActionFirst
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore))
    (v x y z : Fin d) :
    (pairActionFirst block source).sourceValue ![v, x, y, z] =
      ∑ u : Fin d, source.sourceValue ![u, v] * block.sourceValue ![x, y, z, u] := by
  rw [pairActionFirst, sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (source.juxtapose block).sourceValue
    (wrapPairFirst 4) (wrapPairSecond 4)
    (![v,x,y,z] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (wrapPairFirst 4) (wrapPairSecond 4) (wrapPair_distinct 4)) = _
  rw [wrapPair_contract_value]
  simp only [sourceValue_juxtapose, juxtaposeBoundaryTensor]
  have first (u : Fin d) : Fin.cons u (Fin.snoc ![v,x,y,z] u) ∘ Fin.castAdd 4 = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have second (u : Fin d) : Fin.cons u (Fin.snoc ![v,x,y,z] u) ∘ Fin.natAdd 2 = ![x,y,z,u] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [first, second]

/-- Exact ordered contraction. The consumed pair appears in reverse
order at the block's last two physical ports. -/
theorem sourceValue_applyLastPair
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore))
    (x y : Fin d) :
    (block.applyLastPair source).sourceValue ![x, y] =
      ∑ u : Fin d, ∑ v : Fin d, source.sourceValue ![u, v] * block.sourceValue ![x, y, v, u] := by
  rw [applyLastPair, sourceValue_relabelColour, sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (pairActionFirst block source).sourceValue
    (wrapPairFirst 2) (wrapPairSecond 2)
    (![x,y] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (wrapPairFirst 2) (wrapPairSecond 2) (wrapPair_distinct 2)) = _
  rw [wrapPair_contract_value]
  have expanded (v : Fin d) : Fin.cons v (Fin.snoc ![x,y] v) = ![v,x,y,v] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [expanded, sourceValue_pairActionFirst]
  rw [Finset.sum_comm]

/-- The pair action creates no free circles when the supplied four-port
block has physical vertex ends. A uniform source shore supplies its
own vertex-end property. -/
theorem applyLastPair_circles
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore))
    (blockEnded : block.gadget.shape.BoundaryVertexEnded) :
    (block.applyLastPair source).gadget.shape.circles =
      source.gadget.shape.circles + block.gadget.shape.circles := by
  let both := source.juxtapose block
  have bothEnded : both.gadget.shape.BoundaryVertexEnded :=
    source.juxtapose_boundaryVertexEnded block source.uniform_boundaryVertexEnded blockEnded
  have firstEnded : (pairActionFirst block source).gadget.shape.BoundaryVertexEnded := by
    unfold pairActionFirst
    exact closeAdjacentCanonical_boundaryVertexEnded _ _ _ _ _ _ _ _ _ _ bothEnded
  unfold applyLastPair
  rw [relabelColour_circles, closeAdjacentCanonical_circles_of_boundaryVertexEnded _ _ _ _ _ _ _ _ _ _ firstEnded]
  unfold pairActionFirst
  rw [closeAdjacentCanonical_circles_of_boundaryVertexEnded _ _ _ _ _ _ _ _ _ _ bothEnded]
  rfl

/-- The size of a pair action grows by at most the size of its fixed block. -/
theorem applyLastPair_itemCount_le
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore)) :
    (block.applyLastPair source).gadget.itemCount ≤
      source.gadget.itemCount + block.gadget.itemCount := by
  unfold applyLastPair
  rw [itemCount_relabelColour]
  calc
    _ ≤ (pairActionFirst block source).gadget.itemCount :=
      itemCount_closeAdjacentCanonical_le _ _ _ _ _ _ _ _ _ _
    _ ≤ (source.juxtapose block).gadget.itemCount := by
      unfold pairActionFirst
      exact itemCount_closeAdjacentCanonical_le _ _ _ _ _ _ _ _ _ _
    _ = _ := itemCount_juxtapose source block

open SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev PaletteFormalBoundaryPairAction.Code := LabelledCode (fun _ => Bool × ℕ)
open PaletteFormalBoundaryPairAction
abbrev PaletteFormalBoundaryPairAction.CodeBits := closedLabelledRawBackedBitEncoding
abbrev RawWords := RawShapeCode × List (List Bool)
abbrev RawWordsBits := prodBitEncoding RawShapeCode.bitEncoding (listBitEncoding bitstringEncoding)

noncomputable def fixedRawPairClosure (first second : ℕ) :
    Program RawWords RawWords RawWordsBits RawWordsBits :=
  paletteLabelPairClosureProgram.comp ((Program.identity RawWordsBits).fanout
    (constant RawWordsBits (prodBitEncoding natBitEncoding natBitEncoding) (first, second)))

/-- Source-paid labelled juxtaposition and the two adjacent wrap
closures. Both complete supplied label rows are preserved. -/
noncomputable def rawApplyLastPairProgram :
    Program (Code × Code) RawWords (prodBitEncoding CodeBits CodeBits) RawWordsBits :=
  (fixedRawPairClosure 3 0).comp
    ((fixedRawPairClosure 5 0).comp (paletteLabelRawWordsProgram.comp paletteLabelJuxtaposeProgram))

private theorem rawActualPairClosure_value {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) (first second : Fin n)
    (different : first ≠ second)
    (opposite : diagram.cert.boundaryColour (diagram.gadget.codePort first) ≠
      diagram.cert.boundaryColour (diagram.gadget.codePort second)) :
    paletteLabelPairClosureProgram.run
      (paletteLabelRawWords diagram.cert.labelledCode, (first.val, second.val)) =
      paletteLabelRawWords (diagram.cert.closePair first second different opposite).labelledCode := by
  have exactClosure := paletteLabelPairClosureProgram_run diagram.cert.labelledCode diagram.gadget.wellFormed
    (diagram.gadget.codePort first) (diagram.gadget.codePort second)
    (diagram.gadget.codePort_ne different)
  rw [PaletteFlagGadget.codePort_val, PaletteFlagGadget.codePort_val] at exactClosure
  rw [PaletteFlagGadget.closePair_labelledCode]
  exact exactClosure

private theorem rawFirstClosure_value
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore)) :
    (fixedRawPairClosure 5 0).run (paletteLabelRawWords (source.juxtapose block).cert.labelledCode) =
      paletteLabelRawWords (pairActionFirst block source).cert.labelledCode := by
  let both := source.juxtapose block
  change paletteLabelPairClosureProgram.run
    (paletteLabelRawWords both.cert.labelledCode, ((5 : Fin 6).val, (0 : Fin 6).val)) = _
  rw [pairActionFirst, closeAdjacentCanonical_labelledCode]
  exact rawActualPairClosure_value both 5 0 _ _

private theorem rawSecondClosure_value
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore)) :
    (fixedRawPairClosure 3 0).run (paletteLabelRawWords (pairActionFirst block source).cert.labelledCode) =
      paletteLabelRawWords (block.applyLastPair source).cert.labelledCode := by
  let once := pairActionFirst block source
  change paletteLabelPairClosureProgram.run
    (paletteLabelRawWords once.cert.labelledCode, ((3 : Fin 4).val, (0 : Fin 4).val)) = _
  rw [applyLastPair, relabelColour_labelledCode, closeAdjacentCanonical_labelledCode]
  exact rawActualPairClosure_value once 3 0 _ _

/-- The complete numeric output is the exact labelled code of the
physical planar pair action. -/
theorem rawApplyLastPairProgram_exact
    (block : PaletteFormalBoundary palette ![outputShore, outputShore, !inputShore, !inputShore])
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => inputShore)) :
    rawApplyLastPairProgram.run (source.cert.labelledCode, block.cert.labelledCode) =
      paletteLabelRawWords (block.applyLastPair source).cert.labelledCode := by
  change (fixedRawPairClosure 3 0).run ((fixedRawPairClosure 5 0).run
    (paletteLabelRawWords (paletteLabelJuxtaposeProgram.run (source.cert.labelledCode, block.cert.labelledCode)))) = _
  have joined : paletteLabelJuxtaposeProgram.run (source.cert.labelledCode, block.cert.labelledCode) =
      (source.juxtapose block).cert.labelledCode :=
    paletteLabelJuxtaposeProgram_actual_run source.cert block.cert
  rw [joined, rawFirstClosure_value, rawSecondClosure_value]

end SymPlGH.Bridge.PaletteFormalBoundary
