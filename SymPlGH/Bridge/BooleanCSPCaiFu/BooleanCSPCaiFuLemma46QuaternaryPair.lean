module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46TernaryBase
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.ActualLabelledTraceClosureCertificates
public import SymPlGH.Bridge.ActualLabelledVerticalFoldMachine

/-!
# Ordered two-copy quaternary contraction in Cai–Fu Lemma 4.6

Two all-right four-port boundaries and two actual left equality
wires are placed cyclically. Four adjacent closures leave the four
external right ports in the original order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval
open scoped BigOperators

variable {K : Type} [Field K] {palette : Palette K 2}

def qpairWord12 : Fin 12 → Bool :=
  ![false,false,false,false,true,true,false,false,false,false,true,true]
def qpairWord10 : Fin 10 → Bool :=
  ![false,false,false,true,false,false,false,false,true,true]
def qpairWord8 : Fin 8 → Bool :=
  ![false,false,false,false,false,false,true,true]
def qpairWord6 : Fin 6 → Bool :=
  ![false,false,false,false,false,true]

theorem qpair_initialWord :
    Fin.append
      (Fin.append
        (Fin.append (fun _ : Fin 4 => false) (fun _ : Fin 2 => true))
        (fun _ : Fin 4 => false))
      (fun _ : Fin 2 => true) = qpairWord12 := by
  funext port
  fin_cases port <;> decide

theorem qpair_word10 :
    PaletteFormalBoundary.deleteBoundaryWord qpairWord12
      (3 : Fin 12) 4 (by decide) = qpairWord10 := by
  funext port
  fin_cases port <;> decide

theorem qpair_word8 :
    PaletteFormalBoundary.deleteBoundaryWord qpairWord10
      (3 : Fin 10) 4 (by decide) = qpairWord8 := by
  funext port
  fin_cases port <;> decide

theorem qpair_word6 :
    PaletteFormalBoundary.deleteBoundaryWord qpairWord8
      (5 : Fin 8) 6 (by decide) = qpairWord6 := by
  funext port
  fin_cases port <;> decide

theorem qpair_word4 :
    PaletteFormalBoundary.deleteBoundaryWord qpairWord6
      (5 : Fin 6) 0 (by decide) = (fun _ : Fin 4 => false) := by
  funext port
  fin_cases port <;> decide

def qpairRotatedSource
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  (source.rotateN 1).relabelColour (caiFuAllNegative_rotateWord 1 4)

private theorem qpairRotatedSource_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (a b c d : Fin 2) :
    (qpairRotatedSource source).sourceValue ![a,b,c,d] =
      source.sourceValue ![b,c,d,a] := by
  rw [qpairRotatedSource, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  congr 1
  funext i
  fin_cases i <;> rfl

def qpairJoined
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette qpairWord12 :=
  ((((qpairRotatedSource first).juxtapose wireA).juxtapose
    (qpairRotatedSource second)).juxtapose wireB).relabelColour qpair_initialWord

def qpairFirst
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette qpairWord10 :=
  ((qpairJoined first second wireA wireB).closeAdjacentCanonical
    (3 : Fin 12) 4 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).relabelColour qpair_word10

def qpairSecond
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette qpairWord8 :=
  ((qpairFirst first second wireA wireB).closeAdjacentCanonical
    (3 : Fin 10) 4 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).relabelColour qpair_word8

def qpairThird
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette qpairWord6 :=
  ((qpairSecond first second wireA wireB).closeAdjacentCanonical
    (5 : Fin 8) 6 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).relabelColour qpair_word6

/-- Two-copy pair contraction as an actual all-right planar four-port
boundary, preserving the external order. -/
def caiFuLemma46QuaternaryPair
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  ((qpairThird first second wireA wireB).closeAdjacentCanonical
    (5 : Fin 6) 0 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).relabelColour qpair_word4

private theorem qpairRelabel_gadget {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

private theorem qpairJoined_gadget
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (qpairJoined first second wireA wireB).gadget =
      (((first.gadget.rotateExternal.juxtapose wireA.gadget).juxtapose
        second.gadget.rotateExternal).juxtapose wireB.gadget) := by
  simp only [qpairJoined, qpairRelabel_gadget,
    PaletteFormalBoundary.juxtapose, qpairRotatedSource,
    PaletteFormalBoundary.rotateN_succ,
    PaletteFormalBoundary.rotateN_zero]
  rfl

private theorem qpairFirst_gadget
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (qpairFirst first second wireA wireB).gadget =
      (qpairJoined first second wireA wireB).gadget.closePair
        (3 : Fin 12) 4 (by decide) := by
  simp only [qpairFirst, PaletteFormalBoundary.closeAdjacentCanonical,
    PaletteFormalBoundary.closeAdjacent, qpairRelabel_gadget]

private theorem qpairSecond_gadget
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (qpairSecond first second wireA wireB).gadget =
      (qpairFirst first second wireA wireB).gadget.closePair
        (3 : Fin 10) 4 (by decide) := by
  simp only [qpairSecond, PaletteFormalBoundary.closeAdjacentCanonical,
    PaletteFormalBoundary.closeAdjacent, qpairRelabel_gadget]

private theorem qpairThird_gadget
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (qpairThird first second wireA wireB).gadget =
      (qpairSecond first second wireA wireB).gadget.closePair
        (5 : Fin 8) 6 (by decide) := by
  simp only [qpairThird, PaletteFormalBoundary.closeAdjacentCanonical,
    PaletteFormalBoundary.closeAdjacent, qpairRelabel_gadget]

/-- The literal raw gadget behind the four-port pair operation. This
readout makes its four private intermediate closures available to a
standard-machine printer without exposing their colour-word proofs. -/
theorem caiFuLemma46QuaternaryPair_gadget
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (caiFuLemma46QuaternaryPair first second wireA wireB).gadget =
      ((((((first.gadget.rotateExternal.juxtapose wireA.gadget).juxtapose
          second.gadget.rotateExternal).juxtapose wireB.gadget).closePair
        (3 : Fin 12) 4 (by decide)).closePair
        (3 : Fin 10) 4 (by decide)).closePair
        (5 : Fin 8) 6 (by decide)).closePair
        (5 : Fin 6) 0 (by decide) := by
  simp only [caiFuLemma46QuaternaryPair,
    PaletteFormalBoundary.closeAdjacentCanonical,
    PaletteFormalBoundary.closeAdjacent, qpairRelabel_gadget,
    qpairThird_gadget, qpairSecond_gadget, qpairFirst_gadget,
    qpairJoined_gadget]

private theorem qpairJoined_labelledCode
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (qpairJoined first second wireA wireB).cert.labelledCode =
      SymPlGH.Diagram.LabelledCode.disjointUnionDependent
        (SymPlGH.Diagram.LabelledCode.disjointUnionDependent
          (SymPlGH.Diagram.LabelledCode.disjointUnionDependent
            first.rotate.cert.labelledCode wireA.cert.labelledCode)
          second.rotate.cert.labelledCode)
        wireB.cert.labelledCode := by
  unfold qpairJoined
  rw [PaletteFormalBoundary.relabelColour_labelledCode]
  rfl

private theorem qpairFirst_labelledCode
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (qpairFirst first second wireA wireB).cert.labelledCode =
      ((qpairJoined first second wireA wireB).cert.closePair
        (3 : Fin 12) 4 (by decide)
        ((qpairJoined first second wireA wireB).boundaryColour_ne_of_word_ne
          3 4 (by decide))).labelledCode := by
  unfold qpairFirst
  rw [PaletteFormalBoundary.relabelColour_labelledCode,
    PaletteFormalBoundary.closeAdjacentCanonical_labelledCode]

private theorem qpairSecond_labelledCode
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (qpairSecond first second wireA wireB).cert.labelledCode =
      ((qpairFirst first second wireA wireB).cert.closePair
        (3 : Fin 10) 4 (by decide)
        ((qpairFirst first second wireA wireB).boundaryColour_ne_of_word_ne
          3 4 (by decide))).labelledCode := by
  unfold qpairSecond
  rw [PaletteFormalBoundary.relabelColour_labelledCode,
    PaletteFormalBoundary.closeAdjacentCanonical_labelledCode]

private theorem qpairThird_labelledCode
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (qpairThird first second wireA wireB).cert.labelledCode =
      ((qpairSecond first second wireA wireB).cert.closePair
        (5 : Fin 8) 6 (by decide)
        ((qpairSecond first second wireA wireB).boundaryColour_ne_of_word_ne
          5 6 (by decide))).labelledCode := by
  unfold qpairThird
  rw [PaletteFormalBoundary.relabelColour_labelledCode,
    PaletteFormalBoundary.closeAdjacentCanonical_labelledCode]

private theorem qpairFinal_labelledCode
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (caiFuLemma46QuaternaryPair first second wireA wireB).cert.labelledCode =
      ((qpairThird first second wireA wireB).cert.closePair
        (5 : Fin 6) 0 (by decide)
        ((qpairThird first second wireA wireB).boundaryColour_ne_of_word_ne
          5 0 (by decide))).labelledCode := by
  unfold caiFuLemma46QuaternaryPair
  rw [PaletteFormalBoundary.relabelColour_labelledCode,
    PaletteFormalBoundary.closeAdjacentCanonical_labelledCode]

open SymPlGH.Diagram SymPlGH.Complexity.Structured

abbrev QPairCode := LabelledCode (fun _ => Bool × ℕ)
abbrev QPairCodeBits := closedLabelledRawBackedBitEncoding
abbrev QPairRawWords := RawShapeCode × List (List Bool)
abbrev QPairRawWordsBits :=
  prodBitEncoding RawShapeCode.bitEncoding (listBitEncoding bitstringEncoding)

noncomputable def qpairFixedRawClosure (first second : ℕ) :
    Program QPairRawWords QPairRawWords QPairRawWordsBits QPairRawWordsBits :=
  paletteLabelPairClosureProgram.comp
    ((Program.identity QPairRawWordsBits).fanout
      (constant QPairRawWordsBits
        (prodBitEncoding natBitEncoding natBitEncoding) (first, second)))

/-- The public-label TM2 step prints the entire physical two-copy
pair contraction. Its input is the variable first copy; the other
three actual resources are fixed program constants. -/
noncomputable def caiFuFourPairLabelStepRawProgram
    (second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    Program QPairCode QPairRawWords QPairCodeBits QPairRawWordsBits := by
  let C := QPairCodeBits
  let rotated := paletteLabelRotateProgram.comp (Program.identity C)
  let capA := constant C C wireA.cert.labelledCode
  let joinedA := paletteLabelJuxtaposeProgram.comp (rotated.fanout capA)
  let secondFixed := constant C C second.rotate.cert.labelledCode
  let joinedB := paletteLabelJuxtaposeProgram.comp
    (joinedA.fanout secondFixed)
  let capB := constant C C wireB.cert.labelledCode
  let joinedC := paletteLabelJuxtaposeProgram.comp (joinedB.fanout capB)
  exact (qpairFixedRawClosure 5 0).comp
    ((qpairFixedRawClosure 5 6).comp
      ((qpairFixedRawClosure 3 4).comp
        ((qpairFixedRawClosure 3 4).comp
          (paletteLabelRawWordsProgram.comp joinedC))))

private theorem qpairFixedRawClosure_actual
    {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (first second : Fin n) (different : first ≠ second)
    (opposite : word first ≠ word second) :
    (qpairFixedRawClosure first.val second.val).run
        (paletteLabelRawWords diagram.cert.labelledCode) =
      paletteLabelRawWords
        (diagram.cert.closePair first second different
          (diagram.boundaryColour_ne_of_word_ne first second opposite)).labelledCode := by
  change paletteLabelPairClosureProgram.run
    (paletteLabelRawWords diagram.cert.labelledCode,
      (first.val, second.val)) = _
  have exactClosure := paletteLabelPairClosureProgram_run
    diagram.cert.labelledCode diagram.gadget.wellFormed
    (diagram.gadget.codePort first) (diagram.gadget.codePort second)
    (diagram.gadget.codePort_ne different)
  rw [PaletteFlagGadget.codePort_val, PaletteFlagGadget.codePort_val] at exactClosure
  rw [PaletteFlagGadget.closePair_labelledCode]
  exact exactClosure

/-- Exact public words for one physical four-port pair contraction,
with all chosen shore/index palette labels retained. -/
theorem caiFuFourPairLabelStepRawProgram_exact
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (caiFuFourPairLabelStepRawProgram second wireA wireB).run
        first.cert.labelledCode =
      paletteLabelRawWords
        (caiFuLemma46QuaternaryPair first second wireA wireB).cert.labelledCode := by
  change (qpairFixedRawClosure 5 0).run
    ((qpairFixedRawClosure 5 6).run
      ((qpairFixedRawClosure 3 4).run
        ((qpairFixedRawClosure 3 4).run
          (paletteLabelRawWords
            (paletteLabelJuxtaposeProgram.run
              (paletteLabelJuxtaposeProgram.run
                (paletteLabelJuxtaposeProgram.run
                  (paletteLabelRotateProgram.run first.cert.labelledCode,
                    wireA.cert.labelledCode),
                second.rotate.cert.labelledCode),
              wireB.cert.labelledCode)))))) = _
  have rotated : paletteLabelRotateProgram.run first.cert.labelledCode =
      first.rotate.cert.labelledCode :=
    paletteLabelRotateProgram_actual_run first.cert
  rw [rotated]
  simp only [paletteLabelJuxtaposeProgram_run]
  rw [← qpairJoined_labelledCode first second wireA wireB]
  have firstStep : (qpairFixedRawClosure 3 4).run
      (paletteLabelRawWords (qpairJoined first second wireA wireB).cert.labelledCode) =
      paletteLabelRawWords
        ((qpairJoined first second wireA wireB).cert.closePair
          (3 : Fin 12) 4 (by decide)
          ((qpairJoined first second wireA wireB).boundaryColour_ne_of_word_ne
            3 4 (by decide))).labelledCode := by
    simpa using qpairFixedRawClosure_actual
      (qpairJoined first second wireA wireB) (3 : Fin 12) 4
      (by decide) (by decide)
  rw [firstStep]
  rw [← qpairFirst_labelledCode first second wireA wireB]
  have secondStep : (qpairFixedRawClosure 3 4).run
      (paletteLabelRawWords (qpairFirst first second wireA wireB).cert.labelledCode) =
      paletteLabelRawWords
        ((qpairFirst first second wireA wireB).cert.closePair
          (3 : Fin 10) 4 (by decide)
          ((qpairFirst first second wireA wireB).boundaryColour_ne_of_word_ne
            3 4 (by decide))).labelledCode := by
    simpa using qpairFixedRawClosure_actual
      (qpairFirst first second wireA wireB) (3 : Fin 10) 4
      (by decide) (by decide)
  rw [secondStep]
  rw [← qpairSecond_labelledCode first second wireA wireB]
  have thirdStep : (qpairFixedRawClosure 5 6).run
      (paletteLabelRawWords (qpairSecond first second wireA wireB).cert.labelledCode) =
      paletteLabelRawWords
        ((qpairSecond first second wireA wireB).cert.closePair
          (5 : Fin 8) 6 (by decide)
          ((qpairSecond first second wireA wireB).boundaryColour_ne_of_word_ne
            5 6 (by decide))).labelledCode := by
    simpa using qpairFixedRawClosure_actual
      (qpairSecond first second wireA wireB) (5 : Fin 8) 6
      (by decide) (by decide)
  rw [thirdStep]
  rw [← qpairThird_labelledCode first second wireA wireB]
  have finalStep : (qpairFixedRawClosure 5 0).run
      (paletteLabelRawWords (qpairThird first second wireA wireB).cert.labelledCode) =
      paletteLabelRawWords
        ((qpairThird first second wireA wireB).cert.closePair
          (5 : Fin 6) 0 (by decide)
          ((qpairThird first second wireA wireB).boundaryColour_ne_of_word_ne
            5 0 (by decide))).labelledCode := by
    simpa using qpairFixedRawClosure_actual
      (qpairThird first second wireA wireB) (5 : Fin 6) 0
      (by decide) (by decide)
  rw [finalStep]
  rw [← qpairFinal_labelledCode first second wireA wireB]

private theorem qpairFirst_extended
    (outer : Fin 10 → Fin 2) (a : Fin 2) :
    extendBoundaryAssignment (3 : Fin 12) 4
      (outer ∘ removeTwoEquivOfDistinct
        (3 : Fin 12) 4 (by decide)) a =
      ![outer 0,outer 1,outer 2,a,a,outer 3,outer 4,
        outer 5,outer 6,outer 7,outer 8,outer 9] := by
  funext i
  fin_cases i <;>
    simp [extendBoundaryAssignment, removeTwoEquivOfDistinct] <;> congr 1

private theorem qpairJoined_value
    (first second : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 10 → Fin 2) (a : Fin 2) :
    (qpairJoined first second wireA wireB).sourceValue
      ![outer 0,outer 1,outer 2,a,a,outer 3,outer 4,
        outer 5,outer 6,outer 7,outer 8,outer 9] =
      ((first.sourceValue ![outer 1,outer 2,a,outer 0] *
          wireA.sourceValue ![a,outer 3]) *
        second.sourceValue ![outer 5,outer 6,outer 7,outer 4]) *
        wireB.sourceValue ![outer 8,outer 9] := by
  let tuple : Fin 12 → Fin 2 :=
    ![outer 0,outer 1,outer 2,a,a,outer 3,outer 4,
      outer 5,outer 6,outer 7,outer 8,outer 9]
  have hA : (((tuple ∘ Fin.castAdd 2) ∘ Fin.castAdd 4) ∘
      Fin.castAdd 2) = ![outer 0,outer 1,outer 2,a] := by
    funext i
    fin_cases i <;> rfl
  have hB : (((tuple ∘ Fin.castAdd 2) ∘ Fin.castAdd 4) ∘
      Fin.natAdd 4) = ![a,outer 3] := by
    funext i
    fin_cases i <;> rfl
  have hC : ((tuple ∘ Fin.castAdd 2) ∘ Fin.natAdd 6) =
      ![outer 4,outer 5,outer 6,outer 7] := by
    funext i
    fin_cases i <;> rfl
  have hD : tuple ∘ Fin.natAdd 10 = ![outer 8,outer 9] := by
    funext i
    fin_cases i <;> rfl
  simp only [qpairJoined,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]
  change (qpairRotatedSource first).sourceValue
      (((tuple ∘ Fin.castAdd 2) ∘ Fin.castAdd 4) ∘ Fin.castAdd 2) *
    wireA.sourceValue
      (((tuple ∘ Fin.castAdd 2) ∘ Fin.castAdd 4) ∘ Fin.natAdd 4) *
    (qpairRotatedSource second).sourceValue
      ((tuple ∘ Fin.castAdd 2) ∘ Fin.natAdd 6) *
    wireB.sourceValue (tuple ∘ Fin.natAdd 10) = _
  rw [hA,hB,hC,hD,qpairRotatedSource_value,qpairRotatedSource_value]

private theorem qpairFirst_value
    (first second : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 10 → Fin 2) :
    (qpairFirst first second wireA wireB).sourceValue outer =
      ∑ a : Fin 2,
        ((first.sourceValue ![outer 1,outer 2,a,outer 0] *
            wireA.sourceValue ![a,outer 3]) *
          second.sourceValue ![outer 5,outer 6,outer 7,outer 4]) *
          wireB.sourceValue ![outer 8,outer 9] := by
  unfold qpairFirst
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro a _
  rw [qpairFirst_extended]
  exact qpairJoined_value first second wireA wireB outer a

private theorem qpairSecond_extended
    (outer : Fin 8 → Fin 2) (y : Fin 2) :
    extendBoundaryAssignment (3 : Fin 10) 4
      (outer ∘ removeTwoEquivOfDistinct
        (3 : Fin 10) 4 (by decide)) y =
      ![outer 0,outer 1,outer 2,y,y,outer 3,outer 4,
        outer 5,outer 6,outer 7] := by
  funext i
  fin_cases i <;>
    simp [extendBoundaryAssignment, removeTwoEquivOfDistinct] <;> congr 1

private theorem qpairSecond_value
    (first second : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 8 → Fin 2) :
    (qpairSecond first second wireA wireB).sourceValue outer =
      ∑ y : Fin 2, ∑ a : Fin 2,
        ((first.sourceValue ![outer 1,outer 2,a,outer 0] *
            wireA.sourceValue ![a,y]) *
          second.sourceValue ![outer 3,outer 4,outer 5,y]) *
          wireB.sourceValue ![outer 6,outer 7] := by
  unfold qpairSecond
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro y _
  rw [qpairSecond_extended, qpairFirst_value]
  rfl

private theorem qpairThird_extended
    (outer : Fin 6 → Fin 2) (z : Fin 2) :
    extendBoundaryAssignment (5 : Fin 8) 6
      (outer ∘ removeTwoEquivOfDistinct
        (5 : Fin 8) 6 (by decide)) z =
      ![outer 0,outer 1,outer 2,outer 3,outer 4,z,z,outer 5] := by
  funext i
  fin_cases i <;>
    simp [extendBoundaryAssignment, removeTwoEquivOfDistinct] <;> congr 1

private theorem qpairThird_value
    (first second : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 6 → Fin 2) :
    (qpairThird first second wireA wireB).sourceValue outer =
      ∑ z : Fin 2, ∑ y : Fin 2, ∑ a : Fin 2,
        ((first.sourceValue ![outer 1,outer 2,a,outer 0] *
            wireA.sourceValue ![a,y]) *
          second.sourceValue ![outer 3,outer 4,z,y]) *
          wireB.sourceValue ![z,outer 5] := by
  unfold qpairThird
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro z _
  rw [qpairThird_extended, qpairSecond_value]
  rfl

private theorem qpairFinal_extended
    (outer : Fin 4 → Fin 2) (w : Fin 2) :
    extendBoundaryAssignment (5 : Fin 6) 0
      (outer ∘ removeTwoEquivOfDistinct
        (5 : Fin 6) 0 (by decide)) w =
      ![w,outer 0,outer 1,outer 2,outer 3,w] := by
  funext i
  fin_cases i <;>
    simp [extendBoundaryAssignment, removeTwoEquivOfDistinct] <;> congr 1

/-- Literal table of the four physical closures, before using the
unit equality laws. The nested order is the planar closing order. -/
theorem caiFuLemma46QuaternaryPair_value
    (first second : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (outer : Fin 4 → Fin 2) :
    (caiFuLemma46QuaternaryPair first second wireA wireB).sourceValue outer =
      ∑ w : Fin 2, ∑ z : Fin 2, ∑ y : Fin 2, ∑ a : Fin 2,
        ((first.sourceValue ![outer 0,outer 1,a,w] *
            wireA.sourceValue ![a,y]) *
          second.sourceValue ![outer 2,outer 3,z,y]) *
          wireB.sourceValue ![z,w] := by
  unfold caiFuLemma46QuaternaryPair
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro w _
  rw [qpairFinal_extended, qpairThird_value]
  rfl

/-- Unit left equality wires collapse the four physical sums to the
crossed two-copy contraction used in Lemma 4.6. The two source copies
may be distinct; no symmetry or coefficient premise is needed. -/
theorem caiFuLemma46QuaternaryPair_copyValue
    (first second : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (hwireA : ∀ a b : Fin 2,
      wireA.sourceValue ![a,b] = if a = b then 1 else 0)
    (hwireB : ∀ a b : Fin 2,
      wireB.sourceValue ![a,b] = if a = b then 1 else 0)
    (outer : Fin 4 → Fin 2) :
    (caiFuLemma46QuaternaryPair first second wireA wireB).sourceValue outer =
      ∑ w : Fin 2, ∑ a : Fin 2,
        first.sourceValue ![outer 0,outer 1,a,w] *
          second.sourceValue ![outer 2,outer 3,w,a] := by
  rw [caiFuLemma46QuaternaryPair_value]
  simp_rw [hwireA, hwireB]
  simp

/-- Cap the first external port of the two-copy boundary at zero.
This is the three-port child used in the dimension-three case. -/
def caiFuLemma46QuaternaryZeroChild
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 3 => false) :=
  caiFuActualFirstZeroCap 2
    (caiFuLemma46QuaternaryPair source source wireA wireB) pin

/-- With identity wires and a pin supported on `0`, the zero child at `![x₂, x₃, x₄]` is `∑ b, ∑ a,
    source ![0, x₂, a, b] * source ![x₃, x₄, b, a]`. -/
theorem caiFuLemma46QuaternaryZeroChild_value
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (hwireA : ∀ a b : Fin 2,
      wireA.sourceValue ![a,b] = if a = b then 1 else 0)
    (hwireB : ∀ a b : Fin 2,
      wireB.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (x₂ x₃ x₄ : Fin 2) :
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![x₂,x₃,x₄] =
      ∑ b : Fin 2, ∑ a : Fin 2,
        source.sourceValue ![0,x₂,a,b] *
          source.sourceValue ![x₃,x₄,b,a] := by
  rw [caiFuLemma46QuaternaryZeroChild,
    caiFuActualFirstZeroCap_value 2 _ pin pinValue]
  have hword : Fin.cons (0 : Fin 2) ![x₂,x₃,x₄] = ![0,x₂,x₃,x₄] := by
    funext i
    fin_cases i <;> rfl
  rw [hword]
  exact caiFuLemma46QuaternaryPair_copyValue source source wireA wireB
    hwireA hwireB _

/-- The four even entries of the capped child with one common source
scale. The two-copy contraction charges its square. -/
theorem caiFuLemma46QuaternaryZeroChild_scaledEvenEntries
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (hwireA : ∀ a b : Fin 2,
      wireA.sourceValue ![a,b] = if a = b then 1 else 0)
    (hwireB : ∀ a b : Fin 2,
      wireB.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (scale A B C D E : K)
    (h0000 : source.sourceValue ![0,0,0,0] = scale)
    (h0011 : source.sourceValue ![0,0,1,1] = scale)
    (h0101 : source.sourceValue ![0,1,0,1] = scale * A)
    (h0110 : source.sourceValue ![0,1,1,0] = scale * B)
    (h1001 : source.sourceValue ![1,0,0,1] = scale * C)
    (h1010 : source.sourceValue ![1,0,1,0] = scale * D)
    (h1100 : source.sourceValue ![1,1,0,0] = scale)
    (h1111 : source.sourceValue ![1,1,1,1] = scale * E)
    (even : ∀ word : Fin 4 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![0,0,0] = scale ^ 2 * 2 ∧
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![0,1,1] = scale ^ 2 * (1 + E) ∧
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![1,0,1] = scale ^ 2 * (2 * A * B) ∧
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![1,1,0] = scale ^ 2 * (A * D + B * C) := by
  have h0001 : source.sourceValue ![0,0,0,1] = 0 := even _ (by decide)
  have h0010 : source.sourceValue ![0,0,1,0] = 0 := even _ (by decide)
  have h0100 : source.sourceValue ![0,1,0,0] = 0 := even _ (by decide)
  have h0111 : source.sourceValue ![0,1,1,1] = 0 := even _ (by decide)
  have h1000 : source.sourceValue ![1,0,0,0] = 0 := even _ (by decide)
  have h1011 : source.sourceValue ![1,0,1,1] = 0 := even _ (by decide)
  have h1101 : source.sourceValue ![1,1,0,1] = 0 := even _ (by decide)
  have h1110 : source.sourceValue ![1,1,1,0] = 0 := even _ (by decide)
  constructor
  · rw [caiFuLemma46QuaternaryZeroChild_value source wireA wireB pin
      hwireA hwireB pinValue]
    simp [Fin.sum_univ_two, h0000, h0011, h0001, h0010]
    ring
  constructor
  · rw [caiFuLemma46QuaternaryZeroChild_value source wireA wireB pin
      hwireA hwireB pinValue]
    simp [Fin.sum_univ_two, h0000, h0011, h1100, h1111,
      h0001, h0010, h1101, h1110]
    ring
  constructor
  · rw [caiFuLemma46QuaternaryZeroChild_value source wireA wireB pin
      hwireA hwireB pinValue]
    simp [Fin.sum_univ_two, h0101, h0110, h0100, h0111]
    ring
  · rw [caiFuLemma46QuaternaryZeroChild_value source wireA wireB pin
      hwireA hwireB pinValue]
    simp [Fin.sum_univ_two, h0101, h0110, h1001, h1010,
      h0100, h0111, h1000, h1011]
    ring

/-- The four even entries of the capped child, directly from the
ordered two-copy sum. These are the entries needed to test affine
support; the other four entries vanish by parity. -/
theorem caiFuLemma46QuaternaryZeroChild_evenEntries
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (hwireA : ∀ a b : Fin 2,
      wireA.sourceValue ![a,b] = if a = b then 1 else 0)
    (hwireB : ∀ a b : Fin 2,
      wireB.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ bit : Fin 2,
      pin.sourceValue (fun _ : Fin 1 => bit) =
        if bit = 0 then 1 else 0)
    (A B C D E : K)
    (h0000 : source.sourceValue ![0,0,0,0] = 1)
    (h0011 : source.sourceValue ![0,0,1,1] = 1)
    (h0101 : source.sourceValue ![0,1,0,1] = A)
    (h0110 : source.sourceValue ![0,1,1,0] = B)
    (h1001 : source.sourceValue ![1,0,0,1] = C)
    (h1010 : source.sourceValue ![1,0,1,0] = D)
    (h1100 : source.sourceValue ![1,1,0,0] = 1)
    (h1111 : source.sourceValue ![1,1,1,1] = E)
    (even : ∀ word : Fin 4 → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![0,0,0] = 2 ∧
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![0,1,1] = 1 + E ∧
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![1,0,1] = 2 * A * B ∧
    (caiFuLemma46QuaternaryZeroChild source wireA wireB pin).sourceValue
        ![1,1,0] = A * D + B * C := by
  simpa only [one_pow, one_mul] using
    caiFuLemma46QuaternaryZeroChild_scaledEvenEntries source wireA wireB pin hwireA hwireB pinValue
      1 A B C D E h0000 h0011
      (by simpa only [one_mul] using h0101) (by simpa only [one_mul] using h0110)
      (by simpa only [one_mul] using h1001) (by simpa only [one_mul] using h1010)
      h1100 (by simpa only [one_mul] using h1111) even

end SymPlGH.Bridge
