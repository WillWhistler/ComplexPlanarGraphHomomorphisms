module

public import SymPlGH.Problem.Marked.MarkedChargedCarrierCable
public import SymPlGH.Problem.Marked.MarkedOpenSiteArc
public import SymPlGH.Problem.Marked.MarkedCopyGatheringValue

/-!
# Identify a pair of carrier rails on either shore

On each cut the two carrier ports are adjacent. Identifying them
keeps both incidences at one vertex and cancels their currents in
that shore. The two code ports keep their original sites.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH (copyGatherPins)
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private theorem gatherCarrierPair_neutral {word : Fin (n+2) → Bool}
    (B : ResidueBoundaryGadget R word) (side : Bool)
    (typed : ∀ i : Fin 2, word (Fin.natAdd n i) = side) (d : R.PortCurrent)
    (one : R.CurrentNeutral side (B.portCurrent (Fin.natAdd n (0 : Fin 2)) - d))
    (two : R.CurrentNeutral side (B.portCurrent (Fin.natAdd n (1 : Fin 2)) - (-d))) :
    R.CurrentNeutral side ((B.gatherMarkedCopy side typed).portCurrent (Fin.last n)) := by
  have pair := R.currentNeutral_add side one two
  rw [sub_add_sub_comm, add_neg_cancel, sub_zero] at pair
  have read := B.gatherMarkedCopy_current_sum side typed
  rw [Fin.sum_univ_two] at read
  have both := R.currentNeutral_add side read pair
  rwa [sub_add_cancel] at both

variable {code host : Bool} {d : R.PortCurrent}
  (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])

local notation "Colour" => Fin l ⊕ Fin r
local notation "Site[" s "]" => (fun _ : Fin 1 => s)
local notation "Current[" c "]" => (fun _ : Fin 1 => c)

variable (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
  (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d])

abbrev MarkedNeutralCarrierCable.cableWord (code host : Bool) : Fin 6 → Bool := ![host,host,code,host,host,code]
open MarkedNeutralCarrierCable
private abbrev cableCurrents (d : R.PortCurrent) : Fin 6 → R.PortCurrent := ![d,-d,0,d,-d,0]

theorem cableContour_word :
    operatorContour (![code,host,host] : Fin 3 → Bool) ![host,host,code] = cableWord code host := by
  funext i
  fin_cases i <;> rfl

def cableContour (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])
    (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
    (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d]) :
    ResidueBoundaryGadget R (cableWord code host) :=
  cableContour_word ▸ (G.carrierCable minus plus).gadget

private theorem cableContour_current
    (p : Fin 6) : R.CurrentNeutral (cableWord code host p)
      ((G.cableContour minus plus).portCurrent p - cableCurrents d p) := by
  let V := G.carrierCable minus plus
  have enter (i : Fin 3) : R.CurrentNeutral (![code,host,host] i)
      (V.gadget.portCurrent (Fin.castAdd 3 i.rev) + ![0,d,-d] i) := V.entry i
  rw [cableContour,castMarkedWord_current]
  fin_cases p
  · have h := enter 2
    change R.CurrentNeutral host (V.gadget.portCurrent 0 + (-d)) at h
    change R.CurrentNeutral host (V.gadget.portCurrent 0 - d)
    rwa [sub_eq_add_neg]
  · have h := enter 1
    change R.CurrentNeutral host (V.gadget.portCurrent 1 + d) at h
    change R.CurrentNeutral host (V.gadget.portCurrent 1 - (-d))
    rwa [sub_neg_eq_add]
  · have h := enter 0
    change R.CurrentNeutral code (V.gadget.portCurrent 2 + 0) at h
    change R.CurrentNeutral code (V.gadget.portCurrent 2 - 0)
    simpa only [sub_zero,add_zero] using h
  · exact V.exit 0
  · exact V.exit 1
  · exact V.exit 2

abbrev inputRawWord (code host : Bool) : Fin 6 → Bool := ![code,host,host,code,host,host]
private abbrev inputRawCurrents (d : R.PortCurrent) : Fin 6 → R.PortCurrent := ![0,d,-d,0,d,-d]

theorem inputRaw_word :
    cableWord code host ∘ (finAddFlip : Fin (2+4) ≃ Fin (4+2)).symm = inputRawWord code host := by
  funext i
  fin_cases i <;> rfl

def inputRaw (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])
    (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
    (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d]) :
    ResidueBoundaryGadget R (inputRawWord code host) :=
  inputRaw_word ▸ (G.cableContour minus plus).rotateMarkedBoundary (a := 2) (b := 4)

private theorem inputRaw_current (p : Fin 6) :
    R.CurrentNeutral (inputRawWord code host p)
      ((G.inputRaw minus plus).portCurrent p - inputRawCurrents d p) := by
  rw [inputRaw,castMarkedWord_current,rotateMarkedBoundary_current]
  have neutral := G.cableContour_current minus plus ((finAddFlip : Fin (2+4) ≃ Fin (4+2)).symm p)
  fin_cases p <;> exact neutral

abbrev MarkedNeutralCarrierCable.inputWord (code host : Bool) : Fin 5 → Bool := ![code,host,host,code,host]
private abbrev inputCurrents (d : R.PortCurrent) : Fin 5 → R.PortCurrent := ![0,d,-d,0,0]

theorem inputTail_typed (i : Fin 2) : inputRawWord code host (Fin.natAdd 4 i) = host := by
  fin_cases i <;> rfl

theorem inputGathered_word :
    copyGatherWord (a := 4) (b := 1) (inputRawWord code host) host = inputWord code host := by
  funext i
  fin_cases i <;> rfl

def inputGathered (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])
    (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
    (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d]) :
    ResidueBoundaryGadget R (inputWord code host) :=
  inputGathered_word ▸ (G.inputRaw minus plus).gatherMarkedCopy (a := 4) (b := 1) host inputTail_typed

private theorem inputGathered_current (p : Fin 5) :
    R.CurrentNeutral (inputWord code host p)
      ((G.inputGathered minus plus).portCurrent p - inputCurrents d p) := by
  rw [inputGathered,castMarkedWord_current]
  refine Fin.lastCases ?_ (fun j => ?_) p
  · rw [show inputCurrents d (Fin.last 4) = 0 from rfl,sub_zero]
    exact gatherCarrierPair_neutral (G.inputRaw minus plus) host inputTail_typed d
      (G.inputRaw_current minus plus 4) (G.inputRaw_current minus plus 5)
  · rw [show j.castSucc = Fin.castAdd 1 j from rfl, gatherMarkedCopy_keptCurrent]
    have neutral := G.inputRaw_current minus plus (Fin.castAdd 2 j)
    fin_cases j <;> exact neutral

abbrev outputRawWord (code host : Bool) : Fin 5 → Bool := ![code,host,code,host,host]
private abbrev outputRawCurrents (d : R.PortCurrent) : Fin 5 → R.PortCurrent := ![0,0,0,d,-d]

theorem outputRaw_word :
    inputWord code host ∘ (finAddFlip : Fin (3+2) ≃ Fin (2+3)).symm = outputRawWord code host := by
  funext i
  fin_cases i <;> rfl

def outputRaw (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])
    (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
    (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d]) :
    ResidueBoundaryGadget R (outputRawWord code host) :=
  outputRaw_word ▸ (G.inputGathered minus plus).rotateMarkedBoundary (a := 3) (b := 2)

private theorem outputRaw_current (p : Fin 5) :
    R.CurrentNeutral (outputRawWord code host p)
      ((G.outputRaw minus plus).portCurrent p - outputRawCurrents d p) := by
  rw [outputRaw,castMarkedWord_current,rotateMarkedBoundary_current]
  have neutral := G.inputGathered_current minus plus ((finAddFlip : Fin (3+2) ≃ Fin (2+3)).symm p)
  fin_cases p <;> exact neutral

abbrev MarkedNeutralCarrierCable.outputWord (code host : Bool) : Fin 4 → Bool := ![code,host,code,host]

theorem outputTail_typed (i : Fin 2) : outputRawWord code host (Fin.natAdd 3 i) = host := by
  fin_cases i <;> rfl

theorem outputGathered_word :
    copyGatherWord (a := 3) (b := 1) (outputRawWord code host) host = outputWord code host := by
  funext i
  fin_cases i <;> rfl

def outputGathered (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])
    (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
    (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d]) :
    ResidueBoundaryGadget R (outputWord code host) :=
  outputGathered_word ▸ (G.outputRaw minus plus).gatherMarkedCopy (a := 3) (b := 1) host outputTail_typed

private theorem outputGathered_neutral (p : Fin 4) :
    R.CurrentNeutral (outputWord code host p) ((G.outputGathered minus plus).portCurrent p) := by
  rw [outputGathered,castMarkedWord_current]
  refine Fin.lastCases ?_ (fun j => ?_) p
  · exact gatherCarrierPair_neutral (G.outputRaw minus plus) host outputTail_typed d
      (G.outputRaw_current minus plus 3) (G.outputRaw_current minus plus 4)
  · rw [show j.castSucc = Fin.castAdd 1 j from rfl, gatherMarkedCopy_keptCurrent]
    have neutral := G.outputRaw_current minus plus (Fin.castAdd 2 j)
    have zero : outputRawCurrents d (Fin.castAdd 2 j) = 0 := by
      fin_cases j <;> rfl
    rw [zero,sub_zero] at neutral
    fin_cases j <;> exact neutral

theorem neutralCarrier_word :
    outputWord code host ∘ (finAddFlip : Fin (1+3) ≃ Fin (3+1)).symm =
      operatorContour (![code,host] : Fin 2 → Bool) ![host,code] := by
  funext i
  fin_cases i <;> rfl

def neutralCarrierContour
    (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])
    (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
    (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d]) :
    ResidueBoundaryGadget R (operatorContour (![code,host] : Fin 2 → Bool) ![host,code]) :=
  neutralCarrier_word ▸ (G.outputGathered minus plus).rotateMarkedBoundary (a := 1) (b := 3)

theorem neutralCarrierContour_neutral (p : Fin 4) :
    R.CurrentNeutral (operatorContour (![code,host] : Fin 2 → Bool) ![host,code] p)
      ((G.neutralCarrierContour minus plus).portCurrent p) := by
  rw [neutralCarrierContour,castMarkedWord_current,rotateMarkedBoundary_current]
  exact neutralCarrier_word ▸ G.outputGathered_neutral minus plus _

/-- The two opposite charges cancel at their common site on each cut.
The code ports can belong to a different shore from that site. -/
def neutralCarrierCable (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])
    (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
    (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d]) :
    MarkedRectangularOperator R ![code,host] ![host,code] 0 0 where
  gadget := G.neutralCarrierContour minus plus
  entry i := by
    rw [Pi.zero_apply, add_zero]
    simpa only [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev] using
      G.neutralCarrierContour_neutral minus plus (Fin.castAdd 2 i.rev)
  exit i := by
    rw [Pi.zero_apply, sub_zero]
    simpa only [operatorContour,Fin.append_right] using
      G.neutralCarrierContour_neutral minus plus (Fin.natAdd 2 i)

/-- Evaluating at the retained carrier pins reads both original rails
at a common colour. The code pins are unchanged. -/
theorem neutralCarrierCable_table (i b a j : Colour) :
    (G.neutralCarrierCable minus plus).table ![a,j] ![i,b] =
      (G.carrierCable minus plus).table ![a,a,j] ![i,b,b] := by
  change (G.neutralCarrierContour minus plus).tensor (operatorContour ![i,b] ![a,j]) = _
  unfold neutralCarrierContour outputGathered outputRaw inputGathered inputRaw cableContour
  rw [castMarkedWord_tensor,rotateMarkedBoundary_tensor,castMarkedWord_tensor,gatherMarkedCopy_tensor,
    castMarkedWord_tensor,rotateMarkedBoundary_tensor,castMarkedWord_tensor,gatherMarkedCopy_tensor,
    castMarkedWord_tensor,rotateMarkedBoundary_tensor,castMarkedWord_tensor]
  change (G.carrierCable minus plus).gadget.tensor _ =
    (G.carrierCable minus plus).gadget.tensor (operatorContour ![i,b,b] ![a,a,j])
  congr 1
  funext p
  fin_cases p <;> rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
