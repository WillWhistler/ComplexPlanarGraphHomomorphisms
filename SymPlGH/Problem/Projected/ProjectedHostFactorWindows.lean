module

public import SymPlGH.Problem.Projected.ProjectedHostCornerWindows
public import SymPlGH.Problem.Projected.ProjectedHostFactorTapes

/-!
# Measure the ordered factor windows in the original host tape

A product concatenates the two lists of measured windows. A strip is
one complete factor, including all instructions of its child. The
coordinates refer to the original resolved tape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_projectedHostFactorWindows := natBitEncoding
abbrev B_projectedHostFactorWindows := boolBitEncoding
abbrev U_projectedHostFactorWindows := unitBitEncoding
abbrev ProjectedHostFactorWindows.Hints := listBitEncoding U_projectedHostFactorWindows
open ProjectedHostFactorWindows
abbrev ProjectedHostFactorWindows.Leaf := optionBitEncoding projectedHostLeafBits
abbrev ProjectedHostFactorWindows.Token := projectedHostTokenBits
abbrev ProjectedHostFactorWindows.Tape := listBitEncoding Token
abbrev ProjectedHostFactorWindows.Window := projectedHostWindowBits
abbrev Windows := listBitEncoding Window
abbrev State_projectedHostFactorWindows := prodBitEncoding N_projectedHostFactorWindows Windows
abbrev ProjectedHostFactorWindows.Stack := listBitEncoding State_projectedHostFactorWindows
abbrev Input_projectedHostFactorWindows := prodBitEncoding Stack Token

def shiftWindowProgram : Program (ℕ × ProjectedHostWindow) ProjectedHostWindow (prodBitEncoding N_projectedHostFactorWindows Window)
    Window :=
  let next := projectSecond N_projectedHostFactorWindows Window
  (add.comp ((projectFirst N_projectedHostFactorWindows Window).fanout ((projectFirst N_projectedHostFactorWindows N_projectedHostFactorWindows).comp next))).fanout ((projectSecond N_projectedHostFactorWindows N_projectedHostFactorWindows).comp next)

def tokenCase (isLeaf isStrip : Bool) : Program ProjectedHostToken Bool Token B_projectedHostFactorWindows :=
  twoWaySumProgram (constant (prodBitEncoding Leaf Hints) B_projectedHostFactorWindows isLeaf)
    (twoWaySumProgram (constant (prodBitEncoding N_projectedHostFactorWindows Hints) B_projectedHostFactorWindows isStrip)
      (constant (prodBitEncoding U_projectedHostFactorWindows Hints) B_projectedHostFactorWindows false))

def measureStepProgram :
    Program (List (ℕ × List ProjectedHostWindow) × ProjectedHostToken)
        (List (ℕ × List ProjectedHostWindow)) Input_projectedHostFactorWindows Stack := by
  let stack := projectFirst Stack Token
  let token := projectSecond Stack Token
  let pick (i : ℕ) := (selectFramedListGetD State_projectedHostFactorWindows (0,[])).comp ((constant Input_projectedHostFactorWindows N_projectedHostFactorWindows i).fanout stack)
  let right := pick 0
  let left := pick 1
  let fstWidth := (projectFirst N_projectedHostFactorWindows Windows).comp left
  let sndWidth := (projectFirst N_projectedHostFactorWindows Windows).comp right
  let combinedWidth := successor.comp (add.comp (fstWidth.fanout sndWidth))
  let first := (projectSecond N_projectedHostFactorWindows Windows).comp left
  let shifted := (retainedWordRow shiftWindowProgram).comp (fstWidth.fanout ((projectSecond N_projectedHostFactorWindows Windows).comp right))
  let binary := combinedWidth.fanout ((appendFramedList Window).comp (first.fanout shifted))
  let width := successor.comp sndWidth
  let unary := width.fanout ((singletonFramedList Window).comp ((constant Input_projectedHostFactorWindows N_projectedHostFactorWindows 0).fanout width))
  let push (data : Program _ _ Input_projectedHostFactorWindows State_projectedHostFactorWindows) (popped : ℕ) :=
    (consFramedList State_projectedHostFactorWindows).comp (data.fanout ((dropPrefixFramedList State_projectedHostFactorWindows popped).comp stack))
  let valid (need : ℕ) := lessThan.comp ((constant Input_projectedHostFactorWindows N_projectedHostFactorWindows need).fanout ((lengthFramedList State_projectedHostFactorWindows).comp stack))
  let check (data : Program _ _ Input_projectedHostFactorWindows State_projectedHostFactorWindows) (popped : ℕ) :=
    (selectByBool Stack).comp ((valid (popped-1)).fanout ((push data popped).fanout stack))
  let composite := (selectByBool Stack).comp (((tokenCase false true).comp token).fanout
    ((check unary 1).fanout (check binary 2)))
  exact (selectByBool Stack).comp (((tokenCase true false).comp token).fanout
    ((push (constant Input_projectedHostFactorWindows State_projectedHostFactorWindows (1,[(0,1)])) 0).fanout composite))

/-- Recover all factor windows from the literal resolved instruction tape. -/
def projectedHostFactorWindowsProgram : Program (List ProjectedHostToken) (List ProjectedHostWindow) Tape Windows :=
  (projectSecond N_projectedHostFactorWindows Windows).comp ((selectFramedListGetD State_projectedHostFactorWindows (0,[])).comp
    ((constant Tape N_projectedHostFactorWindows 0).fanout (cappedRecordStackProgram Token State_projectedHostFactorWindows measureStepProgram (2*(16+2)) (2+1))))

end SymPlGH.Record
